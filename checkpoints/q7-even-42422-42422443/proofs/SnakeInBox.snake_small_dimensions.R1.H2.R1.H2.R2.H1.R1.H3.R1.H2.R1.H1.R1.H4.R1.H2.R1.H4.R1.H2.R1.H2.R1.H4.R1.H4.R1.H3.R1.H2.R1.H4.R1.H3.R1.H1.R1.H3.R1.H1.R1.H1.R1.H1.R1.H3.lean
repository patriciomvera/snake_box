import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25700 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506535) (lf 57349) (lf 57349)) (node (lf 1400995) (lf 112162668757016) (lf 1400995) (lf 1400995)) (node (lf 12175328519691862294538) (lf 9298276019115222040654) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 747678906030800916) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 109960357789828) (lf 13690757144) (lf 109960357789828) (lf 109960357789828)) (node (lf 16040452263) (lf 927853683893977116) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 127550328922148) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 115454224334884) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 927848738507571264) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 9150395804158429397038) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 115456506323026) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 8707691962986127622194) (lf 3187075) (lf 3187075))) (node (node (lf 14698111115) (lf 963849490866176016) (lf 14698111115) (lf 14698111115)) (node (lf 11658630518499585720348) (lf 1117004870257147962) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1117024664621465800) (lf 74774575808520) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506491) (lf 129750157590588) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 131955086458904) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137707210) (lf 990866691188293640) (lf 129757137707210) (lf 129757137707210)) (node (lf 16846315699) (lf 81368424349716) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 1116999920441557020) (lf 13624369291) (lf 13624369291)) (node (lf 102816619602099) (lf 109963242799144) (lf 102816619602099) (lf 102816619602099)) (node (lf 1794139) (lf 1044940128319766570) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 7785349156) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 136352865214584) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 900822192135553076) (lf 66524816023607) (lf 66524816023607)) (node (lf 8929278100447367282850) (lf 666607514057605128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260685) (lf 101159633649720) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 918839886764048400) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 1135019269169315904) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250187) (lf 666609713080860684) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 1044956066809086040) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 1116978477548240924) (lf 57728185999369) (lf 57728185999369)) (node (lf 130855776862350) (lf 105013292859412) (lf 130855776862350) (lf 130855776862350)) (node (lf 8121147447) (lf 765703198936973348) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537279629) (lf 112161864310830) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864371) (lf 927847081589604392) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126020317460381850) (lf 6376063036) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1007711) (lf 828753596807315494) (lf 1007711) (lf 1007711))) (node (node (lf 1677910023) (lf 1080981569252753494) (lf 1677910023) (lf 1677910023)) (node (lf 136902151184567) (lf 981896881033134132) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274567) (lf 74774575611912) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 8560199078488010473528) (lf 3490077) (lf 3490077))) (node (node (lf 778255) (lf 837755296490422296) (lf 778255) (lf 778255)) (node (lf 178125514752004) (lf 136353133691000) (lf 178125514752004) (lf 178125514752004)) (node (lf 139104396091621) (lf 747674508521160716) (lf 139104396091621) (lf 139104396091621)) (lf 3260753))) (node (node (node (lf 11208417415) (lf 837759150552727568) (lf 11208417415) (lf 11208417415)) (node (lf 15771984011) (lf 7084387479601361141788) (lf 15771984011) (lf 15771984011)) (node (lf 14430134419) (lf 105015306240036) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943320) (lf 97862440861732) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 13892722831) (lf 1135007172595253302) (lf 13892722831) (lf 13892722831)) (node (lf 64324987297813) (lf 131955086458920) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353181) (lf 127550328922180) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 8707908129171172032550) (lf 2105473) (lf 2105473))) (node (node (lf 48932092846101) (lf 963849490866044944) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001260044443) (lf 7600923349557583544374) (lf 138001260044443) (lf 138001260044443)) (node (lf 62129454227497) (lf 801715506368626696) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522857) (lf 127550328700988) (lf 3522857) (lf 3522857))) (node (node (lf 4362346525) (lf 138546786926616) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 981902380201885782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 76973599064076) (lf 7449731119) (lf 7449731119)) (lf 3440987)))) (node (node (node (node (lf 90119) (lf 3309929) (lf 90119) (lf 90119)) (node (lf 10773132748219717271556) (lf 112163071459352) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 129207314784459) (lf 12818571332) (lf 129207314784459) (lf 129207314784459)) (node (lf 17248952557) (lf 765693308298412052) (lf 17248952557) (lf 17248952557))) (node (node (lf 1006739467) (lf 138549404860440) (lf 1006739467) (lf 1006739467)) (node (lf 1581231) (lf 1117004868243882012) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215052822) (lf 7785406500) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 129749620326436) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422740499) (lf 1080971125838446656) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 918839888777314350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 1044956066809110620) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 97864319991858) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 1134986279256391696) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 9298276008120105762874) (lf 1564735) (lf 1564735)) (node (lf 8255283307) (lf 990866690986770440) (lf 8255283307) (lf 8255283307)) (node (lf 3375425) (lf 1044946171204288580) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3228021) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 981897974504865816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129757137707148) (lf 1062924286098661384) (lf 129757137707148) (lf 129757137707148)) (node (lf 68727329415221) (lf 1044916484390223892) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15944059559941) (lf 102265520603176) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213615283) (lf 837769590141796392) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357895706) (lf 891817741525762098) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 129750157590564) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29139004497941) (lf 113263389466702) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542185) (lf 918839889179967540) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047258181) (lf 666607516205088776) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 990893079265771576) (lf 3457297) (lf 3457297))) (node (node (lf 121506572181645) (lf 8855301925681393827856) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526433) (lf 9298086860234290741312) (lf 12953526433) (lf 12953526433)) (node (lf 1941613) (lf 666609716570521612) (lf 1941613) (lf 1941613)) (lf 3342663))) (node (node (node (lf 81373256810629) (lf 3539325) (lf 81373256810629) (lf 81373256810629)) (node (lf 1400875) (lf 6715425576528734748700) (lf 1400875) (lf 1400875)) (node (lf 22549217296) (lf 105013293056020) (lf 22549217296) (lf 22549217296)) (node (lf 16712130775) (lf 91264028819492) (lf 16712130775) (lf 16712130775))) (node (node (lf 13758472325) (lf 1080959579020197934) (lf 13758472325) (lf 13758472325)) (node (lf 29140480991253) (lf 1116998268757737512) (lf 29140480991253) (lf 29140480991253)) (node (lf 191323345494044) (lf 12818743356) (lf 191323345494044) (lf 191323345494044)) (node (lf 115457138689183988937637950) (lf 828753598686363686) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838659591) (lf 1135026963804553306) (lf 5838659591) (lf 5838659591)) (node (lf 1116998273120780468) (lf 7896134304032744914996) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 108203214782563847118569510) (lf 747672309497905160) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440927) (lf 101162855104568) (lf 3440927) (lf 3440927))) (node (node (lf 1319055) (lf 1116978477548142616) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 1135020369217814606) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980484325) (lf 801717707270930444) (lf 16980484325) (lf 16980484325)) (lf 3293523))) (node (node (node (lf 1122313) (lf 878307490117713936) (lf 1122313) (lf 1122313)) (node (lf 1941645) (lf 8855274910680699322396) (lf 1941645) (lf 1941645)) (node (lf 14832787605) (lf 12818350116) (lf 14832787605) (lf 14832787605)) (node (lf 136905775456441) (lf 101159633616932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 13892706439) (lf 927843788759089210) (lf 13892706439) (lf 13892706439)) (node (lf 12148162708) (lf 981897974504865832) (lf 12148162708) (lf 12148162708)) (node (lf 778331) (lf 7785406532) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 828755794488393770) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252200188107210760) (lf 1134986279256260624) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1126004372998013082) (lf 1080973873946427446) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282160193960349040680) (lf 828737104132898824) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359023) (lf 1044943972181000252) (lf 3359023) (lf 3359023))) (node (node (lf 10805813393) (lf 109963242799128) (lf 10805813393) (lf 10805813393)) (node (lf 128106595147913) (lf 1080983771027472474) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194287) (lf 76971720081420) (lf 16175194287) (lf 16175194287)) (lf 3244381)))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 1135012667535654936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478226456770) (lf 860280996443275272) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679251) (lf 7748434233061047418900) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 837759151358033948) (lf 5033517067) (lf 5033517067)) (node (lf 1974465) (lf 9298086840443081441308) (lf 1974465) (lf 1974465)) (node (lf 135254360342726) (lf 105014501015590) (lf 135254360342726) (lf 135254360342726)) (node (lf 16846250171) (lf 129749620391972) (lf 16846250171) (lf 16846250171))) (node (node (lf 82814444134824463330082835) (lf 13691846723) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 1135019267961356334) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 5460866824533992112136) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 891810590539431986) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 8043591143241168617488) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 1080973874617516096) (lf 516143) (lf 516143)) (node (lf 8255266859) (lf 891787498916200456) (lf 8255266859) (lf 8255266859)) (node (lf 3506497) (lf 127550328864836) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 810733698323644444) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 76972189581324) (lf 7449731143) (lf 7449731143)) (node (lf 13724936103172250681396) (lf 1062930883168206868) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1206980094371930122) (lf 113260637044776) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929061901273753084066) (lf 1116992771199516712) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733439131) (lf 105015708975160) (lf 121510733439131) (lf 121510733439131)) (node (lf 140754468946156) (lf 8560054953404329705510) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10537312403) (lf 131955086876784) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119913) (lf 9150449850652492824628) (lf 66524279119913) (lf 66524279119913)) (node (lf 7315693605) (lf 801715503818375176) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 909828284765208632) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489035404) (lf 1080973871396290576) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 565315) (lf 8855419045659984740416) (lf 565315) (lf 565315)) (node (lf 1639371844329750628) (lf 76969840771084) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3293515))) (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (node (lf 10994736881380318601250) (lf 918833290499489820) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 50033618214931) (lf 1044916484390510612) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781975) (lf 91267250044964) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973575) (lf 864790095440904244) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286613) (lf 117661166649384) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832853197) (lf 111063492804676) (lf 14832853197) (lf 14832853197)) (node (lf 2105535) (lf 1044926379994873894) (lf 2105535) (lf 2105535))) (node (node (lf 12282159239) (lf 702640708586242064) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 8855401024664405458996) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638257831) (lf 747672312719130632) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 8707908139066776682552) (lf 3178789) (lf 3178789))) (node (node (lf 1564827) (lf 102258474024984) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 1080983770759037018) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 8560117989505461846028) (lf 1957999) (lf 1957999)) (lf 3490135))) (node (node (node (lf 9739988966106397196292) (lf 1134996725959720976) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 918839887569354780) (lf 61026049810471) (lf 61026049810471)) (node (lf 1720468) (lf 111057050353700) (lf 1720468) (lf 1720468)) (node (lf 140754200477880) (lf 101160975794212) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1140973581) (lf 1116994973108994106) (lf 1140973581) (lf 1140973581)) (node (lf 31339772698647) (lf 1080981565829988392) (lf 31339772698647) (lf 31339772698647)) (node (lf 1802400) (lf 1044943972181205062) (lf 1802400) (lf 1802400)) (node (lf 17249050865) (lf 93463052255274) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107144219) (lf 7084252365015470014480) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 900825491073138746) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835915977) (lf 828737106011947016) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227955) (lf 1044950569250865212) (lf 3227955) (lf 3227955))) (node (node (lf 1319057) (lf 1116991671687872536) (lf 1319057) (lf 1319057)) (node (lf 127556839325832) (lf 1135043459230433400) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040911023) (lf 801722100888141844) (lf 16040911023) (lf 16040911023)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 138551887888408) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058124478159274122) (lf 74773166587912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111830139851395719213236274) (lf 828743699860488212) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476770955) (lf 112161126055964) (lf 11476770955) (lf 11476770955)) (node (lf 92484965266054652776169490) (lf 109962840096808) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1108003719927611542) (lf 91267250511910) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727732084845) (lf 1044946171204288548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161191059) (lf 119860190535770) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 918834391621746740) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925283) (lf 630578718649188360) (lf 1925283) (lf 1925283)) (node (lf 3440907) (lf 1044932977064869938) (lf 3440907) (lf 3440907))) (node (node (lf 85837127663780156267462668) (lf 7084369458605781860368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 963882483328925760) (lf 1564847) (lf 1564847)) (node (lf 15906726091) (lf 74774576037896) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 127551134302276) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 112160655343644) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 76972190007308) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023543) (lf 990873288056700948) (lf 2023543) (lf 2023543))) (node (node (lf 112709673787531) (lf 810743601377476654) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 1080966172666970152) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 105015709433912) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468831452) (lf 801732000922091558) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 12147990677) (lf 138552156905596) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023577) (lf 1080973873812209716) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906709733) (lf 945830694041714696) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 1062950674377506872) (lf 3424537) (lf 3424537))) (node (node (lf 221199) (lf 1117004867438575632) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 113263389507662) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 76971719819276) (lf 139104396091627) (lf 139104396091627)) (lf 3490127))) (node (node (node (lf 11208302727) (lf 10939293736) (lf 11208302727) (lf 11208302727)) (node (lf 11745452171) (lf 9297969746852769595420) (lf 11745452171) (lf 11745452171)) (node (lf 12470512451469747699730) (lf 105013293514772) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077785) (lf 1044928579017981988) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301985295) (lf 864791194952532022) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864341) (lf 138551887888424) (lf 64325255864341) (lf 64325255864341)) (node (lf 2072797) (lf 12818513988) (lf 2072797) (lf 2072797)) (node (lf 2023663) (lf 1044926379994939430) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 837748699420622864) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124557991190806554) (lf 9298239976024551850036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16577781927) (lf 8560054936911655288840) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 111055641018428) (lf 3309861) (lf 3309861))) (node (node (lf 855771900466610318) (lf 113254932480024) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 118210990497927) (lf 1135043458961997944) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 891789696731414540) (lf 7584210991) (lf 7584210991)) (lf 3277145))) (node (node (node (lf 110510650499205) (lf 105564055535640) (lf 110510650499205) (lf 110510650499205)) (node (lf 11142328850567594819598) (lf 9298023790048298139676) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 6376063012) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 101162854842404) (lf 2056315) (lf 2056315))) (node (node (lf 9731956873) (lf 112163273834560) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 1117012562409111592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 1062960569982378058) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 990885382684442666) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698127515) (lf 837748699420753936) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 9298023806540972556346) (lf 35738221977629) (lf 35738221977629)) (node (lf 136905372803273) (lf 74772696760328) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 1044956066809086012) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 112162400288792) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 9298122896727891165262) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211053) (lf 81369766330388) (lf 7584211053) (lf 7584211053)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 1466531) (lf 1116994970222805016) (lf 1466531) (lf 1466531)) (node (lf 120410416455883) (lf 8855419057754612645974) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194349) (lf 747678906567671828) (lf 16175194349) (lf 16175194349))) (node (node (lf 109960827576454) (lf 13691805720) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040452239) (lf 963882480913006620) (lf 16040452239) (lf 16040452239)) (node (lf 65426780905495) (lf 129755190755364) (lf 65426780905495) (lf 65426780905495)) (node (lf 8255135803) (lf 5906071588) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 963875884313002048) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9297969756748374245422) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 127550328922200) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 828760195756130354) (lf 3219847) (lf 3219847))) (node (node (lf 14698373275) (lf 981863889644093456) (lf 14698373275) (lf 14698373275)) (node (lf 11658900736126696767540) (lf 1135019268766662714) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1117024664621449416) (lf 909801896486141960) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277117) (lf 945864778902454340) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 136353133035544) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027404) (lf 1044940126038065160) (lf 120960038027404) (lf 120960038027404)) (node (lf 16309182643) (lf 891794094777925652) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 1134996726765027356) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 112162266054696) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278219) (lf 1062942977796333610) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 120954064437284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 138551888207996) (lf 14161436819) (lf 14161436819)) (node (lf 31339772715033) (lf 9150422829054728552500) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876069) (lf 6567707497755597504520) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 891813885987225656) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 7600923328666862616592) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 7896134310629814681664) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250155) (lf 6789068428839538032652) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 120954064437336) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786378440740) (lf 1134992876326158364) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1071970524325265550) (lf 81370236092436) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986667575) (lf 801731996492808228) (lf 7986667575) (lf 7986667575))) (node (node (lf 112710479126669) (lf 112163273687086) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661834789) (lf 963875879145439272) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810525) (lf 120952655151164) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 8117396146029278461990) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 1135024764781297750) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184565) (lf 1080976072835465268) (lf 136902151184565) (lf 136902151184565)) (node (lf 7047274535) (lf 6272640657369000624136) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 990893079266000952) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 864776894657298456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 138552156946556) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175177957) (lf 8560036924712169029644) (lf 16175177957) (lf 16175177957)) (lf 3342673))) (node (node (node (lf 13355901063) (lf 864770297587589136) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 900822190524940316) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16309248211) (lf 105015708942372) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950943288) (lf 1044932977064558628) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11745222795) (lf 864793393975787578) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 136353133035560) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980353229) (lf 129755190755396) (lf 16980353229) (lf 16980353229)) (node (lf 8658067577) (lf 1044926380800540710) (lf 8658067577) (lf 8658067577))) (node (node (lf 48932092846089) (lf 981863889643962384) (lf 48932092846089) (lf 48932092846089)) (node (lf 855786745484361882) (lf 9150449851752004452406) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66528037642281) (lf 801715508247674888) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 129749620391996) (lf 3162411) (lf 3162411))) (node (node (lf 2214797329) (lf 112161863352344) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 1080981572004216918) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 891789696731480076) (lf 16175194347) (lf 16175194347)) (lf 3473755)))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 10773348927599102173218) (lf 927847081589604376) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 120410282221707) (lf 666607518017028104) (lf 120410282221707) (lf 120410282221707)) (node (lf 17248952553) (lf 801722101559345172) (lf 17248952553) (lf 17248952553))) (node (node (lf 1812045835) (lf 138551552344088) (lf 1812045835) (lf 1812045835)) (node (lf 1433745) (lf 1135019266753396764) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 860280998456541222) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 7785119780) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422773267) (lf 1116998271643877440) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 112163609231406) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 1062970465587028060) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 1044932977064706098) (lf 3293443) (lf 3293443))) (node (node (lf 33537319477261) (lf 7084360451406527102992) (lf 33537319477261) (lf 33537319477261)) (node (lf 532543) (lf 112163609378880) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 1044909887320522760) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 115454627168324) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1117005965339246616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 105012488208392) (lf 1695823) (lf 1695823)) (node (lf 68727597867109) (lf 1062930883168141332) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887580933094851559428) (lf 105564055535656) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 864791188308672552) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825607806998102042) (lf 1044940128856637490) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 114852675792889672121417788) (lf 6789167522324991524902) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10182836929063844724740) (lf 117661435715670) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953542169) (lf 7600923348458071916596) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047258149) (lf 666607519426314248) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 1044936275599523896) (lf 3490065) (lf 3490065))) (node (node (lf 720662262378037388) (lf 9150449830861283524624) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 17248559289) (lf 8043744292016778559552) (lf 17248559289) (lf 17248559289)) (node (lf 68727060930667) (lf 666609718449569804) (lf 68727060930667) (lf 68727060930667)) (lf 3162443))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 32438747488267) (lf 6862999529118679597084) (lf 32438747488267) (lf 32438747488267)) (node (lf 184725470298128) (lf 81370236289044) (lf 184725470298128) (lf 184725470298128)) (node (lf 16712130743) (lf 91265370996772) (lf 16712130743) (lf 16712130743))) (node (node (lf 13758603405) (lf 1116988376039227438) (lf 13758603405) (lf 13758603405)) (node (lf 64324987412517) (lf 1135012667535654952) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810651) (lf 7785406524) (lf 1810651) (lf 1810651)) (node (lf 2105595) (lf 91264028999718) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 1135039058432458864) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 8043708256622689763380) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040927463) (lf 747672310840082440) (lf 16040927463) (lf 16040927463)) (node (lf 3473695) (lf 8560280143281303289912) (lf 3473695) (lf 3473695))) (node (node (lf 1564833) (lf 1134992876326060056) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 981902379933450326) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906676941) (lf 828739301277106188) (lf 15906676941) (lf 15906676941)) (lf 3359063))) (node (node (node (lf 22541129293831) (lf 109964250185744) (lf 22541129293831) (lf 22541129293831)) (node (lf 15839084684) (lf 9150422815860589019164) (lf 15839084684) (lf 15839084684)) (node (lf 1802450) (lf 6375899172) (lf 1802450) (lf 1802450)) (node (lf 141303956185273) (lf 891813885987192868) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892968591) (lf 963877535123947578) (lf 13892968591) (lf 13892968591)) (node (lf 12349513876) (lf 1117005965339246632) (lf 12349513876) (lf 12349513876)) (node (lf 778327) (lf 945864779774967878) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 828755795830571050) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 702640709391581200) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1135017069474971702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196222757368004648) (lf 8117396129536604045320) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440943) (lf 111056580591676) (lf 3440943) (lf 3440943))) (node (node (lf 12953329821) (lf 112162266054680) (lf 12953329821) (lf 12953329821)) (node (lf 15570903238) (lf 1135026966556016730) (lf 15570903238) (lf 15570903238)) (node (lf 16040943823) (lf 1044912086343778316) (lf 16040943823) (lf 16040943823)) (lf 3277149)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 13691846680) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 860285394489851912) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679219) (lf 8560090972305744085012) (lf 7852679219) (lf 7852679219))) (node (node (lf 80396297311661228071944203) (lf 864780749122306076) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1974417) (lf 8043744272225569259548) (lf 1974417) (lf 1974417)) (node (lf 118211594469526) (lf 105014501081126) (lf 118211594469526) (lf 118211594469526)) (node (lf 16846119099) (lf 7785185316) (lf 16846119099) (lf 16846119099))) (node (node (lf 10134659219) (lf 13691846851) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 6863008549512073887796) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 630578717038575624) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 909824989048946738) (lf 3211529) (lf 3211529))) (node (node (lf 85837127537679366701088780) (lf 8855247882485865283600) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 1117002671636545600) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 909801897425715208) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 129749620555844) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 837755296490520604) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644899552838074382) (lf 860288693293219852) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724918087124272316468) (lf 81371645640724) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1206980094170578948) (lf 119857706909736) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929043885775664726162) (lf 864793387331960872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003542139083) (lf 105015709040696) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754468946140) (lf 801731997163995174) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12147925139) (lf 131955087138928) (lf 12147925139) (lf 12147925139)) (node (lf 66524279119897) (lf 9298023803242437673012) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564549) (lf 828737101985251336) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 945857082321043512) (lf 3293461) (lf 3293461))) (node (node (lf 270363) (lf 1117002668415320080) (lf 270363) (lf 270363)) (node (lf 581699) (lf 9150666030031676768320) (lf 581699) (lf 581699)) (node (lf 1639378441600868458) (lf 76970377641996) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342667))) (node (node (node (lf 4765048839) (lf 3473791) (lf 4765048839) (lf 4765048839)) (node (lf 10994736874783047434250) (lf 7600869292068403839004) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026183699) (lf 1062954525352886292) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781943) (lf 828755793682972708) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154255887) (lf 109964250480692) (lf 3154255887) (lf 3154255887)) (node (lf 64325524332597) (lf 119860189937704) (lf 64325524332597) (lf 64325524332597)) (node (lf 16980353243) (lf 111057050353732) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 91267250225190) (lf 2056439) (lf 2056439))) (node (node (lf 14429642887) (lf 79167521751056) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 8855419039062914973748) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911047) (lf 6789167505832317108232) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 1044936276405190712) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 105557411561496) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 1135026966287581274) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211051) (lf 8707691942095406694412) (lf 7584211051) (lf 7584211051)) (lf 3539287))) (node (node (node (lf 9740061023700435124228) (lf 89620666875928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11142112669538808283150) (lf 7600923335263932383260) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14765670548) (lf 115461539381284) (lf 14765670548) (lf 14765670548)) (node (lf 136905708339384) (lf 990893079265738788) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1140957193) (lf 1135009371618508858) (lf 1140957193) (lf 1140957193)) (node (lf 65424767508519) (lf 1117010363385823272) (lf 65424767508519) (lf 65424767508519)) (node (lf 17181671584) (lf 1062958370959122502) (lf 17181671584) (lf 17181671584)) (node (lf 2105597) (lf 909820588183748650) (lf 2105597) (lf 2105597))) (node (node (lf 6107389979) (lf 900805697044971536) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504349) (lf 918839889582620730) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803301) (lf 74771354583048) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277107) (lf 127550328864828) (lf 3277107) (lf 3277107))) (node (node (lf 1581217) (lf 1135006070465789976) (lf 1581217) (lf 1581217)) (node (lf 127556839325832) (lf 8043744299713359953998) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040714415) (lf 828743699055018004) (lf 16040714415) (lf 16040714415)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 30239321546759) (lf 113263388508184) (lf 30239321546759) (lf 30239321546759)) (node (lf 130306960629963) (lf 891817738707189768) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577880275) (lf 8560117993903508357140) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 112160655564828) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319406406334308386) (lf 819754091852234792) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 66526426882073) (lf 860288695306485802) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926889558077) (lf 1044950569250865188) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12013723795) (lf 119860190797914) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 9150404814656219037748) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990851) (lf 630578719186059272) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 97864320221234) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736230924) (lf 7084387473004291375120) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 981896881838440512) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 8560280116893024223240) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 129750157590596) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 927827290380107804) (lf 31338833158153) (lf 31338833158153)) (node (lf 130855776895174) (lf 1044912086343999500) (lf 130855776895174) (lf 130855776895174)) (node (lf 8121147507) (lf 81371645804564) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537246859) (lf 819750800632234030) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286643) (lf 1135009369000722472) (lf 33538930286643) (lf 33538930286643)) (node (lf 990912328639266970) (lf 12818350140) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056863) (lf 828753594928267302) (lf 1056863) (lf 1056863))) (node (node (lf 12147925125) (lf 1080977171206242382) (lf 12147925125) (lf 12147925125)) (node (lf 66524279021593) (lf 1135017069340753972) (lf 66524279021593) (lf 66524279021593)) (node (lf 15839592677) (lf 74772696563720) (lf 15839592677) (lf 15839592677)) (node (lf 3490073) (lf 101162854940728) (lf 3490073) (lf 3490073))) (node (node (lf 778267) (lf 9298275985030361579536) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 117661436018774) (lf 1663171) (lf 1663171)) (node (lf 16175177963) (lf 1044912086343516172) (lf 16175177963) (lf 16175177963)) (lf 3178833))) (node (node (node (lf 13355786375) (lf 13423370275) (lf 13355786375) (lf 13355786375)) (node (lf 15772016811) (lf 7084369465202851627036) (lf 15772016811) (lf 15772016811)) (node (lf 12470512453668770955282) (lf 81371645861908) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528306077753) (lf 828760191729549348) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956875) (lf 112163273752630) (lf 9731956875) (lf 9731956875)) (node (lf 33538661720085) (lf 113263388508200) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810589) (lf 6376063044) (lf 1810589) (lf 1810589)) (node (lf 2023615) (lf 1062940778772856870) (lf 2023615) (lf 2023615))) (node (node (lf 48929945346057) (lf 864770297587499024) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 9298276004821570879540) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 6789203534629336137736) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 115454224400444) (lf 3326245) (lf 3326245))) (node (node (lf 1318945) (lf 119852807553048) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 963883583645859918) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960527) (lf 909804095509331980) (lf 7449960527) (lf 7449960527)) (lf 3293529))) (node (node (node (lf 79174032212100) (lf 13423370264) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452199) (lf 112163609083932) (lf 11745452199) (lf 11745452199)) (node (lf 65426915254355) (lf 120959097602084) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615731) (lf 4563894308) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731940489) (lf 927847081589604387) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 1117024657037197352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942181) (lf 111058459811914) (lf 942181) (lf 942181)) (node (lf 2105585) (lf 1044928579018194986) (lf 2105585) (lf 2105585))) (node (node (lf 12550627475) (lf 864770297587630096) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 1080973874214862906) (lf 68723839311925) (lf 68723839311925)) (node (lf 1117024664621465828) (lf 990866690986704904) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359035) (lf 120954064437308) (lf 3359035) (lf 3359035))) (node (node (lf 352291) (lf 1116992771199516696) (lf 352291) (lf 352291)) (node (lf 12175328519692063694914) (lf 8855419053356566134862) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211049) (lf 1044916484390027284) (lf 7584211049) (lf 7584211049)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 29139809902597) (lf 1135009369000722456) (lf 29139809902597) (lf 29139809902597)) (node (lf 129206509478091) (lf 9298140915524447191126) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194345) (lf 747678909788897300) (lf 16175194345) (lf 16175194345))) (node (node (lf 109960827576452) (lf 117658683621400) (lf 109960827576452) (lf 109960827576452)) (node (lf 96218744414351) (lf 981896879422521372) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 129749620613156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599027) (lf 120952453562404) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 981890282822516800) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 918836590242381870) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 129749620613208) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 97861098766386) (lf 3227907) (lf 3227907))) (node (node (lf 8043618171440365453450) (lf 1080943082922639376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227950108) (lf 9298086856935755857978) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925227) (lf 945830694041976840) (lf 1925227) (lf 1925227)) (node (lf 3326269) (lf 108857557303364) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 138552156323864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129756131049612) (lf 1044909887320743944) (lf 129756131049612) (lf 129756131049612)) (node (lf 1126035163082014898) (lf 909808493555843092) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 7453250302387237781643) (lf 1135014318951071772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 1080962874132037672) (lf 133602945179827) (lf 133602945179827)) (node (lf 104576584825608357357961290) (lf 105015306321970) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419804) (lf 1062977062656868388) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220629) (lf 138551888470140) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 9297996781644673400884) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315726437) (lf 6789068426640514777096) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 909828284765143096) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682645) (lf 7896071233846752313360) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 8043708263219759530048) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15772246187) (lf 666609714691473420) (lf 15772246187) (lf 15772246187)) (node (lf 3227975) (lf 1044956067614490716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 6641611578635998052380) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7583948817) (lf 860278798225293332) (lf 7583948817) (lf 7583948817)) (node (lf 16712130803) (lf 828753594659684388) (lf 16712130803) (lf 16712130803))) (node (node (lf 13758505101) (lf 927837191689322542) (lf 13758505101) (lf 13758505101)) (node (lf 33538661834773) (lf 981890277923356712) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605853) (lf 127556167467068) (lf 68725718605853) (lf 68725718605853)) (node (lf 974943) (lf 8560118003799113007142) (lf 974943) (lf 974943))) (node (node (lf 5838675991) (lf 1135024766928781398) (lf 5838675991) (lf 5838675991)) (node (lf 105565532897460) (lf 1117004869854494772) (lf 105565532897460) (lf 105565532897460)) (node (lf 7986798631) (lf 6789149491433807593480) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 1044936275599753272) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 109961631989784) (lf 1319067) (lf 1319067)) (node (lf 1459221259480481796) (lf 981897981886939214) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980517101) (lf 801717703512834060) (lf 16980517101) (lf 16980517101)) (lf 3162451))) (node (node (node (lf 13356032135) (lf 864780748316999696) (lf 13356032135) (lf 13356032135)) (node (lf 1400973) (lf 918836589034422300) (lf 1400973) (lf 1400973)) (node (lf 133605361377491) (lf 12818284580) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950812216) (lf 97864319909924) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13892706443) (lf 109964250529850) (lf 13892706443) (lf 13892706443)) (node (lf 12349513906) (lf 138552156323880) (lf 12349513906) (lf 12349513906)) (node (lf 14832738461) (lf 129749620613188) (lf 14832738461) (lf 14832738461)) (node (lf 8658067569) (lf 801734199945347114) (lf 8658067569) (lf 8658067569))) (node (node (lf 84626873552489231146975240) (lf 1080943082922508304) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126004372998078634) (lf 9298023804341949300790) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282196226605860044900) (lf 828737102253850632) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 7785185340) (lf 3244331) (lf 3244331))) (node (node (lf 4362346521) (lf 819754091852234776) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 1117010369023246422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 909804095509397516) (lf 16175194343) (lf 16175194343)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3195245) (lf 155659) (lf 155659)) (node (lf 10773348921001831055364) (lf 1080969471201902616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 105012487553032) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731837160) (lf 801722102096216084) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 2885787659) (lf 89620666974236) (lf 2885787659) (lf 2885787659)) (node (lf 1974447) (lf 7896134290838605381660) (lf 1974447) (lf 1974447)) (node (lf 118211661586583) (lf 860285396503117862) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 5906137124) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570256915) (lf 1135012670153392192) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 1080973873409556526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 1062977062656868447) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 1062947375842623538) (lf 3318163) (lf 3318163))) (node (node (lf 33537050976269) (lf 918833289694183440) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 927851487286640704) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 1062924286098440200) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 1044950569250865220) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3309941) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1117024657037197336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 74774576095240) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867061) (lf 81371645575188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887580933094851559428) (lf 13423370280) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133603213631667) (lf 109963377033256) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439179) (lf 1062954527366152242) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 765703200144965670) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182836931262867980292) (lf 117661435977814) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 7896071253637961613364) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852630117) (lf 747672307484622856) (lf 7852630117) (lf 7852630117)) (node (lf 3490067) (lf 1062950674377441336) (lf 3490067) (lf 3490067))) (node (node (lf 990879889489084556) (lf 9298023783451228373008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231119008) (lf 8855401031261475225664) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930661) (lf 747674506507878412) (lf 68727060930661) (lf 68727060930661)) (lf 3195211))) (node (node (node (lf 2617319431) (lf 3383707) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 7084360458003596869660) (lf 58827831894059) (lf 58827831894059)) (node (lf 22549495824) (lf 105013293121556) (lf 22549495824) (lf 22549495824)) (node (lf 16577880279) (lf 1044926379994693668) (lf 16577880279) (lf 16577880279))) (node (node (lf 7526974222789667537028) (lf 1135002774548742190) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987412501) (lf 13691846696) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832853197) (lf 108864469516356) (lf 14832853197) (lf 14832853197)) (node (lf 2105591) (lf 909818389160493094) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 1135043456478969976) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261812) (lf 9150512901047276126260) (lf 136352328261812) (lf 136352328261812)) (node (lf 16577798375) (lf 8560036922513145774088) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 8707854095871248138296) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 98959536488472) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 1080981571735781462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484301) (lf 828739301813977100) (lf 16980484301) (lf 16980484301)) (lf 3408215))) (node (node (node (lf 22541129293829) (lf 112161125957648) (lf 22541129293829) (lf 22541129293829)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 14765670548) (lf 108864469516324) (lf 14765670548) (lf 14765670548)) (node (lf 140754200477928) (lf 909828284765110308) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 7600842263877932630150) (lf 981886984287633466) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 1135020364117164072) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 990900776048754758) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 8560118005998136262698) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378259) (lf 6641530507245635469328) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026805) (lf 9150512902146787754038) (lf 35738222026805) (lf 35738222026805)) (node (lf 136905372803303) (lf 8560117987306438590472) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457327) (lf 990902974870536252) (lf 3457327) (lf 3457327))) (node (node (lf 1319069) (lf 927840484519739416) (lf 1319069) (lf 1319069)) (node (lf 13490503816) (lf 1117024662674407536) (lf 13490503816) (lf 13490503816)) (node (lf 16040943791) (lf 1062926485121695756) (lf 16040943791) (lf 16040943791)) (lf 3293533)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 131954818023448) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 105012487749640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896947) (lf 801722105317441556) (lf 7986896947) (lf 7986896947))) (node (node (lf 9597722763) (lf 109964250284060) (lf 9597722763) (lf 9597722763)) (node (lf 131954281660560) (lf 9298239962830412316700) (lf 131954281660560) (lf 131954281660560)) (node (lf 135254360342678) (lf 945860936248999974) (lf 135254360342678) (lf 135254360342678)) (node (lf 9298289549712696230074) (lf 108857557303332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10403094675) (lf 113263121031246) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 7084369478396991160372) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990891) (lf 6124949611188743929864) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 945853786067976242) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663781805736280084) (lf 9150395787665754980368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 1135017070146060352) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 945830694444744712) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 7785349188) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 864776894657396764) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 105012756250636) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798452) (lf 891794097865015316) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1206980094371930116) (lf 131952334995496) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929061900174174208146) (lf 109963645501480) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733373595) (lf 909832140437930040) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606910172) (lf 801731997700866086) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 99516339626117) (lf 136353133650040) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953443865) (lf 112163609280564) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852564517) (lf 74770817515528) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 101160975892536) (lf 3326229) (lf 3326229))) (node (node (lf 778273) (lf 1135017066924834832) (lf 778273) (lf 778273)) (node (lf 614467) (lf 9298239982621621616704) (lf 614467) (lf 614467)) (node (lf 1639378441399517284) (lf 891789696731217932) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359055))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 8855247889082935050268) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668972421186) (lf 1062930883168428052) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 93462515236900) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301739535) (lf 963877534721294388) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 131954818023464) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853149) (lf 115461539381316) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 945847186716393510) (lf 2056431) (lf 2056431))) (node (node (lf 14429905047) (lf 783705503086870544) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 9150566944242804670516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 765686707470549000) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 1062950674914705464) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 13422100504) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 1117024662405972080) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211047) (lf 828739305035202572) (lf 7584211047) (lf 7584211047)) (lf 3211609))) (node (node (node (lf 9740061028098481635332) (lf 107212852920344) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11142328850567594852390) (lf 8855301932278463594524) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1802388) (lf 115455096930340) (lf 1802388) (lf 1802388)) (node (lf 1153058410315186360) (lf 1044936275599491108) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10035172900632860393480) (lf 109964250579008) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424633258023) (lf 1135024762163740712) (lf 65424633258023) (lf 65424633258023)) (node (lf 17181671584) (lf 108859436556358) (lf 17181671584) (lf 17181671584)) (node (lf 17249018097) (lf 1044928579018129450) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 918820095554453520) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860085) (lf 8855301948771138011194) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789388489) (lf 891787497708158984) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309875) (lf 129749620555836) (lf 3309875) (lf 3309875))) (node (node (lf 1335331) (lf 864791188308672536) (lf 1335331) (lf 1335331)) (node (lf 15570903176) (lf 8855401038958056620110) (lf 15570903176) (lf 15570903176)) (node (lf 8855513644349823500462) (lf 81367887282196) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 30239724199943) (lf 117661435084824) (lf 30239724199943) (lf 30239724199943)) (node (lf 121509793849485) (lf 909832137216704520) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880243) (lf 8707691946493453205524) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 112163273539612) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 837768490630152232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 189124053770326) (lf 105014769516586) (lf 189124053770326) (lf 189124053770326)) (node (lf 68727329366109) (lf 127550328864804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 131954818023459) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558569) (lf 9297978767246163886132) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990819) (lf 630578720528236552) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 1044932977870307378) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 9297996761853464100880) (lf 86322065875085) (lf 86322065875085)) (node (lf 70922862567481) (lf 1080976073640771648) (lf 70922862567481) (lf 70922862567481)) (node (lf 16040943819) (lf 8707908112678497615880) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 111058459754570) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 963856087935942684) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813011087502) (lf 1062926485121916940) (lf 113813011087502) (lf 113813011087502)) (node (lf 8121147495) (lf 1044916485195890708) (lf 8121147495) (lf 8121147495))) (node (node (lf 13758472331) (lf 837765199141748782) (lf 13758472331) (lf 13758472331)) (node (lf 31339638579237) (lf 109964048203816) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126020867820241050) (lf 6375899196) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1007735) (lf 828753595465138214) (lf 1007735) (lf 1007735))) (node (node (lf 810733704834072708) (lf 1135020366734786638) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 927853685504589876) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892455) (lf 1044909887320260616) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 891813887195267128) (lf 3375389) (lf 3375389))) (node (node (lf 778263) (lf 85764591550488) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 119860459274330) (lf 1728707) (lf 1728707)) (node (lf 16980484331) (lf 6789149493632830849036) (lf 16980484331) (lf 16980484331)) (lf 3211601))) (node (node (node (lf 11208351879) (lf 734172510832263184) (lf 11208351879) (lf 11208351879)) (node (lf 12550758539) (lf 918834390011133980) (lf 12550758539) (lf 12550758539)) (node (lf 14698602707) (lf 105014500835364) (lf 14698602707) (lf 14698602707)) (node (lf 66528305946681) (lf 97860561813540) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956871) (lf 1080963977066709046) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299813) (lf 117661435084840) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980353229) (lf 120952655151172) (lf 16980353229) (lf 16980353229)) (node (lf 1958079) (lf 91267250290726) (lf 1958079) (lf 1958079))) (node (node (lf 31337759285257) (lf 112159849906192) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 900825490804703286) (lf 138001260109995) (lf 138001260109995)) (node (lf 1908841) (lf 801715504489578504) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 5906137148) (lf 3326247) (lf 3326247))) (node (node (lf 2214830105) (lf 131948911853592) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 981897982155374670) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960495) (lf 76971720015884) (lf 7449960495) (lf 7449960495)) (lf 3359067))) (node (node (node (lf 900799099506311300) (lf 13690495000) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452267) (lf 1080973872201596956) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587159) (lf 120952655151140) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615723) (lf 108856349261860) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805715085) (lf 927847087293972544) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 1135039055815114792) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 1044950569250971730) (lf 876647) (lf 876647)) (node (lf 2105537) (lf 828760191998033970) (lf 2105537) (lf 2105537))) (node (node (lf 14698111123) (lf 109960826781712) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 1135017069743407162) (lf 68723839311901) (lf 68723839311901)) (node (lf 1080992019110461640) (lf 1044909887320457224) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391803) (lf 1062977062656868412) (lf 3391803) (lf 3391803))) (node (node (lf 417827) (lf 1135007169977434136) (lf 417827) (lf 417827)) (node (lf 12175256455500754599946) (lf 9150566958536455831630) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194665) (lf 81371645378580) (lf 7584194665) (lf 7584194665)) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3228009) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 109964048203800) (lf 55528894308389) (lf 55528894308389)) (node (lf 113813212455051) (lf 9298276037806919712880) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175177961) (lf 765693304540315668) (lf 16175177961) (lf 16175177961))) (node (node (lf 1138699) (lf 117660831105048) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1080976071224852508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 12818743332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599019) (lf 127550328635428) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 1080969474624847936) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 900825490267832366) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 7785406552) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 1044932977064640562) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 1116971880478474256) (lf 1286173) (lf 1286173)) (node (lf 11658900736126696718364) (lf 9298239979323086733370) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7449976939) (lf 74772696825864) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 111056580591684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3178869) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652258) (lf 963883575726948376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1062970472097464460) (lf 1062954524547579912) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727597867123) (lf 81369766526996) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1155085) (lf 95668450738216) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 1135006070465789992) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357961242) (lf 105015306387506) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 127551134302244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 29139004465171) (lf 113263389204558) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136281) (lf 900825490670485556) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852597349) (lf 666607515668217864) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 101160975827000) (lf 3408145) (lf 3408145))) (node (node (lf 121506840682637) (lf 8043645186436697161744) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 9150512907644345892928) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9224444023324234301610) (lf 666609715228344332) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 10920940896786378424328) (lf 918829991964557340) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 22549495886) (lf 860285395295158292) (lf 22549495886) (lf 22549495886)) (node (lf 16712130791) (lf 91263491948580) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537246853) (lf 981880387217866798) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299827) (lf 1080969471201902632) (lf 64325524299827) (lf 64325524299827)) (node (lf 191323345494106) (lf 129749620613180) (lf 191323345494106) (lf 191323345494106)) (node (lf 909407) (lf 8707691956389057855526) (lf 909407) (lf 909407))) (node (node (lf 3691175955) (lf 1080983768276009050) (lf 3691175955) (lf 3691175955)) (node (lf 1116998273120780468) (lf 1135019268364009524) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6912794663) (lf 747672308961034248) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 1062950674377670712) (lf 3408159) (lf 3408159))) (node (node (lf 1319063) (lf 112160655245336) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 1080977173689270350) (lf 1630279) (lf 1630279)) (node (lf 16175177933) (lf 801717704049704972) (lf 16175177933) (lf 16175177933)) (lf 3277139))) (node (node (node (lf 7305658333200028598407) (lf 864770297789153296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941675) (lf 7600896313666168111132) (lf 1941675) (lf 1941675)) (node (lf 8929206034056095482002) (lf 6375833636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445145505848) (lf 101159096746020) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745222791) (lf 112162669617210) (lf 11745222791) (lf 11745222791)) (node (lf 101167217918100) (lf 963883575726948392) (lf 101167217918100) (lf 101167217918100)) (node (lf 139103053652125) (lf 12818743364) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067521) (lf 828755793951522858) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210772) (lf 1116971880478343184) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004372998078618) (lf 112163609296950) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751488355205487820840) (lf 828737102790721544) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309867) (lf 108857557303356) (lf 3309867) (lf 3309867))) (node (node (lf 4362346513) (lf 864790088797028376) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 1135024767532761174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 945832893065232396) (lf 16175194319) (lf 16175194319)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1116998268757737496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410416439435) (lf 74773166325768) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 7305712375291212873748) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 783715955829489692) (lf 5033271307) (lf 5033271307)) (node (lf 1581201) (lf 8043708243428550230044) (lf 1581201) (lf 1581201)) (node (lf 135804116066455) (lf 860288695038050342) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 127550328700964) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 13691846819) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 1135017068938100782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 127551134302303) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 97864320057394) (lf 3326211) (lf 3326211))) (node (node (lf 51131384569869) (lf 7896017190651223769104) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 981894682815184960) (lf 516151) (lf 516151)) (node (lf 7449960491) (lf 74774575874056) (lf 7449960491) (lf 7449960491)) (node (lf 3473729) (lf 120952453791812) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3342709) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 1135043453861691416) (lf 31338833174565) (lf 31338833174565)) (node (lf 5302214671) (lf 105012755988492) (lf 5302214671) (lf 5302214671)) (node (lf 13724936103172250681444) (lf 1044916484390289428) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1206973497100812292) (lf 13691543592) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6863008549520194945170) (lf 112162400288808) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139091) (lf 105015306780722) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 765703200681836582) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 99516339626131) (lf 119860459233370) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339638497305) (lf 8855301945472603127860) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315693637) (lf 765686706262540296) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 101162854875192) (lf 3178773) (lf 3178773))) (node (node (lf 990878240020267148) (lf 112163608985616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 9298122889031309770816) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408036) (lf 828739301008506892) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244363))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 10994520702000933650442) (lf 900818891990007836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1728595) (lf 81370236354580) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 1062940778772611108) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 837768497676632116) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 113263120072744) (lf 33538930286629) (lf 33538930286629)) (node (lf 14832853149) (lf 108858027065412) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 990883183661121574) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 1135043458626453624) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9298086853637220974644) (lf 1531963) (lf 1531963)) (node (lf 15638257863) (lf 8707610875103090622472) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 990893080876646456) (lf 3522847) (lf 3522847))) (node (node (lf 1269903) (lf 100059182333976) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 1135024767264325718) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368016167116) (lf 828739303156154380) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 112163273441296) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841409253391) (lf 900825489059872796) (lf 25841409253391) (lf 25841409253391)) (node (lf 14765670548) (lf 111063492804644) (lf 14765670548) (lf 14765670548)) (node (lf 1153058410315186360) (lf 945857082320945188) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1187857) (lf 1080966176089964602) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 981902372551442472) (lf 31339772796967) (lf 31339772796967)) (node (lf 2097372) (lf 1044943978019749958) (lf 2097372) (lf 2097372)) (node (lf 17249050873) (lf 8707691958588081111082) (lf 17249050873) (lf 17249050873))) (node (node (lf 3959660571) (lf 6862891436130552741904) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 9298276005921082507318) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789404873) (lf 8707691939896383438856) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162419) (lf 1044946171204288572) (lf 3162419) (lf 3162419))) (node (node (lf 12953329809) (lf 1080962874132037656) (lf 12953329809) (lf 12953329809)) (node (lf 127556839325832) (lf 1135039061183922288) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040911055) (lf 76973599129612) (lf 16040911055) (lf 16040911055)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 25841275035655) (lf 136352864600088) (lf 25841275035655) (lf 25841275035655)) (node (lf 8634058123378647646346) (lf 105012487815176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 828743699323617300) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 112160655302684) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 9298275991627431346204) (lf 1466419) (lf 1466419)) (node (lf 135254360244374) (lf 105014501474342) (lf 135254360244374) (lf 135254360244374)) (node (lf 2072701) (lf 111056580591652) (lf 2072701) (lf 2072701))) (node (node (lf 12013707411) (lf 117661167542358) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 900819993112264756) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925315) (lf 6789032397843495747592) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 990889780731117618) (lf 3326217) (lf 3326217))) (node (node (lf 85837127663781805736280076) (lf 9297969740255699828752) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 927853686309896256) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 1044909887320686600) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 1062977062656868420) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 109961632088092) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717199) (lf 76972189843468) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936103172250566708) (lf 909808496374530068) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731940491) (lf 138549404860456) (lf 9731940491) (lf 9731940491)) (node (lf 8929061901273685835922) (lf 112162668757032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 1044940129259290680) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105000063196) (lf 801731999043043366) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10537312389) (lf 138552156643452) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 981894682009878580) (lf 66524816023593) (lf 66524816023593)) (node (lf 6778560549) (lf 74771354386440) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 1044936275599589432) (lf 3375385) (lf 3375385))) (node (node (lf 221207) (lf 963882480107700240) (lf 221207) (lf 221207)) (node (lf 680003) (lf 9298276011418640646208) (lf 680003) (lf 680003)) (node (lf 1639378441600868452) (lf 945832893064970252) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3457359))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 12550791339) (lf 9150395794262824747036) (lf 12550791339) (lf 12550791339)) (node (lf 12470404365078690807826) (lf 81371645599764) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2039929) (lf 93464394285092) (lf 2039929) (lf 2039929))) (node (node (lf 5301723147) (lf 1135014320561684532) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864357) (lf 136352864600104) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810637) (lf 115455096930372) (lf 1810637) (lf 1810637)) (node (lf 2056383) (lf 91265371242534) (lf 2056383) (lf 2056383))) (node (node (lf 963870385950048390) (lf 810727101253746704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550600218) (lf 9150666023434607001652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 765686708007419912) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 108856349327420) (lf 3260709) (lf 3260709))) (node (node (lf 1564815) (lf 13690535960) (lf 1564815) (lf 1564815)) (node (lf 127008023060679) (lf 1135039060915486832) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 76970377838604) (lf 7584211023) (lf 7584211023)) (lf 3227993))) (node (node (node (lf 110510650499207) (lf 95668450738200) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567594852366) (lf 9150449837458353291292) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 12818513956) (lf 1761367) (lf 1761367)) (node (lf 140754200363192) (lf 1062950674377408548) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 9731956877) (lf 112163072270400) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 1080983764853276712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2097312) (lf 1044946177043005514) (lf 2097312) (lf 2097312)) (node (lf 2105593) (lf 93464394498090) (lf 2105593) (lf 2105593))) (node (node (lf 12550643867) (lf 9297861653864642740240) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 9150449853951027707962) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835899593) (lf 909801896486076424) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359031) (lf 7785349180) (lf 3359031) (lf 3359031))) (node (node (lf 303139) (lf 109963377033240) (lf 303139) (lf 303139)) (node (lf 1663051) (lf 9150548944137946316878) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 81368424153108) (lf 1974385) (lf 1974385)) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 119860458373144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130305886871693) (lf 945830694914506760) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846315731) (lf 828743703081713684) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 963877533110681628) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 864790088797028392) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 189121973370904) (lf 93464864260138) (lf 189121973370904) (lf 189121973370904)) (node (lf 68727329366077) (lf 129749620555812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 131954818023491) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 7084387492795500675124) (lf 35737953558553) (lf 35737953558553)) (node (lf 1597603) (lf 8559919828922833928200) (lf 1597603) (lf 1597603)) (node (lf 3244301) (lf 1062947376379822130) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230805) (lf 900825488254566416) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 1117004870659801152) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943787) (lf 1044909888126124040) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 115456506265682) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 1080949679992406044) (lf 57727112224777) (lf 57727112224777)) (node (lf 130855776895118) (lf 76973599350796) (lf 130855776895118) (lf 130855776895118)) (node (lf 8121147479) (lf 1062930883705405460) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940485) (lf 864786796906020910) (lf 9731940485) (lf 9731940485)) (node (lf 31339638579221) (lf 112163071459368) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126020867820175514) (lf 12818513980) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1007727) (lf 7453313359374526644262) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 981902379597906006) (lf 1237015) (lf 1237015)) (node (lf 136901614297269) (lf 963882482523619380) (lf 136901614297269) (lf 136901614297269)) (node (lf 7986815079) (lf 1062924286098178056) (lf 7986815079) (lf 7986815079)) (node (lf 3391773) (lf 909828285704781880) (lf 3391773) (lf 3391773))) (node (node (lf 516111) (lf 810733698323546136) (lf 516111) (lf 516111)) (node (lf 178127595151426) (lf 131955087179888) (lf 178127595151426) (lf 178127595151426)) (node (lf 15906726093) (lf 747674507984289804) (lf 15906726093) (lf 15906726093)) (lf 3244369))) (node (node (node (lf 13355835527) (lf 783715955024183312) (lf 13355835527) (lf 13355835527)) (node (lf 15772115115) (lf 9297978754052024352796) (lf 15772115115) (lf 15772115115)) (node (lf 16309215443) (lf 105014769303588) (lf 16309215443) (lf 16309215443)) (node (lf 66527500640313) (lf 97861098684452) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11745239183) (lf 1116992774085738550) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299797) (lf 119860458373160) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832738461) (lf 127556167467076) (lf 14832738461) (lf 14832738461)) (node (lf 1153058960071049406) (lf 1044926379995103270) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 48929945329673) (lf 927820693310210064) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001260109979) (lf 918839889314185270) (lf 138001260109979) (lf 138001260109979)) (node (lf 62129454243881) (lf 801715505026449416) (lf 62129454243881) (lf 62129454243881)) (node (lf 3424553) (lf 120952453627964) (lf 3424553) (lf 3424553))) (node (node (lf 2214830097) (lf 136347495235608) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 1117005970976735310) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927727) (lf 1044912086343712780) (lf 7449927727) (lf 7449927727)) (lf 3391835))) (node (node (node (lf 900799099506311300) (lf 13691543576) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745419407) (lf 1135017067730141212) (lf 11745419407) (lf 11745419407)) (node (lf 65426915254343) (lf 127556167467044) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615707) (lf 111055640952868) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715081) (lf 927847081589628992) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 1135043453861691432) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 1062964968028889170) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 828760192534904882) (lf 3162371) (lf 3162371))) (node (node (lf 12550627467) (lf 112159850037264) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 1080976073238118458) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117020816129425608) (lf 1062924286098374664) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440955) (lf 127551134302268) (lf 3440955) (lf 3440955))) (node (node (lf 1368227) (lf 864793387331960856) (lf 1368227) (lf 1368227)) (node (lf 12175328513094792527882) (lf 9298140911126400680014) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657969261) (lf 6789149498030877360148) (lf 8657969261) (lf 8657969261)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p25700 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7fc115422783fe089a116c1ff04590abe10182ae8567080c1594467877a119a112c1ff04490f961dc83e486130e5c184430d872e0c3215bc203056d0ac610182b0856b080c15a42638402098a1f3c3b907cd0f8e1dc83e287bf0ee41ef43e187720f8220ac3bb0829105e1dd841696c70ee484a451f8a3e2d8a0d8c20303613f961cb8fe48b6f07fc2db50a5808a41d409e4739906e1ce21f8cfb7045615441f842298ab608a23a3c7470385416e82d83c48edf1dbc41f88270c651d7e41b875e8fa31fc43e84779906e1de2851c69316a9428612b8362a13f05dc0d5509d8c66426e1e290998f3e20b284bc73310594256032855b07cd038e07380e3005541be2888021205113ce26c84f29f6705fc7d94b5d96ba41bc4ea831f155941be19a906e96bb281c5ae83231579424e0f0836f02de0652848c5390afd1d0e3ca8742a11f1a241b2508d8bca178c2904835906e20d2845d08b211a274c19089cea11b0ce41938aaaa1170cec192833713e942262a8857aa10f0164842c04500f541e6820879695632ac483c5083877a11c2840c6f10b8a1ac283fc65107ae125a4d9ca1700de26ca83ec36f140541ee1dd85a50a412d8e288802104550d9e1ca836695632d8c19a831f15612d8e564832316c541e64fd89df063a283a83bc019004201ea83ac01d00f515662ac85550dbd41ce12b8364853b07f414e50718d120d9a5c0cb9f15120dbc5c0506f93ee0c74503471590121c463f787148c2b07fc2a882268a8b034c13c421f8a8a185417a8501043e1c443fe4369872a0da2836c3950d120da2835c177035941a6371862d0d51419e294856a8be317c42f68520a0cb07ec04682549b531bec27b4da39b52058c0af8da29b53373c0ae8da8963716340fd808d1ffa09544f8cfc70e350c6e18d89f120ca2c5419c8b1aa0cb0c7c1938b3093e30c6c4f889e50642279a831c6d30d9619d27e1c3b50b263f0c83043c380760f0a830c1fb012209523cfc7ef0f3d417e083803d05c23f747ec812a8e671fbc399505d8c16181436f505b8f421cd63c387349f6f156c7db50598daa0f4421d505781c210fa1d6c3930dfa07cc1d650558bb20e44069827690372114423881aa0a71b9c1d146b98196030405d86b900ba00aa828c3b1078714bc1e14ffd811a4002407c52d1ff91d8e298880b101e20fc41887630eaa3f147fb504f8a6216340fd808d1ff6094c826cfc70ea1412e309810502560a74820872ea0931a1c37786dea08f1bf481f50458cd219ac36f50438122094a820c83f0edd40fe0f984f6a07b0384080503ba07608ec11a8e48a0773af41188e68a07340e429a85311f3540e6748852d1d2540de091846685f30e3c17c5035806a0f0c03890338cee1e62818c035078540be1dc805f01d60f9a114c1ff00ca0a04114502d85fa3eda815c7890ed321343b441d78396075c080473f908e1cfa343c6870d0a1482814c1ff0451409e04d84149f6f07fc7db50258b42105420880250d161482811c393075940860b884a8a03f176410a82789f9303ac7e4501d8136105a231c68b08c612f280dc3950d22178c36f501989b613ca80bc3950d261b7a80ac5710cd906c63118123056506be0d781c50361404e19a832316bd4046295820ea01f151c02983cea01b08c4805c20d201301cc389c7530cef210438946738cee1b3433950079fd61d52802c1870279400e11f820ca00300bc7ffc0f3015d1c1e3cd85fd0e0e203c2d84ff18e021e5a386cf351ce23fc438643bf87620efa7fec69f0b69082e0fb820a9ff707dc01c82109ff3162c2d84ff783ee3fd616e8210878b0ec41e24ff38b1a16c27f8ce7100823cd27f7c3c30b6a3fb63cd8feb9062203a7f4c2dd1fcf1a7c31a4fe39fc61d8a384c709105618d2386cf4903ee148c386821105ba3c9a386c3b10a461d64386879f07893f9632a815506191eae3d58fe3907e1e5a7f0c533007e0f127efc10702593f7629a82e104213f6e32a815509293f663ab8731902e1cc27ebc0af1fab11142d84fd38f5620fc38d4fd1828a18fc0b48667010b1cec3f8883a8107021400880829f9b0eec7e645b78aa20c0c030822a8b6716dc27c85b29f9f044c09e4fcd8b4a028c20a4fcb8d220d923aec4fd0ad1001e00380050eb9044e08a811303b13f262f9843e9f4f17cc22146b9833a068c05d81d902263e9a35bc6b70d961ae27d3c1ff019a00ac0ce81a31f4d1d76309829c8e231c443ae47a3907e1eaa380c7010f453f1e41f87629f8b001c001858d04a51f1e38487c6900b15041e647038e0620123b9c7090ee53f0e1ff8fc18ece1ec638687b09f7f1dc43b2c8310ec93ef6317849f0ccd1ca640f87289f77053c0a9802a9f7305440a6802a9f6f019411543a587160e927dac2e3022e0aca18dcfb51f6e0ccc18d89f49f6f3ed45b18319141d3ed61968315065627ea7d7c17702ea3eba7d8cf4f05ba39ca7d6c2fd069108360fb820c9f573eb47d88faa9b8b37146d882cb1bc13ec67d88e8b057a3c227d9c6d10d9609741b44fad9f5a0b4c15d82cf1cc93ec616082d71cb93eae7d68faa9f5f045c015851b05693eb67d682c705ba396a7d6ce7905863c0a7d5ce671dfa0b2c7974fa99e5617f47964fa780c207621e0c3b1078136867d38fa9005e00cc6d04fa99f4e348401c8d109f4f00c401b803d1a25) (q (ReplayFast.packedGroup 6 0xf1482ac0af02db1c943d04127824e05b27b6c7030f312d6e0f690fa96af032c835484ba266433c4254b55a1d20e9a5a2c69104be0da2598c3952229295e022903100552656818807a9097212c8648b4509c62d1452b912d166207845ad90d50f221d043c3837d098613445aa81710cfe06542538125089e11c2425c84b132a2c8a5a6c6f109dd2c8e37984ee932b212c26e8b4490972d6c5a289952266212c5ab8b018df613ba425d13314ae44b459881e121aa1e443a08787088a2d3442580a7160213145aa8403880613c427781c50d9612fa580c37d03c2437c0cb910302e243cc8518b22909711145a6913314ae212c2628b550806108a425c445169a44cc52b912d1662078486a87890ed21e443c386e706fa437c7e48f6d084e2c042d4905521ee1a04425513389ae2d1223ec78702e219fc0e1847d094d44c61ea843ca25f1cfc0cb512d968a42ee0f986fd21754276379909ca2570f54220501983da1bec80c5129874a065c893c7410f21449637990d2a24743bc1e244e18de61382890c25720d943f60b7837721f943ce0b5817121e5447e0a18168a23b1bf427a511b8b9a1ada88cc26304d5445e32686dea22b1a341b391138c3a1b7a888c5e104ed443e0f5906aa21b15ac885c7030ea544263d88748a20f1a441b4510583e613ce37984f2a20705bc1b78196a1ab0df486a51018db20a1a87fc16f21fb1a041ab50fb8df613d287cc6e721ef0e9435590f5902e1e2a879c4bf16a92036381880ca1e31bcc26e90a8a1df1d6c3d050ed84b6169a875c3a321d31cec0b450e79f720c3a872c693098105b60b68194a1c7170c29050e1817e02dc0154849808e033239ec7dd0e791d0e3a18848a1bf0fdc2018fe916a9437602c9028a1b717a430650d98aa240a286bc14502d1435637383a4a1a7137427744e183da138427a50d18df642e281fc6fb207d137e26f90cf83da13c2866c1cf0201432e26b90c983e213c2863c171098a431633f84a8a187130c27850c183da136c27850bfa14e401c2da50bd88063f2285dc4d709e942e626b84eea16f1b6424b50b583c242ce37683a4a16307c427b50af8e561e42411c793104542b637f8796a157130c27750a983e213d2850c335073d42760f884f2a11707b427a473b8e761e42839c28f0105417e2f08278a0a7091c30087611045412e3e3879ca08719fc2535035825a0034059503180aa015c0ec470b8e161d22812c5390af540860e187faa02b179c22050118a664272806c53921113fde2f3860c9fdf0f4424b4fe98cfe20127eec1550caa3f6c22f831102460ad27e8c1230c460ad27e1c6a90a5a1aaa35cc0470d713ebe1d88fee87e307fc1f8421f83f2087a558c1fd2095215e1d8903490ab00cc806485389363f42428c5351fd1213e1018fae909b0e54850484b81223f0a2a2c3910a89211e1cc9072908b422c55848418716414a41fc1f720bd20de1d890309063164c821480589d240821d9c3b3100920ae01e8fdc904b14d47fb481f83ee40423f8c3bb20491fbe32390148fcb1bbc359429983fa0a62104c1f704110e9e1c583a684ef0e4413b425183f6094212ac1fb04a9094e0fd825287930ecc1e443cf87660f3a17dc38f05f509e61c8827884e70e4413943ff876a0ffa17bc38f05ed09d61c88274841f07dc107424f83f6093a108c1f704210a7e0fe829e853707f414d43a387160e8a1d0c38b07410e7e1c5839e8f2b00fc1e04459876e11621e5c3b307950f361d983cc88ab0edc22a4457876e115a254c4e90951129627484a48e5b1e5439647938f2a1e4a3b0c7950ec1070e3f881c282231fc408847418fe21d023dcc7f10f711e1e3f887e48e571fc4395473b8fe21cea007c787001d1e163c387848eb71e1c3ad47258f0e1c9238bc7870e2d1c2e3f7870a8fdb1fbc3f647db8fde1f6a391c7ef0e451f263f787c8903b207c40e47b7903e1eda3b6c81f0ed9186641b86188a9320dc2a447cf906e1f3a40bc84710891f7e42387de8efb211c3be47f7909a1fda387c84d0e1d1f7642687dc8f9721343e547b5909a1ed23bdc84d0ef51dde42687769003205c41547eb902e1faa3ecc8170fb11e0e40b87828fd320c43f447bf90621efa3d7c8310f5d1c7e418871e8fab21043ea47bd90821ef23a6c83f0e991bfe41f86fe8f8b20fc3e246c990a61b223ffc8570d911ff642786c88ff7215436447f990a21b223fbc84b0d91186641286188a931ffc2a447f590021522280c7f90a011fce3fb85008e9f1fd4280474d8fe614023a5c7fd0a011d263fd850083871d340e147458e96070a396c74f03851c663a481c28e1f1d140e141118e5a0442049c7190125003e387800e8e171c2c00747058e0a003a37fc6ff001d3fd60fb852d1fe90d661c6835886ab0e341aa4357871a0d5a255c4e90955129e27484a6890b13ac242448789d6121a244c4eb091110ce276843287fb0ed41fe4401876a10021fdc3b507f5116e1db845aa11f0e54847507b840241ea838c39520e140b62ad902ca0c3164c83050378c4640da80ec3bb20393f861d88fe0a14f14c47fd509583da4062813c3bb204d403e1d9900e9f970e547e5428787320a1a20cc3bb0831104e1dd841288230eec2084fb584063ed2185c39706150c3e1cb830e86230e5c188436b872a0daa1b2c39506c90d8e1ca83628457) (ReplayFast.packedGroup 6 0x419e6558c0d107e14ac8d4823f22c2419a8d4ccab181a20fc29586b52352084416191baa353303441f852b2245337e21683fe9957303435a80412371000635a883f181a00cc8d480390082000440f918f199a30d420f91c119a120fe35a916b107d308e0628294907f308c8cc883e984746646068c2300661ad466f820d042208ec15c91af19560b0c8db4cdfa3321d643cf906719bd46fe216808f07fd419e6068033078940063919000981b46fc8338c0d18d146162a08568a0cf419c634510d8dba1b441cc839303ae183414a5067a33231fc1ca83990d6a0e5c113850d044a006c131853d0a52207c1e287990e061e843928c5f20ce17dc2b286572345419e1cc8393052a03bc06291ab185d40ce083812a903f1ad48c6881e981b010401a8c0c99ef14541314cef98c245346394cc5811a023c64e91a119a1328601a83c5206601ca60dcfe30789207e40f883f907e14ac2948c68907f337c29b8c7e903f1ad415e883f103e45ac8c78cef19be308c0278041072e0e641128227235e006c286853d19560e541cc826319420844662875106a23f1c3809061079a33dc2158414903f1ad441f82bd103e306a608c50d0b9d207e35a881f0cae0e5c1cc916b044e14f46738c11047e30aa608c04120cd207e32b8397073245ac11391af0a7a304460b8ca7047e443440f4c1180823044833c20f0ea61c0c8334c1b8d6a20fc15e918523860af441f91b3182301041d881f7072a0e5c1cc823f044a089c8b591af2352006c2868c1304c6184c60882110ea21c043a685931835470e35a91c30d6a47148dc820ea38b1d4c38186b5231e33342a091c50ad5471e17591b505c947161cb83930cb60d2c65951858d6a20fc15e918519cd470e11f8c1ca38310b41e651bfa2d61ad28dec10f0dfd46e60198c1ca36b0e541cb91ad822e0ada41fc2bd18d220fc8d1c397072621141a58c62907f195c8b58c0d235e00d463083c5190e1e74309883ea2f345e454d4349809e01d218dc65706360d2465942bd857246b415e8c69194e46061618cba857b0ae48d682bd18c20aec8c08c6285770aec63242bd857246d416182bd237201041e291a3237745ac60a51b9a2d646de1cb8393236e0d1465b51b7847e30528dad1ad1956458c11f916b182546061cb8393230132a665491af872a0e5c1cc91af044946ce02091b1a246083a8d7c01d056e143c11351ad872a0e5c1cc82b1055e143c00e822c8133026413151ab811a02ba60ed16b182d306e8c7839707320894113916b0096006c2868c1b183a105421583b2a353463c1cb83990a7a150411680591835469e3808797106d469610687510eb21d4c38087110e060f3c03a856b093633628d1c03322c146861ca8399233f16940518262903f00cc165881ea33b442c2b4519b8b1a1d328ccd18d0d69465e399812ca32b164c1ff47c785720d123d3c7c70f4d464e295910d103d464627680d90385463e1cb83990ab60194116518d872e0e6430a518b8af219b2649c5992039317600d80cc8d6b317435a82b91926462629b91849faf1d443ac87550f461c8c7f58fd707fd461e8938194a30b01048c1d123042145c6256901c87cb016c1f2516f8122164c200516d811e02ca8a6c395072e425e0918623056d41962cc85ce9fb33fac2d74fbf8412325e38f80ae992b000c00282551f7e0a7a648c12b212e18ca647c36f1649296604680b2949b0d442c690648e3f1c7c3aa4a4b949a292c1b88a58991b00f40958fd9041d322e020914c988b153c1f24b198c2e043c22c483f900218ca35ac395072e0e4c6478c5d0d6a32340d890fb22da32546228b151536325c41f833522dd2c4e40087568d6b31741cb839322e2323c648839707262c541ca8b130dae1b441a8837106de322c58e8a4904ce1ad42738b18a30345d41a34c8f872e0e4c1a28c8ea2ff184c319517d8a6a184c8bdc63322e720bc3ad8210991f45cc1c98c8f22f345e418e832313cd45e64e6831f153d45de1cb8393068945d636886db0cd945ce62e916d191a0e5c1c99171857a45be1a28c8ea2db0e541cb90fb188a325c1708c5ca2d70e5c1cc916980b20892243c49b090d459e1bd8840871b0e3434087f6a2cb45945938371164145961ba837b16e11dde3bb8788a2c701041df9161a1de08321acc68302e60d62889c62122251aae34086aaa2bf13dc8aec1c9087d1c4e019823b0a6a0b5c03a8713041d456e0c18693097945663778670a2af1bdc338515581b60374015515389b6422e37b908aa15f42bc1d3515182de1a041aa44dd89ba454288ec1f32239454637985cd0d69453e32983108c871bdc27b414b8c86052c17d4487828a18fc243514d8a6e0f128a5c2a706cd452619381430c820bea8a3c1550931048631f8664823b048408e81d8a28b04e40d550ff95ca2adc87f8a38a28707941bd86e706560e8a8a0c39502ee0762895c0e90bce44aa89fc17706d144f62f980eb088118be84c862ea277055c0ec5139857243ec7d5435786ae1df63be878aa26f40ac13b45838ed21e241d345818b02140c2c1513584ae0da2899c45d092944b638c873902c9445609481dd0329440e33f86aa8f031e040ca50fb822e0aba879c155092d12ee1de83bb097543a600e813ca1bf1d040ca44bf8d961b3c25f81cf087d1e063a08780a14711747ed506b8076))) (q (q (ReplayFast.packedGroup 6 0x14946564ab1859a2ac28efc52b23bd482e01c820c9fbf00dc7ef520980760f128c8c391232142860f190a0a03f0e4480f4c61808231828a8c37722a1137634484dca40f135c27850d583c243521e1c3b1078520c60fd8830905707dc4154891a40e2244479836f114522461b8837d1121481e471890d06ee224a902c529106d480e046858d04a5480629983c4a3ff12b420b50f38caa43ca8fec54b0a9a1b7a894c55122510be632082f896b7095c8b544cf899e2d6a1f0c06307c1017e02f81d8a3f703642f08432a3f30e7c8158544a3ef07a406e81d8996f0004119822f196d221e88982b482cf07940b34885910a221c29051f583c2079c0f28950a3e734ec6b0cd61058635e28f8c5eb0a41100e2668402a3df028425a8416818707a4061903c906707ac81147cb8f9620ca8f6c04300b247ae07d807aa3d3049423a51e7878e0faa8f2c1f710564134418412d86de04b2801c0332005478e2338470a3c30bf4159801d1925477e11f820ea3bb1e5c1df519b83f614948cd51db82ce1cec1d151d98c2218ca8ebc023027921560268854a3ab1e8439291aa8e0f1c1c1e251d3814e09aa8ced19d04193fee16e8ffaa3a3045c09e51cf885a0f327b6cf6d07894736820829aa00714ac80144538dfe114c3a651cb809a03cc65051c9808a016404051c5822e0ad27fdc52b1ff53f561d883c30f2e1e8c2c58cab0f363fac3d08725007614947ea8cb0a3871e8439280b2879b014c2a383cc8e0b1c148e0c7af195546ee19d88528e131c243ce51b98a2a119a8dbc0a30b4a10628d8c12508e1444606c9110a34b127c3eac7d50f31466637683a0a1eb43d4354480990121e7c1df51978232119a8c7c2fd068940de1de9036a3070a3c1a6517385c2083a8b8c599082145ae349818306d145861be837713fd001e2998827105a41043cf8007078943de373867f21ed20fe297883ea19b3db42b450a9838a43323e4c6f72151116639987c90256126c22c51478aa2324a894c27b2051348e69182cb059a3482691cd2305c234c27ebc08f0b163f5a398c54f07c51c8639887208eeb1f243ba51238dea4436336910b8db2183284dc65909393f7e16f818d1fbd416e287822a9fcf166420a4cbf8b4a105a65cd10b041932c604780ae821b0edc086808b0dfd32b62fe85b09957023c2c583fe9953150402783cc992b15048d24c9385fa08aa63dc655228d31de1ef83e700b60fd2630c0390066346a624c25d02fe0d8a3b9c77309f6082c3a88fc7208231223b9c29b192a1dcc3ab820898930a6c14c84ff001a0952623c073057a3184623918905860b246244c478a6e01046238ca505b6460a639c53700820842630c073057a30d46538001189a31841778cb3072e0e4c174834498c30414164803d04d2338c13285311976327410883510ea2410414c4c418a6a184c107829d185f41043a84829a1aa1c3c3c4481183c244a215dc10f0c2e116a116c00d053d02663c9883c80e70af46348c2f057601cc8bb8c6280e7319463082b918ee310464385330c2608b462f80730132320c2c288288ee32004408422d990e184c29982b918ca08b4002810f18e61dc484d86348ee31a842348c7a845b0d44309829f0eea1dc482087c90eca209c31a869f0d42320c63d906118de08b425084ad08b631ca63bc12505d1314e20e9170984f1bac332883d0f260e9a60ec6eb074d0aee15d86d78a66321a15dcc610dae310415d8c87183a309c6394c1d8c260004177810f1839309e36881cb08d213d260ec29d2082209c319865d18ed1b5e6308105007e0afc613905b02550af615e8c87057a30bc65482bd229a31cc6298c2f0dae0ae46348c1d236a310464987a918c9307665485150132317c2c6914d18e6184415c8c6510531a7c31a88291fd6203a36bd14d072a0e5c15790fb02061b5a592cc1d102616d236bcc8718e631a46208c650dae2c94654c26919051b5e36b86d104d21ac2592c03f072a0e4c16f869f0f522c94599882d06de465a649cc1d1059314e15e8c530a6631a2629c2bd190d309e0b08c76857b0af429b853519cd30763cf8fe09827143c283857e981b005401180cc907f0f147f685b0857b0af48a68470903f013465047a98c223f9a15ec001072a0e5c8da90fb0c1e0ae417182bd186a32cc117820b0eae200465d8ce704d2214467146b5852615f215ec397072a43ec15c804122e60e5c1ca90fb05c60ae415e86b50f5232c432e8cbe8f53010489188248d6b010400086b5197102661ca839901310af61cb8041072a43ec15c8001057a1ad611791b0857b0e5c1ca90fb05c60ae48da860f0c6632e2116c41f192501f602180fb00f901ce1ca83990b360262000c001195620fc60686b5047e45ac8d78c128003303441f852b19520004019820d0ea21d643a987010e221c0c0394001903e303441f852b23321ad460e803d045a00043d4875b057a082a116ccab0d6a0e5c1cc8cad184e314c02c91b50a1e08b260ec83f181a14ac35a820d0eb21e7c1e28c1c995332ac35a918f195101ce2a0804f0ad201cc22283cc903f16a436e86d12332183440f86b522d6458488651a98416401e80385b0a34b013c8e0516187320e4c61150678bfa15a2666c39907260a5238ac0730e2a15a2655ccab0d6a419c60e883f0d6a463c6668541181a14ac11f804f2349) (ReplayFast.packedGroup 6 0xcec504531f9fda0efa8ead1d507894c7619a8a22a637005400e8080a633091498bc75f0f192ade55b8a38a62b2e745bf836f150d2ade55b836f157d4a0e9418fdaa627005c00f80808beb158c980454b8a9617d2988c6cf216105a60b4930f8e760e7a97ac05925e94c360e684bca61737ac0c68e02a36714dc8d953099d9639ec1198f609c5f3e641198edc9c0737dc70182331c5d37ae6e08db3046637aa983c1f120794c162aa8226a6034c0496953039d7635941188e66a5bf2af456b833913a9393e96f8ac6955f275c55f831f155d353e6a78e771c9e34fa6a7d3031c9e08bc6a753039ade08c47634e4f847608d47274ee19b2e352c1198d3a93e33ff44f892029b3b4c0c7708ea504623672981d3031a7e08cc6a75303847e4bc2980c8232599037e06f8100a32b02448ca4dc39b7608c46e14ec9847608c47644d1f846a394268acd150466347a6d6cdbb047236b297fc221069535366a6834aa5fb14cc75352fb93ae2b8c19c8abea5e3393c11c8ea4a42300d49084e4d85d6353617e82e89a5b39346a68d3d1a5a08dc6994d4da5e208f41178d4ca5e34bc46b64e4da5f6090411a823b1c994bee97d8e45047239d297dc23f04623b1297cc52f0a523a9297bc52b0a6214dc7cb52f58aaa40a2979c555050240a2978c2331a894bbe01a9010a5db184c31a52eb861e2112974c7970f4610026acce8f1c9208e469b4d439ab208cc6a152e78c2218d2972d2e51afa34d41198d46a5cb4b9474382391c8d4b96118823f1da14b8e3d583fe841f08c410752e18a7215f296fcab906de28fa760cd691ce208c476052d986de4b6280ecb8b066a284a758c5eb203a4a52720ceb1047208fc7204eb19cb208c4758420f809a083a804c6cf0db219c2107c531006640241074fbf811a3efa96ec03d1a51348e29b8d22a3bf14bc81c50ef9afe3df47448f63006a481487791dea5b717f45df52d982de2042341c68309514b5e0f2833925a524562168914a5ab14ac69152d38dda0e9a968c53722c54b3e09c82eaa59b1bb430052cb82be385a964c6cf0db219ba963c6ed0c02208c85952c5838e074c08044858c7e1212961c3b907d94b060628424a53f048c2384b8984ae44fa54bc67f02e213142534a6b952e0dc41be8a6a952f2a5c1b78b88a487154c921526b824226b28edc6dd0b3e098c94f809d03b106be09c81aea2cf04e4935499b8936476a090c12112e20ddc4cd4a79899644721b9c37306ea29e24b7c04301991d0e1bf874282430dc41be896e813318b437181e7065a459c04c8120a57f1b5436792bd89b21aca95dc1e503ba25c295cc5c90a4148be2e2922e8d331a6495c89ab0666256a95cc32b065a259a34cc84b13160ce44ab46618fee1a64330528785424a1c1b35237a46e13da95bc4d708414ad60e284f4a3c713448f152b3823211aa958c017004a0332033c3d500cd31760088c5ca55f16347d752ad838e0c3a955c12f0355497e01c925ea5530dcc5b852a785423122952c25d01494a8e37683a2a5433f44238529f813e4a3a94ec6eb07454a6e1b88a64970b0dbc5c2529986e2298a94bc55307cd4a56070843ca52703740335291809e402e019900aa4471bac911528f8b3e098a5bacbb514ea0ddc5ba4efd9e5e385c1668efca4b7498c92d4a6d86da0de41bd8a6ca3b705148ed528d96b20df452a4b038a5e3282522ca4506fa2c0a945c59d082923d647a889506f2234a944c097012a0762076c011002603b2943c1cd06194a161de846aa50705549308310a50349841744fa38cb63e8a3a1c67f098a05c43a147d18fa21e4263bcc7707d549fe36786d9231549f61f383ec8e8706543a19068a4f70cac4255279838e125293bc30d0616054481452738daa1b641569273062149d622f8494a4e707341b55271889e121a937c047027949b61508366a4d713940d7526983fe080c18552678a9615ea932c0332012400a8f8c5ef23e10aa61548366810b02140b351db83ca476a429c06910a5476e094837923b5498e1de83b90921498610183bd0c46148205ac321016905ce3418173094d485690a8796a4bf14c4106525d8c4611c292dcfbb092d496622f8490a4af117c7ed525581da0762354c67f02e21aa43a18194a1d70514875525389ca10a2928c1550621493e36786d90cd949362618198a4970a841745249838a12f217cc14305f1122631f8488a48f044c0ab52458dba1b64188835b03b1490e1e885f4a483047c0ec523f8d461a7c7a7523d8066400c0279008a477010401c8deca47305541874fd99fb21d5291bc1c7092d48d60e384f6a4670784420c37d108148c63ef878a9a4700e48d5871f041906ce09481648337348c69582c91ac506660cc81b3033548be36a86cf0d6148b61709188a457284c5c58339178148a619d8a0ca44f018411550eb83ca43aa912c06520511dde37581e50eed488e0f283a30132199a910c0130036020290fc6410286408290ec05900ae0c4290dc49b21ad1dde8a48777074548660188d36a42f045c15952159f8e20c205ac6410ccd02c605a800301611cc61f4805b0e61409e20e9026a42707a40d552118c264042866d0cd0789483e283850305fa324c00e82b68d7307fc35c51a98a6246a27d7c52f1f5d47e60f391f8a41b14a48d950678a4a419a3d4c2df0f5131061658c40995b)) (q (ReplayFast.packedGroup 6 0x131c66d445588aa335a263c4eb21350f2e0078ce50382040c29d80f3183203bc0418c6b00720f2c24ecff519790f2e63580f318320fa4667803901de141429184ed09d61d447eb87010f8a334c1e584550096335c8ff83c9802601ea0e0c00f0206337424e8ce10a7233942a48c37098e14e4672869d0a4613b42da84fd0792070422443c989da13ac07780f31832020c1f48ccf079220e43f487a48a93003c0818cdd093a338429c8ce50d3a148c1328c9f0b1a16d4263c8130fda20e224ec00f0206337427484eb19b6196424e87d70fd2131c3508cbc88af09a461b41c18f821fac41c400f8206148c00781c10127044404943fd989e13b42fe84468383148c08881c104d230e20e0c523022200ec1e287a10eb606f663c8ffb198104462758659077e1f5424e409389da0efc3cc87bd088e17f4682400f8206310c3b08539184a1e84610875b001e30a460780410f2a307c234882b1815003e26187990f7a1e5c3d185050a4613b401a8cf507fa0fec224844701e6003c6188c7518a631c2007c523001e01ac8b1400f8f421d6c41587970a4600d43ce87d910021e8438b854918761c4c03a82310eb6003c1658c72801f1dac0e086c704f21dfc275870109da0f2c3ad8ff503ee1e8c1fd852319ea3f1c1d886c1037606f41aa84570222003c049858d04a1115e36386c510761fd422b45498a46152461dc06f22c5152641a84eb0e0213b41e580350eb61c5c36386c50e2601d4118854908af07dc29183b118e6115c3a685ab0d8a1aec2758fbc88af13fc3148fae87fb141427684e91902115c0798c3d19d20ff404882651945309629188371852303c020905098431e743f58c25185220e46104c25806a1e743f587a10eb6309441c8c7d1fea330a612c4e91a16131c3508cc68ec3148c61287611a1220dc665879d01e61fac61d883904d234323b0c523006a33d467e84eb08d231441e2879d0fb21d846814c439886040a625c05b07d5310e62a852309da13ac625804b00b60efc3cb879d0e021f143f583cb08aa20e46758ced08d2310a625c52323ba1f1422a8cf9210a310e62a87a307f614146258c7118ea310c7f0803f0f421e7439a87250fd620e463e8c531862319c0c682df2069312e62a804119161e843ad8ff519161e843ad882b1895315667c8c8119161e5c3d0875b0e02321429c8cf1210a20ac62a4cf189da13ac025805b079633ca642cc8119161e5c38087a10eb613b4275882b18a24214025805b079633c2640cc85190133e60778523199533d61e2904b08a933a66858c3d19f2314c67f4c858a723212665c4ed0892313e3df83be8f5306a462787a9197932260168047189e0b8481944558c2213a42758454987f0164894483989d220e2616c04501011e5627484eb0c221e5482848398d3a131a3cad04b08a9025604a809b087d0fee27684e90b160fea3b0c15f093d040e674810318b613b42758cfb1a02341c3ca87970f421e743cc87010eb61f643de849f093a111c224815f0ec2343c2b18c89241a0b6c6654761985a4dac07786c70d8a1aec275855d07d2198c03d8cf5107a20e4021900f0ec2207461f8c890c02091492f4d018206316c68384eb0f2a05848d24cfb9a0e040c62d84ed09d61e543ce87990fb21ef424f844902be03bc0418c2c8207040c6744c998df63fda081c4ed09d6322429b936d185a040c67a804f234e0f2a22bc4ed26d1040e644936d185a4d9464c8065077207fc27684e919161e5c3cc87a30f8a1ef422480f3187e011c081802b010e026c1fe8cfa820713a427581030232115c680536d808a32242768c8b0f2e1e6438087bd089203bc03d936b89da13ac025805b079633d29b4cc8b0f7e11229b3c2b923114d9611892d0903f08c440f51cd846200cc10687590e22013403a429d8c2e0a722d7c69f0a5a16ba3b9c22f05de08243b9875109fe47329b1c3970c961b7a871c5bb21c546ee0f1806f237532fe0518cbea6bf01949af53618ae615b4290535b8d9e1102706d35b05c20b2c706535f8ab60f8a9aec651092d4d6e6fb82cd1cbd4d6628685050afd45ee29a917a938b28dc03789c48f0305bc3c090fc8c37187c30d86de8933193436f861f09314d5e2a8822aa6ab07740ef895ca6a7284c4d7806f15994d4622687bf8f7e1e6a9a7c5790c194d36097813501c5417e06c905ea697178410a8544a693191c3228520a57316f495c5347878e44f29a2c63f0936199a9a1c4d909dd4d06324866ca67f0f447f781d3088112260a2849b09111cee39d92d2a67b15c42bb8686804b009420b533b8c92125a99cc6f709dd4cde2ab86dea6634594998533583fe0a1a880d10106214cce0f383a4a6632e541b68b7c80ff016c03f52ab8392073c0609213255604d48aa532f8d961b4c338532d8ade15d4343532b8ae615b434353298a9e0fa42be53278a7214342cb90450af54c960878617076e07dc38d872320821bfc3ac829d04360822519c3711465452e051919f229600aa991ca3515960ddc5594a9586e22a5297cc52924111ea629687a8a57714dc97c51df8b52477a93ac1e325750c9e326927485f30c9c17c52598c9a4962990c035240148e637b90b0a44b195491c511b8ab64892229c3b708a511f6274847c88b3041c22c44e789ce446a98eced7045e3a3297dd2fb26424c745cf5321866e) (ReplayFast.packedGroup 6 0x173a3e1c611020e324213fc27f20511a9698890568c5718ac2d686a48f8307341b347ad8dce05c426288108ee7193c1878311054a0d321abc36f216a05bc1ab42a98d1a0aa2391c04d0a52328238fc64b0ce90bc629882f08e2f0b8c1a6469b910621fc015468f8ac6091214ec10f0539164636c92f5061d163e2cc841682db491c0ec40ad82da02b224ec20104d50e767068f0f059238ca1c4c5370a563cda1c2c52925f902ae01c82110e3e02aa18dc53905de173a17ac33724510bce516833517650bc601c868e85df1434282857a853f3d9c2168f6a8537144c285857a8533146428585ce849f080499a421d9fb63eda104d0f3223648920c5c3990df617a436f4147872e0534920810b8c960c32042c6eb028a02149a2400599760c6c15c8c69072a0e640028c9d233e099c1328cd119c630d42c58531217e1a7c673400599ce00141a88ca7057a31a401c8397072a425c66a831b057220943ac87331fbe31341718cb3093a3362002c31b18d20e541cb8005194e425c15e8cd50072042c1718147189a339c3ac87331fbd042e1cb8395000a329c84b8cd518d20af401c8cc506360ae400081f918120e24659822f04121d443ac87571f8e1c8c3c1824f04aa09c413785910216087417982f1021a339c14c818b03861fec1ce869b07050a661c280ab07021a6c0f39020821731a40008cb3045e0e541cb8aa8800b042c6348399072600144058147007200cc61a8c1704d203ec671829519ce16342fb85ae828f31a44128ce6800b0c6c15c8c692082051c27c84ff0422001414f410b86360ae463480010ea23f1c82082991966051c08584ff053e0a6c0068215049d0a661778773000a0a62085c751028e13e40854147a0823f1c18d82b904aa003438b829e82170c4c3a890411f8e0c6c15c8c0900020e541c4839309fe163c2c8858d053e0a6c0068147020a042c17a824f04de2acc3d689d103ca44b23d6c393072a2acc6718269186a31a4604800107121eb455c829301e625e23d6c6ed0ff6070c0f291cc86370c6c6349181063631a4000839722ee32cc11782ef15350c6e6348395072e0e4c6538ce7057a43ec1588039189a183c170831b22f51ea601b818d01651e56298900724bd1dfe3928815101d1d861bb8b728e5f150c2b4449da36a339c307849c8e430e541cb82e3055d1c5e3098ce68b6b16342da471382be01c20fdc1fb011a1bfa363c72102550f2600d83c88d7700e429b84eb906e1e843928ffe897f4b8c6454463a4124264973440d9f8e094a1f2c1c71b510f6e3248490830307a406081ac82fb06040be43d3867a0eb20ddc1830d260d9a0dac54f07c9003e1ed86c5001e0f6c36684cb2266071c27840938d9e1b3499f400f87b613b4275800f01261bdc5fb840317c9040e0f884cb09e1024e36283da801f411c1ed809302061b1c27681bb036a1aec275800f1746132c36084ef219e2fe451386fb151a0ce45fa837d07461e4496387410d3a47a40ca400f8e260f6c00784eb0806132c94284ef09e212fc0e281c9081a118c220892b0a420f4c5dd471387b61b3c362c4cb09dd05f60be802a88bf07a481e43db88be0f6c36284d708d51b1627584e917c117be321864924f1117e27684e90bde1b145ee85ef0d8a0f6c24884e908bd1b161ed8495038e481a2f7c3db0d9a13dc0e3849309de13a426b871308bf0f445de4405a24e0e8a012c0250a410f6e27484eb08be0f6c3608c0487b7411c27584e908be2eac04981030d8e06d42f786fb18064304549837d07b61a7496343db88be0f6c2f786f70df6003c20280930d8a15ec68446c589d613a426b8be08bdf13a427590b917c1117e1ed800f080a117c1e884ed09d217bc5ff86c18de64d0a2f7c4ed07b6040c0078093080a117c1e884e9145243045479047174a1b1c0dd81b506fa2f7426b90b90dee1bec23a8bfd17f6049419c929d258e1e4434e90de88bf117c6d486430af60faa22fc4ed09d2071c0e484970d9a1b6485c8716880b117c27b86cf09da13a420285ef20fe0f5c0e987168bdf143c28684ed09d213ac5f9846707a6008c20b843a88bf13b427484eb038e072483f8bf307a617bc22044058a1e135c90381c708ea41fc8cb43db801e1b1436084d709de13c436686cf038e0ef427684e909d62f2c5e2891908be125c21f83db08091c5e2208bdc8e2713b42748bdc8d8b072427884d70d8313a45de4405880a1482347cfd7214d1a2e0c190e48a931a2c347852088ab179c21f43fd81c211021e5c54d0c9a14820dec27b22350446145911a8127040c04985fd09da0f2c081809319b6149c1fe409388aa04440818527012504460888041007609a461841118206149c08883c50f421d6c13481bd1871131e16e918888ab115467244578072209222ac269186e040c66d8c6b197a3fec3ac87db098d0fee3de87ac8797111c3e087d9098d070637a9340801f003c08181c108ae32f4635853919c23fec3ac87db0a9107060e0800f020613b467283cb07f61eec405844918d6115420e86c088ab0fec413880b0ea21cbc22a86c199a6162c4078cbc88ab03bc28285230136314c66b87a9019a00b40218c89041a01bc60c43fb8a0a1e8c3e283fb19a6314c22a43cb801e070461b84d70795127632e917a8797003c672810309da0f2c22487c30eb631ac01c849c8a93)))) (q (q (ReplayFast.packedGroup 6 0x126c0148021004e006434dc4d70d351ad643d86b4880321ec35a8401030e21ec26b84d911a623e41d687b106fe24d40c3851b005200641a18341027a0acc3d5818d11491ec628d80290032253c1a183411116235c09e82b30f61234e1be89388803135c49a84cb09b2135c0c3802900320ef4238840111f20eb41a1813c8803061c20048a5877a229423c8db72312379a452c3b91bc646246da447d871611f445248ad877241dc1f648a58f22435244ec4d709b6227243dd2630d9a0ee41de9235092521ae1dc83bd18f6135c46d48698c9619c2345c3bb077a424c42788eb0d1624fa427c1e102e206523d8c8a5128a04a43d5c3b9077a384423c8e0e8f53227c3bec4e512591dbe7328767a3123c3a35ac4d71259147e325915689f31df48a8440189860ef444e892f127211c40f0817121aa04948c343ff8a66184c3b7829c87f3192c18543af885a48243d58caa830305dc1b14179979629b2059c0b3075e05e47ae8c8b0f421d6c1de818109b611aa0c0cf7700520064415813d1c4d05e61d781790052006409e908282f302cc1dd818102f23e1c64587a10eb631cc16e8f9c83030ef47c58c8b0f421d6c63982dd1f3d05e605983af09b60eec0bc81810946246c497418187f2008400c8f8f19161e843ad8c7305860b6c78b8e39109e060483b40b3875e0ffc72b84011d060ee474a83bb1d2e3a3401480190a3e36e404780b30e361c943d187a1078a13e48df40b38f5202cc8028df88a3f0ffc1328e5688033a3401d82651b710ffe1dd8e97075e146c01483ff0ece41841a782b51cc20d4474143ff87763a5c2c9809107723a543d88cde875f0ebc15c918907723a541dd8e97085a0ebc20080ef17ee24a40628db90076023c057871b0e4a1e8c3d089d107fd100683b83f8875f3a3415c83f9075e1d442008211007237a407d907688031ad474643af9d1a1ad41dd8f870a3e3a340fb83bd1f160ee47c283af080241bc76b85470e9a18447ca44018f463f1c28f81f704da20c477b827b04ca3b5c6f480530a8e00e4047845308011ad629a8f948a3f162c2c9851f1f2515fe0198531200e083228fc2671ded10ee150830b06121b4c3e043f9a5860fe428f843b0afe1424961851108761ad4456457f8afe22b437fcedf04623a722bfc8ad097708fc11c8e4a88774b0c456843b1dc10fe696188ad09760fe421d8d97047a34ea240c03b1836480a21dc3bb1b260ee46c892c30a12144421d43f98772364496183bd18f6245c6ca848107f235a419e833f11f221ec49081e50dd62d5225dd2c307720ef463d891707f215fc25d833d067e23e443d892103ca051437583a70f1a1ce48d8816689774b0c2bf88ad07720eec79f8f3d1d8241bc25d89148aff22b4284851107720eec11d82411d2e3a5474e843b8afa10ec48a43f9a5860fe46c38e8d115a08fc4358f9087f34b0c469851b00521bfc1fc82b31d0639841638ea087f34b0c37f83f911a615fc961887b065e22b22bfce711d0622b447285090a2221a447c906f0682392c2bf82391d392396469839b06f623d427089248dff4b0c1fc88d30dfe239416188ad047e21ac7b946ffa5860fe437f92d1047e08ec118886b1e8a0bf476f486b8a12144435ac6b510d601bc43d48e58a121444968823f04623c6475b857d051a41ba37fc51b00520acc37f88ad0462147c75b485b89ae244a37fc8d305860b2c7bb43f9a586234c28d80291a760fe41598d6087f334ec6048d690a6e301496188d323e64b0c1dc83bd18f6245c1dd8d931b2a364442d851b00520ebc17e82b51a960d3c02988e508a20f143cb87010dfe0fe41e64c09a586234c16b8d98980b00d40208d3a980714dc10648c38bb2175c46184bb12512ffe29785b11fda20da5fec0910b264ba25fdc6d30d612fde1dc83bb2529108e27284229237032c21148f991f2135c942443b87720eec21d4869851621a241cc839031123961dd83bd11ca1a2c48d4bf59b5a08fc6e14bf3838a408a434c28910d12f963748563237521a6146886892130a8417249018c92498a434c4bb120224242228868897717cc1dc83bb01d6110a21dc5e7087505e60bc84ba97c303ac7d34bdd8542042a231c53308c507062bc81c097970df43f64a6d8fda29b46474bc5a096116a162c2c505ba0622162c2c51bfa0b1c6f842c5858a0b7c73246ad8d5e1ab436f47bf8f7e112a355c2a1069905fe0bf92a4896f0dc43554473896e11ca555c32b06322aaa5d5c5950b2e1b7a5c3d28924a92de61998a9e96eb0f5c5b9c65525052ae616b82cf1eed2ace2e585bf0a4119d63778674952b106c2354a6996ea2a54534837d170d2a561b78a94955306a48674a93829e047454984f695374bdc95d8e910a4a3a3a549c6cd09292a3e1bf8b78951b053c24a4a619bf60b147314a4b87720f5c92b8520945b00ec2948543219928a673a86591cf108b61a8822d04a9289e20d906493a313e41e249798c921252495c257050d206e40d860092331954928488384be1a441b5434982c60d2210ec21d16c520ee2d084b3082d20e616582dd05c2382a0c4c189104b0b2416d8f08831338b41618e1482cb0354276878d0f221ce439581c302ca062407a481582de0ddc0cb4813863e447a3fac23f24791fb65258a6d06e629823f4c2c323111f6e16591888faf444c15b47d58a0e) (q (ReplayFast.packedGroup 6 0x11142b188650f92242a126c4ed0f6a0e3438784830865087e262816f0d0216a40ac86e703c243543c887890f161e3c3bd8817103a454487e86a706ae0854138826f049a087c201894686af07fc72382cb23123b2a126c7b90dce056410181ff042a09c4137821f11ba24ec48c84ed232210cc4a084830719087e0ac86e7072209b410181ff0c02003c2b1838d0e1e0a5431c813f0f920c4446f405182b2216445588a9116a1b9c0f090d50d0205bc2ec835706a61e443c4878b049a13143dc87690ef6205c45788b322a2100c42f88b10b5213b406c91910866417c96386a7071a0144293821e8beb17bc43581871122130c2fa868110de0d4c455486f8986061c43581590a1607fc1008811099a217c2d48a2710ee3b3473f8ef3120e2414138823310371b9440d485f82b209b41008c2304d5204628581ff0a26080442f829904d603ec97292390af517d6261886b030e224447188ef216a1e443c38fe911da133447345ef90d6061c44885ef0be91a0e0ff8201002e4ac4972860704d517d637d90b911cd17be37d886b096e42e447b44b78df642ac1a9449d83fe080413586070b8e4b944574353a1aa1e2c40b86e702de080425b886f1021052e435887b030e2244479816f02960d4c0c3849d052605bc435890d0a161464100894b0dda42d44088791014e1e1c13585cf08061a0c4a4449d82b221ac136829510e222dc0ff801725ca1274255c06f111112761008d771af6181c135841d25610e7e24e841486a722dc49e835310e211144a590d1126d0d4e0ac886b121a24f42f081e104020a4c4a586ed1022029c91c826b129a16a419b85f48297130c0a588e1040607fc27881c706221b34277414b82de21ac48681e1116e056410181ff04020bb410a831d1d5a3acc75d839f06a61e343c887790f0e052c4a190c3110a2524255844f0bde0d2a442c1c708ba25e41a5487b840608041b181c506ca1b2c27b487783c243e2435c28f10d521d60e390229037206c881486f8b52474a436c1ff04023ab41188e54802f007c00b807a90d71bf414890952172217e28585190402173c958826a9083236448c890290531bd49a748239d8e3d442f4c2331ced139e9668823233106460f392d282b3139c10081ff02b21b3c14381c9240e0642273d0b903211276266841886d72fd468a8d12849f36f46d782311a2d06460ac828b10da05640ff8201032224c42f48287039236a20c8c15903221114493419181d617cc12741898466377a0acc4e7111e411c45f8829119a0df40c4801f03fe005c14988a702b21274303888482b320a44669047117e139c44790d50f221cac3a081890526217c1be81e10716029c95887ad118e0dac20188bd118a05bc27680d50322070c07a815910ed20a60c484e7040217141358293224a4ac23e5c0cb0b8e1272273c4e70986062446080cb0b8e10a2273c89d117a062482388bf0526217c0f3886f0312411c45f849d0b52171446683710d0243e20c4c1890f96223c27388c08f97062441488bd208e22fc46486ed04060784420836f05d20b9409283130f95210645c8841025221da420c189105222f482388bf11720de40f088c90dda21ec3e5c3a30f221d0484984c30312222c35b41899192411c45f88cd10d6223c1be88411172227c3c887890e821dec43a88c706d622f48a887cb024a0b340c44875a08e22fc0b884c510ea21da420c8cd208e22fc435888f06fa07844648203112a21043c8874105d204943e588bd06d6231c262884e8f97411c45f9093098a23044638403118a11143e5885e912b411c45f820303fe0c4c43b8339063e2284465486b840621ac189887b05ca22e243dd047112a22fa435c8cd119221ac45c9047117e227445e8371233221ec44e88bd0d02411c45f83710dda1e2c40b86a70c5a454c465486b840621aa450c3f91175227e82388bf228621da44ec2030402060244ac329114d222e2e688c0910b01ec972487b840216a4135886f81962302435c13905d1062610181891d15216e7698e8b04623602237c4d708dd0dae0c1836a9053080c100908e8f9707c486145ed8bda0a1a3d8c5090ce6192c1a247ab8da61b345f983668c6717cc94540078c26001c31947a9a68a1f2c244477d83521d3e04d88488e77150c29582330ad50e8637390f507411ad61bd8a8a8d370064346869126c11a2e1bb8b3286d7080c100869306d519f60f081df10c919968fa839e8a3714e42e7451783ca1cec0b345119c3617f470e45098dea462a221c38b02e220a2200c64b061d0ef633e867b0e9d0c8632083210cc90eee0f292d2816716a487c402989c611aa013c32f0676212a010c1c506d1006605992850052136c26b8021004e006491c80cc80531ad401443b986fa1eb2010c02110b61eac3d8802989ae24d2010c401113a13640148021004e006434d886b09ae07741dc92630db20eec1de849303a6110c0e686d309820e3c0e386cd120224d44978929127213a40b886e30cfe36a4858893310de230c06a921e88031df444f840109861ea447c850909b22512284c2970a36142428b851106fa21ec46a88850252450c893868a90f70df41de847105ca0494189868b224e48ca43ac37d222a449c8a147a9851e22b448b440190f610043d4840109b621d424d88a1112a1ec691c88ac8803100435ac6b50f57) (ReplayFast.packedGroup 6 0x119c05c817d0816029246cc17b0055235e050841691ab14e451348d38e520402468c0f31b01217e41c885f1be91eae15087aa919f038c14348cd80c201740ec44eb806a13aa465c0451f9d232604f81d8918f078419581b2918b07ac84f440583c20dbc202909291871ed433848c1808647aa45fc19d1f9d017e02f83e2917b17f47f948bb80b24362055c18d015522e68538039192d22de28785070af922d68e7842d23821e92459c7530e064612458c54f07d922be13d826a915b141c2bd48ab8c22466a454d0d9051a4222453c059228d1ece00890e88e6b1cd43d947a78a9e0f9a23cc47911161e9c58c48a58526020a451c6070b012286022813c913f15442be489d89fe3eba44ad1b90831224e303902491230a1c14a488f84664b42446c3c707d9222e23c900e911314d416592ec910b18d427f880e8967221453f40b381661832239c4b308e5144e65b8512910b4a645374875a2c227041b889c28f570cf43d59287061a1b2c43a487b8086265243ccb7310ef446c879422d8c2614b434f858d0c6a209c7e39041045921ce5fe8c8a8c9b45ac15b414f8c9a053c24948718c9219c2437c67f098a0e82436c4d708e921ae24d90ea90b3131442c48658dee457a430c1c909ed017e031805e8d2715dc2b885208307060c349926c8f6315e43d8485f9d160b3472e485d81d200aa42cc171208648c4919464d892243cc32682b290af0a348cf420b859e082a420c4cb09ea071c89948298aa64cda00cc0192295206e00c8ab2902b006495c4549803215221e5c019079505f600c817c90230064955480d80324cf23e5c01926551ed600c93488f5f00649a647ad8032439a3bbc01926591cfe00c90e28e5700648f84729803245522f8c0190be11c9e00c8a568e43006487046b980324232354c0190d711a9e00c90488d0f0064343468380323ee2340c0191f7500ae00c802a8a43006429044e589ca2d5a30fc61f095e119a0b4c145093605a233ec80d0ac917d636690b08bdf179c41445619c3608cc6f9453f8a5e215a28ece411a8634ba0b4c1e502d1146601d83c08a27000463f823718c5142e6de82331ba113b60e886de875f14bc1d74179873605e2138c6eb04e1133e37b90b8896f0104601449d867e2f721c2c5370709108e08b872081c70064136815901c50dce8f1847486af1314354435380723efa18fceb107f909c619c899a84df0ce49114255847e4992126c36d06e5019e074806683eb0c7c3bb40b58dd602d200bc1f509c2005a10fc291069507d60ac826d049a087c0fa8294843f087c126d09d002d087e00b86f30402171413590d3256107d68828016831315748dd4025859645f200bc01710f621ac0ac81f50312095412688ab116e22a410f86e70526217c34088b50b52176401290d503c209bc3c4878b258e003c3bd838d102e14fc353852706ad09be2628352849b09540c4801710f621ac1268187112209c4149885f0b52108c483849d0942131413785632472242a255c7af2329127648281f1099a13c2211c85f0b5207c421188ef21860d4a211d0d50f16205c3c4877b03c21b9c0ac81f50bb24b1c2b0855f0ac6108c1a984c506ad108e91c88f086af0ed4340915121fa1a9c3098593221245ba138c86b10f609340c3889104aa06240ac890d03c20a4c42f894b0b521764963856324722532126c2550312005c1fb80c5049a108c451424d83120954062887b10d609c4448824d11c60dd48b388d0849b0dec1b8824c84e3009412a426f82b2241c48285d9103509560c4887b10d605641368201052a1f2c2e3889104d6029c13782551126228c42e86e701a6079c1d287910e5609c212ac15904aa21c4069887b10d6243433e826d052a06243e5826f0402171c13580a711220d5c07a87290f1e4284444435790f60954438815904da21ac14a81890f9612ac137425590d621ec0ac826d052a06243e5826f04aa21941ab815910ca034c471867d04da080414a85c704d6029c07a87270e7e20542618b0086af01bc43c425590d619f443d815904da0a540c487cb04de08042e3826b014e224400b90d50f5a1e4439584b710c2034c07a886d0b2602448b78fc104a909be4358891115622dc45484b711190626457887b04de0a4c0c4426f90d60d5c13788f686af0564136829520321a0a0c4c86b02b209b414a82010a1614642e7826b018222444084051831236c200bc87b10d605641368051002e12744494017802e21ac448835702b209b42414017802e21ac0ac826d114612761ab8483a0320a521abc50b0a320804060829306ad005e00b80258a1614641008293004a03041abc26b09be173a012c293111a432c40840178dce21ac0ac826d052a005c012888d10ba034c0f393330f22127439580a704e303d40378872804b006400b851d0a1614640ff85130f96133c0128ecd1cfe35dc11888ae84df24dc1b888e6849b459c467421f916e0dc4454414b82720d32028c14b10d621ec0c3889102b217bc2fa80511022217c2d4824d098a087c47688e311de100c0f085d9258e23a4222856310c21f24478424d82b209b428581ff0a263b3c74282331ef20a543e4857a843f05bc2d48159040607fc262821f120e2414372840311fa036413788190ed2093480f8840849b056406c86e50bb20e4412681db240d09be0ac85d90c02))) (q (q (ReplayFast.packedGroup 6 0x14142be4cc7a4ba0dca662d01d1599330e625807a99833a447cd8f0d2476009265ec039007a369a65dc6d30d9619b2658ccb1233d32de65f81bb233d32ce7f883cc88330bbc20c4cb1837646da435c6e310d5244e2128913085122b628788ac994f30d482244d388e211d41b9846709a6146a5b8c37d16e130de2008aaf986e2aba056c18d0159328e395844099432b345e08563177d327e01d91d4993b0ce457d430d85420c3264bc94b25bd324654385631511323e150836719131b4c3554c858dd621aa640cae313ae126c56e4c7f97e22e7c1be8a888fab14543ea4c7d92ba26e424d89b698f7005483a429f88ea11c4265846682d328cc14f816897032e0498a8563156d31e617482a306e531d663a82db0586384a63acf07059238a2326c47105d2048c32684668e2f0f24022807b0f5a1c5c90e4c71838e06aa34dc6f50d3522f629288bc81570b6c055486b867221aa116c2c70459110e0f08442984b0fa461245b58a6216d2190c6eb0641021619c8084873f16941cf477d883a1df22e0c6210b8106d61f481b48ab3005c29044e9842615620b2c1e302c911f6262847c888713a42214bff8b1a2ffa5bacb7521e518ae374862a810b126c042478186ee1e022cac595264d2c160d381a110f5291e5888a4706ee2c12635c33b135531a616d82dd1c3d319e7f68ff282fb3b9c796858d0b6100662d2817d003131568b59036926b005c49a4c53a12e11c2628d1a91cd10e7e051839e89ab11c423a84d508cd12d625a8424989f109420c84d1085131364eb8abf15c62b7451c82711545311e6238b34986f404c61b4c4797862f0453d8a13177a1d0e0ee8742988748745e5477585761dd414e430d861a07fc1844c3d867228d23d6d2690f5930ee30d84949873236c3534c29866a21d46144c3794120c744fc43a3a26e0e8a394c0170e512aee51b8ad906fa2af2519cabb146530a619a8c2914092aee991837d06de2aea519ca43146628d258fc2a706c52a3e371862d0cc52436623890c8d171a2c58f424d849a2a3a340c681092924e61b78b7c926b1ae449a47cb8f9624e261ac61f08e930c65278b2706fa2cea614c36f1275309645d92250369194632886de984715d42904c219d0646247ae4c1f83c20e9a37fc3c7091112ee77084bb0dfd306669a8bf5a31235ca11acbf5047608d47234bf59a6a08bc6a3424197ea0904743823b1af9090611e82411a692fd67958e67047e359211bcbf51cce391c11b8e8697eb2fd411e822f1da1305e6938e01046237d2208c4cb0821303e0008c15046231920abc1cd02ae05b417445e98bd23b1a2d8c52f263e16c2605cf39231239da604d03b1acd301673891891e69300e10982270ab300042ac49458dea1814334869a88e71b7c30d8473128921de43b891897fb1b2c36a860c9297252c5038337142d1c56293871497ef1aac1a5410183e204025facebb04663caa5f9c9070d5514660e680a50d0502b601d80ad0a3117061af811f056d16e62e085b90c12181c3374bdd86d205ec46e83649013150c4044bcb872e1a0c01581d9023e0c4246bd16b22e105f60be88d68acb14a47b68564971b40c489d4b738dd64b624a3cacd128e2c2a24cc49926ba1482404c52910112cce0138b3306520cc45074b339666212a5abcebd1cd208cc79b4b55846e08f47244b3386760cdc4f3450b8a1636ba0b4c9d915822bac0b48ae696332b9455f8ae313ae2b74371886a95670e540ec4a6d937a27844e983b913b5295e366910a944f00ac4e8c113023a11c2355c30f0d560c424e5d351241127060208543046623b24cdc68306951c5611c871480a301446df48099012159225ac419096a10a23dfc7bf20a1207e29b881e92f30cec19a8a76929f41e414e494d87b200aa4a5c33b066a2e4a4a4c04d04622c0a4a3c21516cd25162d0869490f3005c015444b872e195443c85a30dbd0fee2168cab07f6112a4a1c09f005525069af83df07c2453a49fc91926be43ca49ec9cd13a60cb44ef461f8c3e11c249dc875139524e637886b0921b444c174430d920e0c320b0c161121924de21484cd236d24d62d385208d1b1a4434686928ccf1ba433349338a6614dc8ef8ea89263186c238492f8a9e4d7248ad01b122924b6099802a924f1b4c49349298f6a19b2493c5a7120d1d0e0948742880f101c21f4925919a0892490c9070dbd246e2ac822a922f39ac2168e6c829f06c40a745978b2e245634685208ca3445c328852082c3368c68881611a39244e25691b6921b368c68b490b9b9e19646e849078ca6193c29049058b421b7a480d1131f69058e310869482bb24040b1815c8cb7241432d8f7f0cba3dca32dc65b0cbe3dda337c7b50cdd24167978f2b0cb23c9a481c8f90da619d23bbc6f10eee1ac2480cd2702c235e20aec15d1c4d23f66b292cb1e4d23e637786b091ef069c0d081d891eb35341a648f39e5e0b8470b48f1822e2372477c54111d91a9e3da86a691db14a48664715809a150c38a48eb9bb610b46ec48e985b23a2a473c1170055239607e80f703b1238e12f85a682af046c0ab48e18a6a00f48b948df8a6214d471f445b89fe161422d84a108311c6e5c68445172107ee8d581fb0e35237688982b291b71b4436d86708d8f4c641d3436186c2098a34dc3950d361b7a205c0370d8e32c205cc7290056) (ReplayFast.packedGroup 6 0x494424846904d6092413e90450cf21e04475881925a61fbc3c6878923121d7c3bd8247156e43fa3f7c7ef19811e065f78b7f0f022a1a3f7c38b001e1bb496987ef0bf21e243fb847b08fe3e0a475c8eb23123a5c74f8e95075e36e2475ce8d1f0e37a41788f92903326842228b968fdf26dc2228bda8ed71714917860c8d5b15e4336c6f5002e49fc3f7860d0a12191439f464d9756146a30fc2e3067e49741f58cf70c99186e67b827d222510f602281a5033e26520b4cb991412126c5cf4157828a110a05cc0b924720d3205cc929002e01e403b80ff01f203ec356802b013e451405c41558cda186c34940b981fe03e4494807900ee005c356802b013e076400c82b901720c4c0ab834b05da187c0aa82e9051603ec07c80a302fe021c07f84f3052603ec21280f9087a092407f80ef00d20fac2ae84f721921b842348819184205a4534876b15020f5c5cb481980d2338c640848d0ed60ffc475918911723d8a3b5c5d7148e44443b587690ebe20641238601231222e46f2842d1bc5055e00b86ad0056027c0ec833f02ae005c015826124b21a4c1f549298172217e07d826a8173099c00c9239069643cc03c8077002e03e407f9239069a1ab41a580fb0526189444982ef115a15342a884d305c60c4428c80b90d82146a05cc0b91529189600c83ea891b2f7c5ed849b14350f5e1be8b8486a70d4c5948a5106fa2d1a0c5c2331db500660c583e919ae00620c5c0190316016c19f83d7210a0fa4891805b00f6010c14a8c7b04d60ba412b925d056d0f5e00c80ff01f203ec0c583e9197601e419f853b00b6005c13586ad0056098404f87b5171a07641eb848d0a42189435ac2e324b91ab60898ceb05d1118e23182dd05863c3a231ce93058e397a0c5c18b247200620c5c3e90032062c66b4385858a217a1a9c35317420dfc538435386f21ad20c5c26700b6421400c83e9067e3edc0878295249e0ba465d8471050e425c0e78368821f005c37a85bb0b8624a2055cc751d0d00661a990cb06a642c437986cf0d961b34145911b2192430403c80ff01f203ec1f480ab1536062c1a682b906960bb402d8069002e09ac5e5861f0032008c953887720ae31dc28784cb08ce043c1c283ff1d1e3a946dd8e9b1d4e1a7c23143538156062c02d829500f6010c135825b06a50ffe7448e5d1b623a0473d894f07850d4e1f4834b069a0a5413d8cfd00b6421463d8352853b3c1414e8f5a870b2e0474485fd17c50d4e17482a5053d02b626b84288157062c1a6834b07d2016c1348267002e0e1407c80ff00f20a2c86090b12192446c37086cd0de62f2c95390cb01f2005c07f834b1796021c07785a9069a0bb418980ab05c611a443b80ac821f46240878a69146637ac01c82110ea21d5c820880106a63c2c14e8f8c86a708cc2b18eb522fe3b72087cf5b1e0a3d949848dd7021e00e462040ad857201a4056835314d2291c5198b810bb2414a1a9c2b917c62c6472e8e811d0e39ec745856307fd02b68c4835314662e046f58f0b1f1a3b6401c9325015d02ae00b8bcb010e03bc15c80ab0d5a2e047478dfb015a36ea356cdb11d0e39ec01d8cde815746241a98a331702380c6f58f990a6a02aa1a9d3091de20d4c6eb4385802e099c134818b069a0d2c1f4805b052a0f2484283850b7a1bcc2e48cff120e13bc2f886ac870b0d2c1c285cb0b7e23d45ba8943050e07249034a7794d629da1c2c26d069a0ae41a58e4d1a02340c14386cf0c66250c27b8155070a07146474d0384da0d3415c834b039e074c0758c8f1fce0e166818d0517023a3c74c8e591b760e1490a92089a0b39546d88e7f1d0e39ec046859304a63f8c97c4d03a312340c5198b811c063e647c491e51df5340e7b28e211de247947ac4d0183da06ac84a81cf0d9e0a1a65eccbd042133fe15282e899fb14ec5ba49438be64a5a3e0ccbf1f91187e17f8ceb12860762114c2a10f821aaa0c5cda9038e1bec02d829300f6010c1e4834b07d2187c52b8bfd0c1a062c11485e30d56446230fc6fb1602016c149908518f6005c1a58603051a16ec2e1911b16ea187c4904cfb8b623a22638c1cd18e117ae21e83fd0bd647ba258c475096211c267cc22f25a133de349825f056d33d616d8c7299e71b644934cf188560f32676c02b19d7046c9204bed891a0faa5f1cbed173a28846428be296df0c8c5b74ce9808606740d189948e3f1bdc38f49d3869a0d1437b864b0cd9273e34491fc862b273c18a89d299cf2a8419989d495570cbc5554b33966627ac19a8b289567047c08d8ab3056133964258aa10ac62ce2258c4b108cd105e482841699c728845f1849b17d927d623a84d90faa0a7a2d0c32f06520c5c4fa459d8b3a168482282ee8f9313343e44cb9847a4b42599c32f06522822482c59d12091fc694587f08e571cac1fe4adb95b62b84222897e8e771cec2958cb8927b2ccc49e8b7996f20ce493d4b7996f22b2248dd363123533862ec930099bf415497c4cdd822e4a7a66dcc7b19b343044504cd7a49e1bdc3398cbb26c60d1266ac3970c962eaa608c5031821126685b8498835f136c0d74cd38b9219ba65ec04119793346282851a999f1bbc3374921872e2482514ca2923123cdc32c8f3a8fe31fc436f4ccba57e1ab264ec35b05eb33dc15b42f385e6277464e8ac685e70bd417945058a1a)) (q (ReplayFast.packedGroup 6 0x1dcc1468a0502a60a442bf86fb212a434414986c10811281637a92c920c64d8c6014929851a446a493cc0d24dd21a615b909715191dce868817d07ea34b45664687818e02ec3d6457f82fa0fd2191c0170d0e42020bec32302fa15e437d829110d10c8e0be828d0646147c30a432382fa1bec27b81c708020a342bc8293099e0c8a245cad713aa126c56843cb925e14841e58c3a83eb14c4803821082fb1bec27b81cb0392071c84a84ef0c0a0a4414685f70d82135c26581f5127a05f43d990d9188e15d42b783ed091631341f389271a9e10fc2c68773148d122e2b78575002e17dc91283270a4228142c289270afd05f636086fb03ea13bc26584d7212a0a3462387ef0df613bc26b829103ea24f430284f7039624c436084cb212a005c2fb8c470aea15bc290858502fa249c626417d988e15bc14883530bee311c2ba83ed091605f20fac6fb09de135c360909505220a3414981f502a6446c1f6840883eb0ae437d84ef09ae13dc0e3829103ea489418482a125f617dc6028c0b1902302449389292312162c42b8e6c95572aac19a8c6a9557256c19b89669537289450e89c708fa287a0fac291108a0ae437d84ef09ae1b0427b81cb212a18141468a9b03ea15d450241f59426251c5b38bc117160ffc0fa4a9ba2260b92204d3530811281600b85f70ade14842c2892714092a5612f852094ef0b948d682ea94d7026c13085a694a301943d64637a1e618da191d353064521a64348b5c8647251c6a2431586460c548bc43a386f20e8a3b9d07b10ae32fc8d09113037516867ec820c8aff16843b985b10afe39a2502cc0b0b62314249dcf2125a2399a43ac875127628441b78a0482fb05f47904a479ca63aac1188d5293ef28844ae8445143527a64be8acf088a2b524f2c5a30d29037e0f880de929f08ac14346d78df6436a1efd35f07bd1ade26c86b68c4b1b5c3124943845e352249bce7523123cda496c44101d24362494cd4f1812249c8c4858d1ca5249e6a785b118110f86483830e87bf48941ef83e10aae0c3a075c5f301d5242e079897c81d703ac14348f392a6261c19c897a91e3441c290448b8c0a182c00b893108e21484245859b8b464172010c59b0df2408c66a80210fad23ae294852f1ea1233692e869290d723e436991589033073c14347f199d60ada3f7d11b07d918de91384968c6308c475d44fb8c6e13ec3184781827624b23bbc90b1ba916867aa8e7705c20b2c70e92171e010c5655583148647168419189e7063a2792191c33506462c523b9cd331ae20b2c1708d5b11e2349236ecec91cf10cbe46690d886333edc913933a862f1b7418c8317065e27da198c773004e285c19889e882a70824112911b044e054c9ae477399ce2b5a18cc9d506322ab238bc11f06d11b7658b89e906462a8236bcab91d060b4c750464991e6399a312ce711e4e0b747a4461f99d60ad20f7c1ef0df2408a284d30b261107065198a690382158c28444ad88e212b423a461b8d1a0d92284ca7716ee0ddc5db44d389a62e541bf8a6e803300641cb834505720d2c36e850901f6186c13591a120ae45d43988005231201cc6368c83075e31ba30dc019072e0d2c284826701de00641cb83450572186a284c6db0732020c28482948c3700148c486d7000a46240398c9f18bd17b665d88f88b073b5c74682331f2110265e18bc114262e2c5dd886b07ff2f0c5c5837d14f506165c9856317210066204834d0696006404180ff01f248849898185008a0b8c8e485f518850616204834d05d20064204834b069a0bfc04180f901fe06140ec41af97062e841b78a8a830b492c04180fb263648840d7818521460ffa269c37b06f229fa258cad906fa28da21ed16526622cea204c0192472020a1ffc2e924ba12c21edc937084907065198a690ac629aa05ccf750bfa3dca00cc1c1069a1ec400c80b9052a0f6c0e0834d068a192c63d83eb0aee15c41ff826b18f6010c46091ed01c648742f6926108d611c458287b287ff19ac325801704ae096c13e88870d2624c490e908487b707041a687b1003207041a6834521e602e463d86250cd6336c85c89f4848f421421e87b28383006412381c121e60d2a1cfc04323da233a0e0c247017231ec1e4801700320cfc32483db0382496c99d8295008a010c5f685770ae219ac1cf826b0c360ba21cfc5952501091e05c8c7b0792005c123834b09a61894303856f0aea18141cf8043118247b4341912b0ee61484132878123da010c63d83c9002e1c5c6748927019a1df4204889508d50e7e26986250c16181c123834b05da0ae405c801700320c4c30f88bb0eee13dc277909503b607140e381c9202a1fbc171846904d6323c85c8249073e23ac24681690b060ffc8c48f57085a3d622c1cc7f148e1bac2c191108fdf0d2c3b98c7b053d1e0661a905d06020ba2326c60d1fee4a2a30fc28d09a7091c1a582b9017231ec1e48019052a189417788ad09a6193402182650c3e31e426a80cc8c9b0a5489e83c90c9a10544758c7d091a1114671464d8792313a269c2470c4a22b417780b9052a0d2c63d826709a6187e63d83c9002e011484382e30d06038c88042478d5a1b0432181c503b64ce48a986f7099e02e463d83c9002e00640348295227a0fac2bb85710cd21fc4326861f0aba0a5489e84c30cae0ae418982e9109a) (ReplayFast.packedGroup 6 0x42541a942bf875a0afc00b83990b7a172437788c287330e6423a82bf002e1f54339869320120e64608829504ce1bdc84584f519aa1ecc0e4894e87f33edc1f643998faa0afc13380170ce64cbc34988d507320fe47e5851f0e2d0fe614a826d0a3e0c5449c90c104990e6633988d5002e1f543498577265e4024608829507320fe42cb83691f961ecc0e687170dee246c20043f9a38a3eac1fc8ac117090fe68048fe502160fe40e98151210e10fc93e4075953a2a9c1b88a9e80171c44005807485570aac64145198a32100245fc2d1238a3eaa357c5bd0d5e334a0e8c1d1117d327689c82d08f5f005c3d74b79813e3272013c02716f103a60749130850b017414248e78406239a330c6e30cc122fe0e288be800f14cc003447d83c211f2458d04719ee0afc62f847504ce172c14a8cc72112499c4678045116133de26b82be880f337c2034ce985a247447d54ce785a2485c7d545978b2e44fa66fc3d501c9336e367915c99af004c8eb4c69826e04c4015471785661c5c15847c18f8203aa474c6f325791f463e884868d53143c32792768c93084c00086a8857f430415f458f9d0a0b5c7bd42d18c92163c16888e91be90b4616982d11bf919263248c691cf20b7c6f946518d9a1942666c03b2385331e1f583f500b64212661c2eb0276330c1fa4cc184ae4712514ce6723123c824facfb11e5126762cb83688b1f0b5416782d71c590afe82382bf198e24f43608cc1096626741e48c7b04ce0a542c78fe513e9163e13687d5056a2d6c2c783531273399c70b8ee71e5e479479242bf998e24f4360831b198212cc1338939070a0afc42585cf14521c32663ccc109660baa15fcfcb049a196c42582bf1df93306360831b002e26741e48c7b008a312c015499d8d820c6c1fa49779e9e3d0c32c8f4a8923490c2484121a4d604844ce836f12ed327e8178b63050d05d60ba80a491a323446f04c89889e2162641cfb3005531fe24884930d9a48d2142c285044931e666e8cc698df212c59f849b13d50396072844098db38841708f6498d70e541574407805603942034c67854232241b249e986ba10ea4dccc07088a30024dbce2102be35ca042c9a1137202144db42ad855a27a2632c68d06cd317e95984748f5f1ebc0d54b8f898a2e3a272c1ed09c9303e0e48642981b00d401f8d20980746246d840bb8176031c0154b71847e4b4208ac04724de474408a836296432c84593836f149d27a662486828357073c0e481aa927306c4238459599ba0c42259cb830d821654259435f85fe0c041af84ed03b121764f48c0e8b2b303445884d70dee16548588ccc896743045c183f510ba1b04823837709a6099c25984d718bd12ce23a82e318050dde259893906ee2dc262fc6c110ba411c5c183f521820ffa1bbc34f06ee12ca621cb9117ae0df453e4c379f6e08742348e4c981f0b74523cd9f04623b8a4f4c2dd13a708fc1198d5090bb1b045c18c0f186e21723f6c7ed1d0d21763608b83002e099c82383f513a60ae43458a472196135c2678c2118320a541a584f110ba27a411181c709160c9c40d4a478b52274c15c868b07ea411c650923926722f0c26184cb148d274e82389d2986f303426b8594981f303c61b485d93661fb432c8c428fdb3a0c32c8e8a8d173a1c8c48f60849b1a2c3f6817904991a2e0bc868b0fd90396072885c96272c4c27d4a639d9608c46b9436d86da298a62acc551fa131465c5837914f5313632884948c5f4804299862e8473398c72182391a6127a607589e8988708fc6c041a5834a067c0ec4c4185b60b747194c3b9abe3ad41188e5e902335241198d8a83af4b140eb90a903d220440ec4c37800a4b446324c318462355a617ce7b1e0a0b2c7b2435f83b20d7c30f46838d060c42606d33911634094458858098070d941b186cb25690a7614e821097db03cc6d8429d985e0a725f1c7d109112f8674292d11ebd27a697289e8927324e45ca4ac195820a522e0d1af0b812f7e7498d8f04623b725edcd871dae08c474645c1844e24942e084e8971b350475382391ca10b1e6a082c71a612e1e1d483ab09ed2e164c68b43088a2cf25c1d04700312e06839801896ff0a3c00c4b75868600622cac5950a352cc623881b10709194636986d90db61942559cab305652c6689e8fb701d52c5e19e8018958303ac7db8be0952b20a429048f1866e2722464c84b13da0ce459541a7834e06845c3476b953a28c41b78a9e85b3435456042c18b1a162c77942bf857e0b641608e0a857f38b415f8f088aff2cc454a857e813b0274464457f966223c221dc117110d054e2bf81530b8616ec2e2876b0df6005c3018291108a24f421d890706160c3c49082a5038e1a5426584f4948f26bc5098b8b177a078c87b476b948e054c3b58b0584d2054a555c1c7186d23ce55588f28d4348fc7aa86a11e992b461ae89e495731bd400b869b110d2ade2c681f489a7134c6184aad92f625ac1be8988951b163441f476b8b8e1daa516c52f18ce4822476ca4707e91dae69682930bee23b44bf46f18de21daa28cc1d30a3123b654688ed01e6359c5168d4491db345c6e6803511da36f2546cd6d01e63742476c5431ba223b46e6443b908a10ec49e4a478c0e054a502c0cb24a51dce01a80411a6515fe0a984098c0e19ca0becf371ace08fc734415382fa))))) (q (q (q (ReplayFast.packedGroup 6 0x32bc1d483ab065e027c8ed8f0f22821ecc0f4c3852311030e30280e480e3029c0ff806905160a3c8c190d91e3601c4047808d1e263b948cf8cb71e1232c406190a918ca0db2038c01d0096004407780a71cca00cc057871d0cee0a6c03881e902be1ecc70a413d814e154403486070a7215f401090a9195e154430385390afa399443a823b1e0600844488f1b0b6e00cc133828b1dca43648d58011009600748fb871d027a19dc3898e14912303bc01048759cca21c69688f0e90c321842978f0e90c3482478741d197022dfc01041a38f66015400881d1034640c242fc85f06fe0df454f485f94620dec51a47078b1a1c1a420d25b101b1a044a6471b84ca224237cc017101917ae62089388b97020c0a945a18a6216820dcc1b901e2065a2a6ced31c8e0b2c7594519a42239721afc35f15651046283850323c11006308800d00062f141e242e7876e22aa049c2e70125069e14981a6875f1c6c4cf4315866a0e9a178c1e5093618fc19c8c2681270f44049886108810b9e1e882cd8d9e1b6491b429b828e234a0dac5cb07e9051e0a383e917020a6c0a383e90e6206d41ee8081008a00b414985810cae4ca429188b701fe03e443886f905d60c5455982e7078a1e7440082f11cf2396c6f982cd22fd0bc6168918885cf39a479d80251dfd0a6e0a3828b1849051e07f8643028d0a661a0801882d346246e68f3905e23cc20a3c293053622b414c81470b1603e407d80ef051e00641738ca302d23d1c6e78f351e7a14bc1d7803b24123cfc3d08fcd0e4a46ac775416981f603e407f858b0526160445682ef053601e403b828f00324274173857b218242c4368854d194613c42088299028e157407789d10056021c0b442e781fe0a4c2c0807700f20a6c07c90b10da2289c2c5829305de0a3c00c81470e1a157407d829901fe17d407c909d09e242c436783fd08221b4486088ad01de021c011816982fe0b9c246829f02d2245c46582b9231222e46e642e7a1e631fc434846905ce17ac1a98a288533162c1498841213a0c6a130c53723a9051e2c580fb05260c4c0a3853904ce253c130829919a2419403c828f051622ec28c4261851e162c4a782610c962aba130c31322b1051e2c5894f0b16051c32588f8828f0a2c45d83130b1619c437c8aaf10ea03fc00b88db01f2051c20081cd00ae0c2c152885f05d60114393808104c21a4a4a7c28f25f523e61478aae90eb2ccc55f89d706562a8a420c0ff0c85203640688f88eff37bc34f8dd68b1703fc90344f989f24352273c0051866318c6918c9a860b39dc6d78e791cd239b4733803b0b161dfc05741ad8996117442084f50da649220d2c5c5096504d61828226825f07a40d6812f026a06920b4c29319c605a424685d72602139c0f28874927331b473d4715972229f45e883b917ad00c601887148f63444c56886de8e5306346f646b185ae46ca0d2c729034913b634486f30d610db6269907116421ec41bc836c86c308f411d8d8a813f027c27685a306c124ce6288b34921b24cc81c490583fe01940154877802e2672055c0ab0d151fbe3f78f990a5a3e5a3f7c5250a4e3e6a3d8d2a914dd1c262968b24858f0b1c16182dd1ac517ae135825d193916c61178ed88b3731d453080aa8b2b1b345fd45858a661c2225cc0a109722252239c65f1f45112e07085ea864722ec3f741a7834e0a443d8834c8377405c18081ba855b155c1f341f58c1624120d3c021002e069c17181f505220a341328019198e0fb42bc856f0aea182c3028929069621dc15690d112190ab6679831103a6054422a87a683eb069c09d813905c6008400b826b05220a3466380190af215bc2ba860b0c0a0fb41a58323125207d483d919f0c9e0ab20fac2b916020084212829100320fb4494828d069609ac22585f7002e36a426581db038a071c0e4857f06221154483858503ea28cc6408c2083eb10942d88bdb18fa05a424680d5153601bc68d8d831b1a0bc469b41a7851a0a442388475057217dc010801700320fd41f685790ade15d4305860512520d2c1918397249624c429085850b36029c174830105fe11cc82e8595095e41641ec81a703ea28cc5368c21136e462467d41f58b6224e42c78e7b182e07d47b149399b1a34a469b81f5807a07d22d8d1890b623a242c78d3e8b370a441a5839705d209ac180859a921b029c1cb8017013624e448682e90a420c0448248dd91ba3d8249cc139109123767cc8f0b1df608b47cb468180461184340414fa1e6053a2cac3970dbe30d40a6859488c7118c61748d998d6237246acbab1529230e008801d19bd22c68fa89c281eb079c85780f48d4f0d8c62488d88cdf0d2c0a946098262192228cc519155d172e3d383ec8b7f349c714823f1be9163e43a806f02410086010858f052212ca2c7c0210966181c1ccc01907e90afe6669208804300843038cc3057d008645880170ce615dc1cc8017057e19cc2bb85712012236c2df82eb02664cbc30382e50b9e00842c745bf8b7a1a9a2c7c2bf0ce6181c14a80170aee15c4804858f04ce3f24175813b201204cc467908707da30dc99c458f8b3230e483242bf857e171c2c788b08b2f08dc49d458f802e0afc2e583998b7e1ed48ab42bf857e18242e185c50b760a44303839885a727d42c782d3059e3a8a1ccc0170cde331c168884b0cb6) (q (ReplayFast.packedGroup 6 0x8cc96a8003053602841338ee88143223c03cc00304160a6c07d814701de36f413380779c8a3aac0468ec50a5605a2001c14701f60a6c10580031b9a37446e985fd1b7a27046d740038536028410580ff01f201dc03c814701de028c10080a50006021c047802b015e23ac1e287a10e4a02c40ea8113023a3ea40c68510823b03fc07c81470146080405280870056023c0ea811d0226000c00688eb078a1e6c7f587970f8a03bc0ed81751cea39dc7378cad0f7e10ac22d417581de23ac1e287a10e4a02c43cd8feb0eb608348c4882302ea16ca0edcf411d7e270473641d5a34232d20bac37f1df902be10580a100f2051c03b80f901fe0a6c0518201014a021c01580031e723bfc79b8ebd000a044c08e8e191e66185c7348b570592497c1ba8c0508b21d62052c0ef02fe3ce479b8ebd03aa14942a180a5015e1c743818b570ad1029601c8e68814703bc051817f1e723bfc7748f37117a202c7e38a4d1e41028e077808d1dda3ba477785290bfa272a050c20b053603ec07f80f900ee01e40a380ef0406028405280a302ea021c0158ceb1866023464d417582ea07540bf8dd10bfa374a0eacf390bfa3cda0bac17502fe3ce47748f371d7a3cd43f78f3b117a150c32c867c82ff23ac83541759ba236f46e68777101105a68358b5707f50296050820b053603ec07f80f900ee01e407780a502d21b6c0ea914d092905a6912820319d600ac043817f055e0ae40b440a5828e03ec14d80a1014a0a3c2128203041603fc07c807700f248e485890c119021b44675802b02fe043c11b40a59b9e3d147a38f3f1faa3cd2050c1db0406082c14d80fb01fe03e403b8079028e03bc050828b051e099c1828ceb005605fc0ba80a5039a0ab482b86d90d9e1b549648591055e0ae41a48ccb0d650d26149834914510ab61e89225055a0c3a1e8c7f1212e143c30e849507cd028607f80a1083613c2050c0ff01f203bc0a380fb053601e403b80a3060a080c675802b014216641058293051e0f442e784e120da043c2cb43d1828e03fc14d820b03b603e407780fb00f201dc051830519d6080c01580a103b20a3c283870d0ce60f446408237216243047d9810e87a348941e8848f11ae21a2051c2032342028c67643fb9e6e39a496a8ee886eb00e4119873a86db17f42f443058a26139a0b4c16906090d260e0893685370a3c14d42a5854a0cd419d8b76854b280c19b89fe85370a6c07f920725f50a6e18981470ce5095615286a884170a2c88d81db828e0faa025c0090096094c1369028826b1b4c36684e902690746366830111b1072e37c8902835f1be42f6413d812629ea087c10f0d8206ba087c10f253629c2087c37d0ec102ce0598607021d02ce37d84f70396071c8238293002e02cc2e185c50b7631343288499027a0c9c39f88d50ab6020c34a86ab0cdd04f623284af11a902ce36086fb09ee071484a90470986181c14980b304ce020c1b1848b07fe09041a582fd25c902ce30386fb0d8213dc0ed9095208e0ddc2dd85c30526005c24580830c0609a4120834b069a248415c8679135e2344345865917b202cc5c9407f85723f4203ec2930965009e73280271d7201f478e807f1ac6013409e8dc901e6095209ece6500fa3c740138eb90466150c03f8d6304d2400c78f87530e06419a03fce6500fe0104787407f9cca01f478e80271d7208cc2a1852b233a01f478e85fd1e3e07447d581d11e06009c75c807d1e3a150c73282330692464a03ec0271d7201f46b18e65046221c203ecf0f00fa01140a380271d7239946578c8b0f2e1c0409e822f00fe3c0c78d8f11210a473c1e6900f1116006463d805500ae3c4c21584771e2a0ea425c81d8827b4b44732407f828e0fa403f40c387d2020a03ec0c31e1d01c602c807c804f009c13d8ee500e23c742a8828d051601d478f858d04da39947878041191646247d787971f8e09441ba8f0880eb00849704071827a39940388d63047e009c14580751e3e00841728fab154101d60388d63004e09ec772826d1cca400c3a88fc7051204f411f858d04a20d3c78482e51f5601d4270876a827b39940388d63047e00cc013827b1dca09b41468289200612cc3a88f1f1f8e16341288f090bfa2b1c1b885a080e31574013828d051601c478f81d100420b947d5867319c901c6013828b00b209ec772826d027a3c0c03d8e65008601146e48e1505aa413a013c0711e3a0a6c1b68d6321ba14f41fd8e650a5607447818f0905ca3eac11e820b139a1d4c3818aa1004215ac1478657004d0db614d80711e3a39941b690030ea21c043fa844519510fee2fe8f1e853701c478e8e650536358c085836da2363c4214dc0711e3a399414d8f03047a14ac86e91ed0a7a372490587530e06159c1a4c65f1e350a6e0388f1d1cca446c788810b1ac604f602c80191cca0a3c84283850ecd042e295823f1166400a038c07105721dba038c0711b92436400e8f0f018619243d940c383d23992038c8bb1ac601c486c80610aa2089c0618f1f11260cfc08540c38572399485387590f3e2182038ce65006604f478f80c3223601c47888f030476497c3ac871106923c6a061c13d1e3e09b413d89f11dc901c609e80a704d6446c78890d9003a0044038813d1e3e07fc14d82950bee030c65880f307f63c4a14dd0d900ba154409a85b71cca) (ReplayFast.packedGroup 6 0x4044308861319dd01ce0398001800200141cb8395193a4622000c001000a05fc1c9801882ff30542638c2a800300149b2800081ff14dc020820d0eb21e7c1e140a185724292044d18d065d01de07d814701de2d5c285803b011216743d0872501fe099c03b8233014103fe29480ef06da272a044c14716ae03ec285851300064c6c910931301fe03bc73a817f04ce022421482610e4e067c9b388a084c339d42d08b5682ff39d45ab803b04c23bb2044c1471cea2d5c07d850b0076000c14980ef104616745098bbf02fe46243d085f90bfe0224046828f05161c945c58b0b016207941d145a1a312158473a82db046d167664583c50a5239d22b0c5611bfd16663768c1e8b2f01648e480032109053e0a78c548b0b00641d489948aff3fac296437195220dc4533457d8ee213ea296c69f0a5a22122bdc49909fe1c222b5c00300f515a62c292008a6727144b944998a5a18d484c83c288b30c0c492400b807a2384646800b0eb1100629884011055108e34f84fa88031d5c4008759007a0b84308845923b10ede211890083fb0edc0fe41758b3e05d215ec5330801068e15e81a2862b079418a4015802a1a0200fc01f0931159e00183ec834b17340d241d18db2074213fc05d04fd05ee0bd8b1e8aaf047c5bc4543828e020a29ec5c30965144624e8c8e89d30ae459844e7802e15fa25cc39517b912be1cd8c288933004466f4493802e186a247c6f726c511fe1c786e30c821b22232c1dd03be07844ad4431846a4c0a15fc85f15962a9c1bc8a42834b069484e8020834b06942188acd208e2e2c2e2826904ce119423f8bc10b020cdc77689371cea374479b808d06f2081c15f447f834a10c4823890f0b8a17242de86ef199e13842be88b7021e24cc8e389ce88cb17140d2890f0b9216f42ae8ccf194110c68238465086233149a9847e8863411c5c585c5177e1bb42708a7b03c20e943c7881d121e17242de85a90862333a232d0471716138453d81e10b8a16a4247828b24563284232448f84d2411c4d7922b1b9603cc23fc0831ac911965c58bbf19c22c2a218cbbf0aba18042ec828b1615106e24a84930aae0f8a1efc3df21e50f460f28379261e231a14dc5b11d1d06360c680759c6637f4968829b1c7a0f4403a8d2a853737f471992d1231208fc11e82331a56387c702829b06bf45a417e8384853738cc218829b1c7e14bc20d8dab078a1e5c7e3835e883711946fe83d11a5601d420d44659c7a38cc218829b1c7e14bc13287071c11106e20d8dfc886338cc0208dfc858b0bf465b4075846208ec70280751c3d0a6e71982c5053610c2162cdfd1a560b1470f823b08374b4471942c5858a12ca01cd1951fa600e21bac23f20060d463a9870308350b166fe82c51a5638cc01a83511c7e41443d0875b0a5e08341628d2b06ea387c11d8dfc86eb0dd471e82c51a5601d470282311bf90dd616283751a550d461628d2b06a2181c71e8375847e37f21a8c35104d236aa1a8c2c51a560a4c010890a858b0d441628e3486a338cc1a892d11bf90d461e88e3d1bfa08cc4948e04858b0a4c04183d123cd01d603a828d06a101d62a8822705fa009c2328e3f0c0e099c03a82c51c110d4662c828104f6382403a834f08fe009c162c3511c5901d603a8e3f201a48e41ba40758aa216a403a822705fa0b1471944658aa2089c17e8e330b520b166fe88df07a234ac01984650f421d6c71682c518e507fe925918280eb16a41e88d2b18b209b413d828100ea38242c68dfd0066237c1288fc70ea2084415c81ff08220e120ffc55103fe15ec2be868d208901d613d8e09050209b462c847f091e36ac13d8e090aa20f44695828b051a01d458d8e3e891f0f446958dfd006620e41348e3f11be1634108904d04a111fe17e9147241e00743eb866b0c1642220fac1f50b3911961e28e3288b70ae41a644319bfa0f4471e92d1047a2e0470f441b8a5617f43ae879487a337f40a380c307a210ac7198537008238d489e88bb078a32cc70243d19c6614dc02087311c6a0f4471b842d078a1e5c38087a3239e46547028c3f1c110fee4898fcc87a338cc3988e3523120fec71d80410a6e0f143cb870107a238fc20d8e05201e11fc1e684311116151c3cd8feb0762116c70484ad236d116e0fb8c5b18ae16342da8ff30e9a1b9433d87f90c320a5c41c441b9c66229c0f443fb87a238fc71980410a6e0f143cb8fc707f6381445d8059225209b4704920323da36aa1e8ce33028e0dd470283d107f733e470f43d18c0e12ca1bac6070a72008444f435f84f609b49018e0880c3084c0008c5d00ba018447b41fd83fa46f21a4cc3d14810c161828b6f145d0c1619d832513f90b2637a8670857b029c03980a7057a001416480270fd23322164c0a7057a001416484c719490b263ed8004855b0994887828904c50a6e001802084171a847978f290d3a3cb20edc43907d507565aa8b5682eb09f42a5416982d234cc73a8e690e4639120b4c38925a2359c42a8ebc823b000c96240f998623aba057c3f500072dfc00140a58e5238c203cd11306bd000e001829b01f6051c07780791ba239d479b8c8b0f421c9401c82671dd900e601c91aa80f3082c14d80fb028e01e428580a39b5e4b446e6407980060a6c07780791cd200ec29483c50f421c9413380a1a356394a03cc07901de))) (q (q (ReplayFast.packedGroup 6 0x3545388161138e0ce4375845901ea0c548fa83a70f1a1de43c4838b112e226c51c801900f6331c01684a514ba3edc0a1914905f2086c0ea85610a8e04141e0808b21591296146820888f700545388161138e0ce43758459062a36a40e391f5074e1e343af865714720fd42ae82450426054c1a6834b05721954355810f1831116600a89c712ea01bc51c4315802a024c22c401582c2195c1498a87138e42c484e86fd1516005453841ff851e29c20b0ca8902c21ab453d41619512271c543904714e20e2c37681e514720cd418a878d0f221e2439c875f0f0e48e44ba806f14f6116404993391506130c86b84d909962a2c542867f052a3f243e083f704261294122847b0bf6129a09ec29114e1005653d8a3903ca2a2419c92d30f221e1c3c688350f120e2c37285f71132225c44d8c91027a4d142d685ab1506024c54085d7088a25d400190b121921b3426184cb002a2a1433f84a70c7618f4320874b14ba1c948798fdb01620f64234844f0e4205cc0b081ff14c904f6544833b0bee3244372904714e207941dd93010f1a175c41a8a81268a04f454145bf867628e22d7cbbd10b229ea005c527047e002a2bec01b14a1152634f857d0b5d105e1978549082d16f634e86a31ec916c601992dc818f031c02445a19fda16d20b4cd2d02d10aae00e83788407080c155447f802e1ae20acc26d02b217c2007c00f08fd16760078660871b003c1c64585801e1c622bdc00f0e8d152e00787448387003c0e14547801e1c3a294c00f0e59144e00787fe8a17003c3fe44eb801e1fea253c00f0fed10f683187e4830310f40c084d280f301e41c241d1835a1b3436581d08907411c24141d7802e075a248ca19066a2e5221ad141086912067d68281068111b66b392d11a65119653b824c88bb1b5441d843e859322dc32282c886ab05bc1aa429b8252014a0eacb5703aa0a6a22cc9751502111454340018002116221dc0010b0907d600081f4825f00040974079800201e2123c001048d10e60008ca6879700041e54437800223da21ac0010c3d105e00084168817000448d4155800205521e7c00112610ede0008924876b0004472405f8002017a1d8c00110f50e8e0008828872f00047e7439580022a4a1bcc0010fad0db6000888686bf000482e4347800240c21a0c0012089044e0008112865f000436f41d98002076214cc02104d5080645090a500064c6a0e8d13308ba4c3204ec001013a098a0ddc1e5102506160c28abc82eb1b4c48a416d879225ba074c201022e0b8c0e883790cd60db407483a921620a52074c11705c60744100837902da05d4335836d053203a421a843707da06ec45b8fb482db000433582e3208a10ec344816c83770bfc17e924523b505b600082e3022e07441db843b03761ec2074c00104020b8c335836d0532099408b81d106f2167c0ba903d052a0d040d88fb50aae22dc074835f092205b2100c00105c6045c0e8820107260cbc17f809d068e0db41ca8581115a0bbc8e2835d06b61b7c39381d906be152a1cac0010c0a27a482e434785c6460c30583ab115a330414a432f85c60cbc1d5834687270ea41a643798002181455c436d8002095c13e843a853300040a38019210a0a641d4855720610d7e21c83ec865f3ed41db860511590b7e19c929c857f07845044279883a11b213bc2df0d3e15ea0bcc5e7227a24b2029ce21004b05e471580531c5209e46d292f90f363fac45e8e070f421d6c13b8d27004a37d496890a7047a09ec1af8e1684f3014c71481791c5617f42978df519161e6c7f58ff304ca381a0f4c52f183620c2029c1791c5609dc6938025117609b402c91291c0e014c8f68da480a714bc24040259c02009471185471bea07e40bc8e2b0a5e0ec464587970f361c047f583cd0856473c71280531f9a381c2c685b50e9a4624314807480a700947118e011bea322c3cb87010a8e014c1e7847718f207a2012cdf51c0205e471580251c52030e2fe89c0804b09dc6938025018509de6fa827700d216fc968427780d24b4411d8c171c2e15440f4918905fa451c15c8227003a1044146828111b219ac844402582f238ac0778e210a5e37d4020828f051609dc69382791c461fd49488e290476305c70b861505fa01d447a8e0b0cae009213cc2771a4e0a2c6fa8e2101de446c40f8e0084ef37d4710814716fe38a465c8e1682f305e47148df504ee349c80187590f3e481471042779c4205e47148df50a5609a46d282671c0e023483580ef0042020a0bcc17904d236920bcce210c0e14e425982671c2e381c6fa808d0a6e13ac69381470042227c67c8e00823b0e6c1b6811d066a0afa08ec39b06a60de4062836d03ca0a4c94692d30f121da41458a450bb20474124827904ed04761bc80c5215205e41b486d3023a09e60678100823b0db40f28293251a4b4c1cd80c5057e0a2c52287890ed2134c08e85d902f2407c13c832f042648e435543798736000c269436d93e60df44df432f865e0db458a837d16390db61bf837916c90cbe52d8a4906f6297a130c4c50cfe05c40f087910f161d043c38817109e065c86284a720d2041c205419f808e10a20bfc01704ca0324353400b85c2002a039c3b5011e1c12002c46524ea22c2000c001000a236a000c001234500160028073007600041cb839322ee0d2c15c8657190e) (ReplayFast.packedGroup 6 0x28f41dc8ac288831f343e987df0f264b5c51a90c715951066220841907d501ee4ed8ac515d24b5c04984410f1a01ec57742d9899e02a426b84450806074425e89d905b22b9c22787d085bf0084502896b12f6262455684d107ee135c90390b9099e254c0e286cb01520b7c3c687910f9e1e1c863898303a212f4938898089a325ec0108a0512d6109421080a709c613444c483b913050b6657682d9147514d6325833f22ad1446422834b062913d61349122895b09ac80c84b2870f1a7c1c344858d22238a228c5311fe500060e6800084971bb4125443f802215f2213c0410b610afe0ee82be85bf079416f43d181f60f2200fc01d003d0d1e3d58c6686131eac28842f786560f420dcc1df037104be0979212859b005c353425b8572339a0a4c93d108a0a84184412b84d23df2054c0a90dfa42e457140a98256430436080a88257434457140a981522b5a093c3f7014e034626b842681532bec57f8a41159243543c8874113be0df40f080a9130e11145718aeb0126100c5798af9028a13140dc84428153432c5714073868e0202035d04708f6430400a86c1144a04ac32b923912ba411c03982b90152287c262806a815304ac265933880d71b045128a0921aa1e2c40b87910e820df40358a210dca287c12d82cd0cfe0ee44278fc301521f0a039c9eb05ee1b0451290c1002a411c50490d50f221e1c3a0837d142604ac91c935512ba21f42158093267228742618127087e132c50f83b902e243140a480a901a201ca0a4d0d50f221e1c1dc8171218a110c054814900e510fe26190c1002a1b04512904714120df4095923926aa43dc2a242f7825648e427a412b9446430400a8a130d8228940358a2110fe411c50490d50f1a1e443e787870ac214d450d8093143a04ac27784f10d961b3c0e281c9118610fc22083f7078e431c50f84bd089e121417b856313ad0bde3608a25141243543c8878707ee431c50f8a23143a18fc3c6883500d621fc54782f7095904ae50990c1002a411c2b085351436024c50e895d0d82289450490d50f221e1c3a0837d057e130c2658a1f04b60b341dc8171218a43dc42784510c5a02a465587350255158686080150d8228948238a0906fa435407790c904c215162658a1e8a6b10ac27ac06b13ed12ae33f851288f70c4c23d44a7a1820052035c2911426129c0358a08894f284c33684a70af2284a253ca0900d6284a252c0b316011036206875082db03ec0b6402585aa0b3c012448d8b3e168c1a0447ba5f6147c55744598ade308a126c24d020b095c135402f820a318469b802f1b65103e89a82571031101632587ac87cb446c982844087972e0c11b43c196ba24ea1d8c1c926b50a666e581470a86375c6d8829919f230fc6df400b82be002a032c065228d0db62089088810315ac040435584760b5e6c082d717e908d611a86311ac90d4603e8020827b3a1c72a8e7d1cfe04f469a43338f8209ec58c431b8d9a1b4c36c913f06d90c563128c0485f71c8496242f982be11b217bcc7d18de338c2228781081e123216dc041181900f601f803d24310b365048a2510de287a12dca09144a216450f41d189960742125c6eb0dce301a122c0fb0761055e5dc8a13002a2ef45c589af17762f0c06a815684371b2c27a4079857201e4168420f977a29ec2628bc280eb0b6c16e807483ff0d4492f41ad804202bc0d690cb004106b60d690b1004106b630386f70de60c6a0bacec31e9a39cc1078d6a80d701ac5114173a1a2133c2c0416f84b60a520b0c425002904fe09f8e18811b023435d413f9be6385c2638074827b325421684ab0f49042610a85450d860bea082c03b006a0104689400981e614c4905900b0eb2002480040f586662e9a036c01700da19d42dc859480db005c30387ca80d701ac80c801480d70a344f180f505260a344f1895d03ce195c1cd92fb183a1e243b487910f0e1e3441a87790ebe1bac09e8105140205bc0c3839b021e1574149895d03ce195c97d8c1d0f121dec3b4878d106a1d7c4eb86eb0716220443e80d30a8e04fc035821513f201b431c86bd06220a5c1aa406d8aba0a4c4ae81e7183a1e243bd878d106a1bac3318b0109862dcc20280a9156245443608a2480d7034c12282430a8a09cc036806b0d861afc2ee85df0496198c1aa85350c260424385413d93c6084c88d817920be286a082c55d05262574069865725f6275c01085f7020a27e41a58641042a3b1c33182f7048a090c13982cb00da2ada082c6fb0526005c2b7857502ea195c01083e50d561b64483825f1602169c36084cb07ee28948638a1e81eb0a4c4ae818703ce195c1cd92fb183a1e243b489d700421bec3068a571fee174450d85452696084c4fc83e50d560c3c087801925c9022e2658b0080f71f3c37f402da25e15ea00ac161002a2a0c0168a3900f60a4c4ba89c7093601bc0f190d70e721e3460e813c80f70054541816100f6126c4e3407b82c228e45438015150601ec4ba8be5138d01ee543802d02c20054541863f0cae28e46488667107a1e4c0ff802d0776271a016c9c70b7e058200aca7b208e00540b0889914e247d437589c706720e9c3c687910ef21e1c18a86fb1b522c040e281c7098600b487982cd18fe297422782f9052e06b454283eb02e615d41e5888314c900b623d80930e620f6400a89751502)) (q (ReplayFast.packedGroup 6 0x20ac74340f782be014a01cc03901ee35f40018b7f1e5601ac5668cc5067607bc5e040f7807203dc03e81ad1e56411c66240f79ec200d4034803901de3df482887a10e4a3a1c4a48ed107a609049b3918901f63bd47fe8ddf01ee0a3c1a240f781ee03f417e83030b360ed4023819d072d03ee0de827b07de0a3c1328345058a074a01ccf6101de00e476880fb1afa207c74340fb80723d8407780fb1bbe03fc13383cb1dea348c74340ff81f6377c5bf80391ec23df4743823701fd00e6077841b1ede107c21684491afa03ec6ef84251d0e099c01c8ef48893106c7b7841f085a3d8422c8f7d04ce3bd42c98091097e3a1a216c42b085a4d7c7b4441b8836107e00184491af9106e7b0841f1bbe106c7be82671dea139c6be808d1d0d139e03e8f2b0b2e1214743441b9ec2106c6be859716fe3a1c7958485804a462220fc0fb083e35f420d8f7c88933d8401a8069035a0fbc7be90510f421c9422444599ec214bc41b87a10e4a01a420d83ef089303146ef8ffd037a3bd220dc06908923d846be803520a21e643de80ef1ed2013c58192e5083603bc6be8f61009e2c0c01a90510f421c942d480c51bbe10947fe8ef504f63a1c1208cb1051e4d9c8c74449a6be3d846be803520a21e643de80ef083710ac224416785ca196c0b344158b2e08da209c3d30b2e08dc5bf83e7998e2e021e9d2d11d0d0f3e2d0905087931054192833716c10d260598a56864f229414880b3064e434408292fa864f0d2414983c9064e43442094327a1a20c9c6d481c50df642542ba856f0c0a0a4c14883cf214a0ae42738366879f0054035860505221bec00b80b3027e04a41e78459090a0d9e0878a28864f0d9c1f586fb016618342f185e517fa0a4c1e4834900b60f9c0408da90086071c627864d064e106a1b3c0b30df618342f185e514ae2ff414983c9051a0d2494783eb00b60f9c6d481c5038e0d9c24a853b24c10d2637d80b31fee0fa46d481c92029085634f849883bf02cc13540cd819a25e41a4409f94f207cc04f84f317ad027e5e886fd013e425453e409f97aa2b5414789b103be15ec04f8b3907a628541448b69161a0e3c0a182152292034c275409f8e862852000c001013e07622bdc17114f22f42204c5f30b2102ce0d6807d08120a440598c97062915e682f902b0749017689e805c8947008c00984a289d71de42c244ab8c8213aa20dc53b12690f7e1178d5083a72e2c03581e505262efc859878d106a074c5dd923917160a4c5df86ed00d62f049158ca12689074e3528b8b07be03740e992392456432484e841b1786113c86084cb0b5d0f7e1498bbf0d4a2ee42eb8b8b00d6079485987930dda0e2c08080190af22eec91c8bc1219242741ef8bc316ce132c32084ab177915e60808069171601ac6429239178115ae88880df161514f600c93068a730c4c339893c82ab19ac334848d02a9149e6018dd688fb2c2c5dc8b8b17762f0c5de80d908f9146e298821085570bf41558c928a270bf41d483ab0b81144603e86f509c63fda0aec65b02ba285a1d8c4ef076213c2282c32d145503d607a88c889bb109c10844bb9a3e1b72259caa924dd129e074826a894b06b405644a384b2233a244c01b0026020221ec4ef09e21b3495644138116104a20acb6d063a2e9a052c0a51ec50f9614880188437073c0e4821b097900f601e8df6877b35bc42a8ec687670cf430a437f8a721ada1a8c2930b950bc62b0921b009e1b9c1c5934509120bc431f8527230a150431388030e061c043a683bd0766176c289410b85b22a5c25190f68167171c0d684a480fb12cc14886070b8a01f42e386fb0bee0d4400c828d09de425488d80b307fe35e47418f7302163d9a03ec5c70df60d4403e80170a7a17142dd801909de13dc84a826904ce02cc0e281c709760f94519836919760dfa1f2cddd121635e21bfcbf3069504f611f813c85370dfc14d429990d61bbc14c84dd25c10a6600b86af08790a1e12b80ea820b1bec2bc910c80bb089402e83e4819b270c47889bc804300840219047028e31ec1e48081052a038c0668057086e433a010c147079200840828059225209aa082c287020a129a143c54307d2411c0a38295227a18cc20a8fcd050e303c1774105830e2e0c2a19047028e0a541f48021020a141414c8f231e4a3cb445a8eba8a0b411c97d90471556190a082c105021d00860a3802109661604282851b25c21bbc26ec6470ce109be0a38020813313742618b2304de0264578426f95fa137426181d115ee433c2628a3e8133137426189dd223a2b8426782f301522b1c57e856b130a126c31f8ad50132137c5528a3f0a220c541be8b1704de15741fa44dd95c2137426f8a3e89bb135c5f09047158e061c727837d09ba2bf22b5d0c909ae2b822b0c1e517c630722a2c011003608843d64179a23605e2271c0170cd21a6a0aec15d11f9125e53b82b086430ae445f41bb97aa0ce45c8405fa1621b348549307258a017c24b41678ce6212a05ac12510d900c619c8143016a0c840dd91490062059a268c4cd267111065238b8c85bf126c1a6831480f742ec03d912505bd01ee010807b08330fdc95b42d9a1aa48c4863407b888a008450285f7002e481c85c86c1099e02b495b81c503921b3436586cf0152029c05e80c905b201ec20c83c7101a29b4220848915ea) (ReplayFast.packedGroup 6 0x13645a6404f946e02a455e8b73156900e6194832d015100c601c804f17224304018404f813e4ce426b8bbe80731b045eb4031942a29f401c83b907361a5c38a81e50dce310c1d287890ef61e3441a87790f9e1ce43c9891d123e07442658bcd26722f540dd8c8505e209c4243849b00de113c018915b0eea45445bd403983ca1b9c34b839b18860e943c8878714fa029c01c8bd1218e042c1fb85a901a22efa01cc0a703ca1b9c34b839b18860e945df8039178e013c4d880f300b2133c5ea40598d2e0e6c6218c8503a22f32027c4cd09421e243b487910f721e343e780ef0006040406f87c9089a033c10d8b0d17aa1eec22785e12222417c38087a3090e45bc8078432807300e434b839b08061c5201cc42b03ca1b9c34b839b18860e943c8878714fa111c20187bb17a21e8c8638cab0215002e19e83b68013000c96290a9025e0ae402c8009001600e428180768073000c088807d002e1cac1f6826b05260444147889f00720f6c08784ed07fd00e60018293004a3064877852725b617f41ba808d1cf5002e004807d04d6000c145828f258a42a4097803900164b9491c834b0612467c068810e807307c4149923906960bbc184809c80170a4c04c807d00064b14854812f247242c484e834b0d9a0c24188804f14660b8c01c80b91afe3a247c0800b00a5013e14980990bfa013c51990f1021d002602c8003258a42a400b80090a061434050855107c229dc051826706d202ae36590b08147016405080090a06143400b8003258a15441f08a770a9e4a4c175826b04ba1e02050c0090142028c14980031a5a0264281850d002e4b141f0828f215204bc0578b5d159a3ea48928aba8147028413580090a1a140c001828b258a42a40f8809d061a0eda050c00900060a2c14792c5215204bc0d682670142084c088855507fa028c12081a506ee07c41b182a1076d028e0d6828b051e0a4c04c8acd157a28dc54c8acf0b9a12c40f086ed0af102860d680090a1a140c1478003258a42a4097801707c234b456685cd16ba2aec49d4009a472002203bc27f0201002602c800305160a3c96290a9025e03bc00b8009035a099c40a881b212201dc5668377048101de84883630542089c422816880130164001828b2152005c03b8b450a42002448482268013148c1478003258a03bc15c81490012353c127930318120bac8c492091cf21e843ce869f0e4a200405892e7031e39bc23481748013148c00180ef014611b405080090779028672291cb1cd101de001828b04d6467c14792c5215204bc15c92c125f60d9a02cc0030516145485482a900b201f413592c503e2027202cc00321520aa4287828b051e4b14097829304aa089c02c826b035a06949708d2d14660f0202cc0030516095485482a9051e4b1409782b904ce467c960810f155e28a2001c58b00b2000c5664059828e000c5bf907301e201a4149858b014201dc109805925e602ac6508bc100d62e2c37581e50d8d01de0a3800316fe41cc07880768143162c0a3800316fe41cc078828b052645a433980a081e3325c38f8b5c8157418c24740a1928e328476240918bfa0092015c017084210a404d847518be11ac0cf802b07aa225201dc0910076084c0128d3501420a4c5168d5504f624a41488d7507de2e2c477883f135e2c2c1aa858723f10286053826b177e06f41f74091804a14949028bff0f2e1e843cd87010eb63fac8018e55037a39f4654842b1f9a0242038c02500e248145ff87a10eb6400c72a81bd011902467fc8e7e811b009490287a10eb6400c73e87970e0232a42158bff1caa029c1ed4071898600ec0538213004a01c41358249037a09ec6ba8541078620fc60c85650f36162415c86571fd6460c2d9906907de210c4d88b0d0ed203c41394071898600ec1098025078620fc60c879b09fa16342c485871fd615946aa85b30c5a41a40de827b0742210c1f782910ed209d4583404b95521d3a012ce8700963d849689189007200947954039809600e41f380fb1ec1013e7b08e87231201c4027801500a604a4035407180963d84743803901424622027c04f015a012c7b08e8700fa3cac03e918925a2009620a8024809f013c02584131ec1013e132804b1ec23a1c020808d1e5601f47be90510f2e1c048c482b91ee602ac77a804f1ed20fac0a780711ee2222c768404f811a3cac03e8f7d0b1a013c0258f61015603f4743804120a21e5c1e880430a6e07dc00b805b205a00ac76881231ee209e47b781e910e6024410b821908a503f602590c102d9023674384851ec1013e7438f61096e1d643cf804120a204aa025c04b1efa3d8403e824107a5012e74385311afa3d8441b83d30f2e1e843cd824125ca3f1c3d187c50eb63fac639936701fa3bd4046858d08a216d46ef85ff0096013c22280ff0a7d013e7438f611afa02346ef91951ede013c07dc0fb1efd013e04d824100722aa442490bb099e0d32025c04f0096156c7b440ff9d0e03fc0ce82fd068a0a24289419d8072166c55483f512e503fe0c3812903ba0a6c66b87b324de011c47381191e0e3dc41658357057503f67b083d31afa3a1c9728531106e1e843ad8c73048203f401c827b052a144c78382cb1efd03f67438d7d0bee02cc7be85311ec220dc3cc879b0f7a3fac7f98ef504ca377c079844c81f7014c7f087a10eb6)))) (q (q (ReplayFast.packedGroup 6 0x51c03e82550e3e02cc91282710faa09d427b86cd0dfa0c3c0a8811b04e630b414f4275828e02cc13887d500fa489412a871f038a071c0f9830f0da609cc98d82b504ce0da2139cd2d0a72122c18a427189e601f40e3830f0c9e194c0a04147a08e01f426b843d08d6188c0598223028d095603e851f1145088e1118128849f0b4c425897708e63e9432e8fa080bb3edc02e424785522d142ac4227855e0ac400e905a82a70e440698528803f02cc64c81a70aea02cc2f785e7003e0c9c45481528437286456c806f01e10866140812882ab0cf41448224807b0b6c213803c8007000c1d7400180060002025c0030095005e00b815480f7000c03d41578006055a0b7c00302dd085e00b84168177005c05d420d8006120a002c003000907ee001843a83ef000c2994061800601820f8c0030e3507be00b868283cb000c12341e18006163a0ebc01718d1074e00b84068387000c663408580060212072c01701c906ee0018ac0836b005c3c041a98006249a0cfc00326a5067600189b2832b000c479419380062b6a090c0030241063e0018c7a82eb005c4cd416d802e25120b5c0170d1905a6001908482c7005c349415f80061df20adc0031091053e00186648293005c5254147802e206a0a0c017102904d600b87b4825f000c34c40ed800603b2095c00318b904a600182948247000c4b2411d8006219a089c00310c5044600189968217000c4c541078006263a081c00312ad0406001897e81ff000c4ac40fd8006257a07dc003134503d6001896881e7000c4cf40f1800626d2077c00312f9038600189ae81bf000c4d440dd8006264a06dc00312a90366001898c81a3000c4b640cf80062582062c00312cd030600189ba817f000c4cc40b7800625c2055c00312a1028e001895a813f000c4d2409d800626aa02fc0031341012600189ac806f000c4c8402d8006258a004c9a70007000c060802c80070a3c024805f0006005c01b809d01464b1403e8009013d028e024800300be4b1403e8009069a0d1433484a70621027e1a683450cd20c44135848d11990276051803680bf000c1fa8036805b4274147802c806f0a4c01b402d805a432201bc037006100b626b8293005a48e404e8009014e132c00a8b9d17de0ee45f4402d805a130c0248313006e48e402f809f013a48cc1be87910e82000c00480a7033200ec15c806b02be3082016c037013e012491c809d0012005c26180c5017e02dc0678b9705162c241c880d904ca0d2c4cd83b502d600b408782a101560d92016c06b057e000c00480a7057200ec016815b1841033e05b80bf247207c402480e10696266c1da844b07aa04442fa8bca80bf017c04fd0cb0029017e02f90cb1741017e91c809d00be135c035409d869a012202fd0cb013a132c04f810f21621b34024800903c248e400b831300be033c2cc828b017e02dc3c88b11108246440a28be6819f01241898003180202fc05b884117f222342b0405fa1621b3c0049057197e05ec02f409f82e22faa04ec0490012029c0f084c306264a8c3c88741032e05c42658bea806f432c081909d1786427404e80cf00920c4c0358bb907761e443c48769006e030404f9239230500de3c38741177a19fc03581e512220e2c024828f0626000c077820f002a0ffc40283b902e221640ca842f014e00dc08381c30ad605040fd409d819e0124147853d014e03445de809d07720052068d09d24720124147853d063e0f1c07080cf03e20c4c4918a1917b215845e783dd072a1c82067c28f1715030e0b890c70e7a064a05cc8c9065603d2058ce79047e3d4a057c1ad04d5028e0888566813f000c0eb409d8006030422f408d8996058a024c04900060444145808d06460fca046d239052616040468269018203141478031192e3ea484e83fe811b07c42788049000607c414590a9011204441f992390012135c84e84cb09b6311a041cc890929017e05b80bf003e21e2024c04924720a3c42290b10d9a49a404e40498092000c07781688093012491c80830526017c00b80bf016e160485883150d9a2104640405f818a012604690cb03e213c40018101260e136c00a84cb01b6037496280df213a07c418a90b1208e1b3404f892f092a017c23480490143005c420409f800606d423e408d8006020c86583f51599020e00180171a5a07c41498643213a42c41478581115a1b3404190c1219610c404e884504b61194046811d1f660bac09d8840813b000c185830f02a2046c17d408d800634b41498581035a353c03b84310d3e1b842ae83ed078e2f9c03587a917e1020e0f88643051e42748658ba1000634b41498581035a353c03b869f086101de03b8d7107be350203bcec9097501c608984b28083000c041403b9a6a00ec6b9804100e235fc16b8d651b0201dc6bd92010d3a1e741e788011aaa22246ae80e908e901de6b98d8100ee02343ed8d5c811b00ec6b9807105ae35946c0922d094e014a03bcd731b0248b402980470352462415c82cb23a23572038cd7300fa35941aa86b11b0100ee6b9803b011a35fa01dcd730082009482887a10eb6030c6a385fd0b52027429592d100ee09041328d19007601c4214409d804a35546b98041011a35fc2fe8a8c811b01f412092d080170ea4005400184f604d414a833d07520eac1429305000101de11e820c80b3) (q (ReplayFast.packedGroup 6 0x2df4124829706b1017610d822700ba0cfc59d86f701e200c48238b9503221e443a09095267229fc26984c305ee06dc88a405d8dee03c40189047172a064410d84451792010456c87890ed21e343bc8b6b02860424587909500ba0a1c1bb803a844f010410d80d28447124456c41539a7a17f469f40138026054a10cc0130431000e00980028003004c0004031802600c2010c013004102660098098843f004c125416f802605ba0f8c01303e1061600981848183004c06042178026227a0ddc0130375070600981c08327004c0c9420f802622da106c01305e5082600988ac83e7004c17741ed802629a20f1c0132111077e00985808253004c09441238026048a0e5c01314a9037e00980de81bb004c06e41c9802629d20dec01313dd06be0098b50834f004c5d9419f80262ec20c1c01316b105e60098a0c82db004c5d6416580262d0a0b0c0131769057e0098b52823f047c6f44157869e425a087c4f119b613ba082c01306d9039600990470251038617e8226816709a435b40278586009a009d0d10025006e00d822104c502366ce869f009f2e344e98440803f0c4c9754013803e013c14886fb212a010400986f107fe00ea00fc04f0026007c059903f1b52041480c8019038e0d241f9892917ee0822027c01300d20fd40cf402380da0d4a009c01f034e008c9ac860b003e0c4c009804f01664254277904709ee0d34002834b039211540b0805f00d6067c070893f0d820a8404640e1871603845e08bb9177630740a2816480470104302801f208e138c8a9810e803f0c9c47682910082331407240138046057c14681790026057c00f835081cb067c06940138026008e0f9815e80270a440af860b051a05e4011834d0026093c42b402382be013c059826b10ae32fc12781830695004e0af85e7003e0d341a281570ada19a42b98fdd042e004c00d8023188a03920afc04f1f9a077a02cc2c70075013e0278059064d018662588c080b30f94027c04f034e2c12027c28d009e016486c8b0121a2018202cc29100b1055e1a683450ae6138c939847e827b2aa48e881ca80b32c1402780590df62c0427b9095038a071c0e4813d26b20d2c1a68309011a246418882e90da611a40af84c108aa43440ab408d860202341af413d960a013c37d909502da4344087c10f04c1013e27a8291160a078c13281bd05fa07b41fa8059014e0d9437d81f304462c04106820f035e130c1bb85e3009e00ec0129027027907fe55482e883c72c14148834d037a07b41a483f500b2029c114828d16020834261837725ca013a0dec21f160906be49f8940834b00ec11f8024819f074406740b9817223242828a0a82a72d6c09440d581aa034c1938e691e76054c13482651e723ba479083ad0b1a203c094826d0ec5054e1938021094a150a06ac0d3008206b40a991ed01aa09aa0a9cf37035a3ce42fe8e6907123af40ea872f03fe201c6e68feb04ca114477440d5837a0faa069cd331ace35c4263803a811302243d6408b847e3b6202fc06b01a62e6402f8abf0116454c5cf8be520322e72045c47b002a2e2c0d6805f02a62e5c06a80d3173205140f18445173a0a345848391034a1cdc2a3817101162e6a0d2cb8b01a62e6402f8abf00de078c90d8105173d054e5c5801f04be017c0698b99157e2e2c00f8b9d17ca2e7c8a980152672051403781e310ca0fdc23d81af09962e845cd8171218e1f843f3873902a60694584810b0a6a0cca104c10f007506be0d681ae81a72e2c0698093172e017c2228b9d051a069c10440d380d62afc557805f16be050c0e881e31736034c584805f06662e5c222828d1739034e1c780d3218200540b8854b0b0a1db43bc810884bf17cc094410b84ce042c12f8445165d099e12f8b2f04e2212c0858b2b164e024c596826713cd09c62678b2884bf1bec12f426797ca2a7a12fd0b91651072e66b81ee80db097c03681cb053109860cf803a84bf01f435b4255a6c60cbc25c825f026903064dc80c0849f179c288422b86721582112c1ad0df1072e0d681ca83532aa40d4422381661b5a107c0b30c1907ce0598c9883db02cc5fe41dd86fa09820d9c2b919d106c624e8346834b07740d941678592304a0aec69f17bd051e1c784aa82830b94014411b8dd21802014c029016601f40d6811b22ae191c970411b805202cc0d685808053051c08d81ad00fa00a414482671f56059c0d28180823f378c6e08dc708f2379a08dc0b3025100a6059811b0362047c15982af0a1e050401487d509ca08ac3d9846e8283046c08f82b30c3a1884283850f055e06c403e81ad028e455c848814104ce139443b81cd092a09cc450846e8053046c08f82b30c4205040d88028828302cc47487d4823f046c0d8811f022e11ba08fc141023e007408d80b3044e08ac11291211821051e0f982748283099c08b807d035a010408d8141035a046c059807d0b0222dc9978716828334b418b89d5062a0be409f411b835a01f412a871f028e09c40f981ed0082099c059811b0faa071466e82b522d60da40a0820f049e11a4269815c828307b40f981c91fb611ac2388cd708ba055a08dc11b0d0a23a208dc11b04e207cc0598223028109c6138827580fa1bf4811427182360c1c0a380b309e630443ea827104fe10d2138c14700fa13cc12a871f01660d4c65080248237) (ReplayFast.packedGroup 6 0x27540d6806b09be26f400989db032229b2009c0990026100c22289d8815b0b641fb810e811304e4004c1ad012a002409880230412096c7d5826b063618243434009826e02540678209238a485c0048177106607ac366825704ba022204ac0ad012a0fb205ac3d706e102760948049039e44d204ac0cf012a411c094932f1712402401681ad022e02e404e80b5055e192c05b40b98c9222ba04ac02d019e40249979047025215dc0d680b50f6602e44578fb70816011c10188e71fa2025410e40b9835a0274473804704d605bc09a9156816b00b4067811720124cbc8238129027602d4482840f080a1bdc1bc40b5a0124cbc82381290ae215dc0d68259013a09ac05a831914d6052205bc117259e075c21f82ae816b02b41f68129201215c464f851f163102b62678020813f283c4e48a2f09f2280a04ec4a3025102368c48d411a26085469f40819b1e3a4c11d8f3a80df023497240638ac6067202fc36102f900ae0018039004604e4189802c803f05340a880bb18e1003e1bf81e28013095c09440038006002406e80f300de281a001c009001e077c00f81850d82017c26f81290056366c00190bd00ba2e3c5374049925604a2015c4d700bd007e02080098012007c0cf86c102c2017c26f8005039206b426280ad256e029c1fb80b50185007e360800902c2037c02f80dd099a4ce40d38179041a1b8c0378083003207441fa818902d9002602f80090806024c26b81ad00550026004805f01ba007c07d8ba3099e282c5f28ba6803f0024222809f003e017c26f80490dca03742678005002602740ca83ed0ac6214a00fc009088a027c02486e500be0f1c5b180810aba1e9c03190b9099e004c366809d003e1ea2040c00916c604a40d6805f07ea31dc02d850d0aa6128c4608c4e8013002400780d50139003e267805e8013003c0e88009088a2e92007c477035a017c26f80490cfe003c53984c5016e03645b086410cae03741e488ff11f603ec2b180490dca017c3f087dd0f0e20d442181470172198c31585d30baa189c28087490fb21e7c26b886d093e0efc1a5808100de362205bc05f035a43cc7ed83d9015a118406480bd10f1003e2eb80490cfe128406e8563035a017c26f86e5088a047405b8113098a003c08d85ad0b56039c3f187870fbe1edc0a380bf21e60f1c07e863b0c7a1d243f9879f0eca4adc1fb91b7086647ec06b825309ae0efc77c40fd8bae142c0df84190865039e02f84df016e01240d680d98832431a007c67f104220743c3800f152e036405f404981ba017c3608049099e2eda024c6c101ce024c02440f58aee058c0ac90ec8093058402484451751039e508804917ca2eba06ecabf02862af206dc8af0251033e1728fab0045031609c8022815706d401140a385d2008a016c2d105d6008a009c06b099e42ec009912501e9004e06280a32182004c01680ab03ba4352009d0c101561b0407a801301b6132c88e80a3019e435407f878900d645ac3b484030492444407e40cf8d8203d486080ab0026028c86a812301b6176406780c509a201aa009c0130d8203d2009c06b218202ac266911d014643542669339018a048c85e80fd0bae4474067801301fd033e3c481230dca0e3431f80ce81a3039c05d87ae8047068c01180d101ba0592068c6c1030643040e5837d0dce4ccc06840dda182072c360818301ba03440f3878d0f9e040c0af84cd2672212c85c920703a21b2c0e281af24e212f2081c78b102e1e443c3874106fa1b9c26281712206431c0cb85a9024d037601181bc81b3113c7ed40d18046037205cc641064a158c3334083807e034a01bc0d3007e0102011c083006e212c82380230215020e01b884b099e036201bd047017200dc0838657020604bc16f40378172036405c86c10222195c85d81d109ae042c09784df006e13bc27880d10d9a071c04140b9817206dc0a2813f0347411c08541458172068c20184d7005200ae01583b08173111459e84d7034611145a48b3d0cae447408589ed0172126c0a280b50a2d068e360844503722d3c59e90470216137c52981a303a22d2a0d1c029034506e604981b7966a100c59b81b72176042a0dbc6c100ba2cd401490c1149e068e1dc8191824e0b6209fc023088a2cd459e809318de2cd4011884b0d822d1c860801507360d4c2228b3d01262cfc86a878d106a18fc3c4802907163dd42fe85f90b39008e860839b088a1b0409f93390986133c0358b47167a0054011809321aa2cfc3c881450e8206e422184cb168104fe2678b3481ab11145d3403f80d2035401f8c8b0f421d6c040813f19ea0b44514403f80d20354040813f007e06b473b852f078a1e5c380818f032236bc46091ed00b6391473583eb079a403c010891708ee10741b99339041106460d680811cee01a406a813f1cf209dc733408180d203540d680810a5e068c1df879d0f3620043f58feb032239e42968e66834701a406a81ad19161e743f5819100d2462406a4191857208040f2818704161324169408180d203540d68e7719161e843ad8f5526ce01140408f2d0346115c6e9414380f60262084c48d03e5017602e8a1881e309b4094405d80ba088c02e8313075901760788031208e2e540c887890ef61e343af822715b2086c2228bc900ba2f641a58be50d1e2f3c10990a302520a1c075891917a6))) (q (q (ReplayFast.packedGroup 6 0x1c607c807b187601cc1168bde8083004c03a801d0012008c020802700b20e1411883930a9a154413f807080eb0074067805580ea0ae48c4800904d60004630801300f601cc28d87570eaa2f7c400857e8083008c02081c300a9016e020800907e9010600e80cf00ee032c13280a7003a0c4c02082b900b601b41a18005000600c48c4805d25a61e443a082e9024a022c1be81f70111022e004803b1ec607dc2de8198811300740048d5f1b1a355c1168d8e80b701dc02090470572462400981df013a032c00e81290696022c110817f01660dda020c07700b6411c03680230626032c13280a7003a002400180310302466401d87910e820e1402084b303ee493462f405b8046077c02d407780ee020600e80ce80ef00241358075057200048c4807700da0174009807302ba01ea03bc2b9231200040ef808b002501d600e80090046411c013846300b2036c96882310a99015600e839d18ea2dc402a405b803a009c231809d25a1015600e80090335009e00e82dd004d014e10f83a6809303dc01d4029866a0cdc04f401d803a008c024805b002600a40ef820900a609ec082802d01120c8408a80ae80a7014c0094029803a012402d904700a6015402d801d005222bc01681170c1249ba029c01d009200a4011807700a6045c04c4053801201d402982e110b501de004823505ba01da02ac41101c212040b58216803b012402a8009003a077c040902d07d9020615c805505c6004c8c48081001201f448684dd0eae20043a88fc700b609b40398bdf00f6214427f8611014a425c1a7825704a203e2052c0091b0a08c476a401d8012012402a807d121a0ae417184dd0eae2004009805b0cae19ac00e857123120294140834102d60aaa052c00900e62f7c211807a803b0154040804905c6016c05282810aa24d5c18c801d08710296024820f00aa020403e82e300b6314c1538257050e024e1359153053e190c43681c702564cec49783e28103002402a807d121a0ae417184dd0eaa3fac3ab880100260bf48c4807317be14b403d4069804a3fbc14f405580b6004c004828900920ae402a8069035a0254486884501a600cc10887570eaa20047f58a2918164624296808080d3015402d80090512000c02482b903be059c036932f092e2e245ae805d01a607dc1be8a2880ab016c009828900920bac15c82a1012602540448069001e0152034c003001201a2049c0490a3e077a034c069047607845144069807612bc069404980d2012402d82890126004a04ec0090349024e0118009068a0bf442e92e480d3004c034804900b60a241a58cbb249e020e14482e319ba11c492e909716b644d404e8467039a40b499d406980920ae417e91890115012602d82890092008c00180090ce600e4069801304820b74058405b80d2016c03e8093022e020c04cc0e9096609aa041c06900b604a428980230132020a045c0a50462022a052c00910210266004885d0025024e02d81290a2601a4011800900ea17ac02992d1245a216a041c00925ca004a034c05b00fa0ae4171812907360cf428980130012243426e87570f0646245ef807300f61a7c034838280f700246c682311db501ce0048a6280d30d3c629405f8aae091c17a405b875a04a202ad18900a9012600993670091015e1048095041d01560048c092076250a024c00900bd010617088248013002400940258006005609081ed088a02d2004c00905724624012816900b601142cb8009057201040d68489002a01a402a80491d963d8c9848f57045e429c0418021006e1d4408481fb0e0233c425a4055804a05a402d8597001201040d6801500d237ac6e08021045e10a401b846905c6047a024c0e5010600940b480550b2e0104034827d0512000c00c8049006e075404a8089054a0dbc06640258012010400a82eb00e6002401282b9008206b400a80571d963d8c98480531bae3d747b290a700420fa42008751084a3d5c7ad8701079a09ac21583fa80af005402081ad00120ae4012807b05d600641cd8b1716ea2434174818f197a1d5c3aa88010f063fac02b8209056e0d3c1c18381014a14b40c6877e80af243465e87570f063e64284838700ad01ee2ae8e2f2612160c70180570cb21a7c589882a80e700040574025a6ce002600a8023001200942f5400980460054004802500e90146020835d06b60cbc0ec81db04fa03b40394025808206b40c788a100a2070a004c023040a081c02081ad031e122400a807b0b2e22840f283c50f421c940048019004a01469298020804b061c102802500a208cc52c916d1d5a3b342d282ac8013002411b407b804601a402982d500f5020e02080af002b0054034807b80822e0c041405783163e5a00ac31323da005411e8025059e46240ea40438626000c09481f1066e0cd418e86d9201215144fd40158626008402180150626032c0d99188802b010404a826f004208bc021818f118247b402b8edb263a3b7432e8ecb0d3e02cc18280c10812074a009d0470026454c00984cf0d822b940018013025200540c98fc907ee4ce416c84cb15bd004e00980ef0026050c08040138026136c867801380f62b3403d8193000602a4009809315ba04a49a3822a80f701ec0a18a3680f7026436080ad00f60172056c4d7000602640a18445159e100c0568ad28027411c36089e10006) (ReplayFast.packedGroup 6 0x19a406d8551228e019431b8c79025500168238005001200fc011802107d206b404d800b008a033c08b859702d2004c01e83db014a010a005c86d00410026004800b002100260078023000a02540d680090006004c0158845019a0cd42188337016a41f2007c0110046001404a81ad001e000c00980cf01860a5c3048009108a02d4014400981061dcc0044011800a00b2005c0050046033c04a81ad0006009c02b807300ee020c04e837b0ee6016c7d7858d00e1002603b807300be1a7c00e4005a08e006401181ad0016001455484ad01b603a403d80090cd203143e3813703dd0026002814b00150016011800b000a19a40048011002e011c06587c6803700d400d4017802200240118005044a195c001800b062606b4135802f017603a4048803b009e01440248061029e371402a801706824c840fc804d0f22184c02c86790f2e1e1c31781fd021a1a7415e808f095100460048005001606b406d800d899e02e2004c023000a089432b800300160224004800d04ca02bc249801500760144024921100a9003600280130046089432b81ad04d6016c08481630c1e00340f0808d00e9003601d805125de0122004c08707f1001622d80f1000a002c1a58011011206b40458079014a002413280b3004a027c01d804902ea00d401c40098016008c002834b002206b4135807b01120d2c48c8003024a157403c80ab02ea07bc033859507b60034035803b00120212002c02300060c4c2ae8213001e00140098053262e01ba005c02300160e1422d866b014d002e02080230016028c063834b0412025c00f830101a206b423a84d5086e028403d826a8017008c034866b00160e14053c0230aee497406480b702d60302034c45b0017002c020c0230146021c2bb85710cd206b42388007015a49840b581f501a5002e1a5802301460c0417f8097014e0824360806910da002c0354023a08e008c0d680010ce5008e0d68040802303940088022800f001c01140d381ea0392068c02301a20392065c2b90279032615c92a0818722bc07240c18572095205fc28701c902f629a80228177039415c824c81730ae40d440b782b2039205ac909004502c60bd8022815f03ac07240ad8d6a008a004c00917d902a615c8330814f492c01140a581c6039204fd10101c9027615c91c4813744f40724099909a039204bc2a30045024613e80e4811704cc011408985c6008a043c33f0045020e0048e688103002473a407b84b2039203cc13b004501de0048e6680eb002469b4073801239da038c0091ca501be004824280c30024723405f801239e202dc25701c901660048e8080ab002472e405180123a2a027c0091d1101260048e7a80830004001812900260fd401f802b019a00f413d8257046e0dbc152403d831e004c09480af073e47b44608283008500e604d801a8067000c1948012804f00e40014001804e2e045c38001004e00cc270805d00060dec50282608067002401e806d006500f622d80008067009c01880010572134c0488e88804f0fd400082b90732009c0c78cd9075200cc12281a108e900ce4628c7103560eac1d4828904d6476c03c402787ea000415c820107ea01841fa839907560ea4000826b05720e14274830125420bfc028401b80123a2472a81e91cfd004615082570362073442640018002004a005c00900923a0a000c001001641cc14483ab0022070c0118b1720e6063c24482e90a760bd402f835d07460faa008c001001641cc030826a80170064000400798a60ba2000c0090046002c171800704ca00046ce836b047201bc027861309323562006c12106ee07b422280670169001e004802300160b8c0038d9d25ca147411c822d009d001e82380090016008c1358aa905c604a4003865700da32ec423800d1cf600ec28c8e8a801b002400840078016008c135804715520b8c1a5801b05da0b3400380b30019001e00487ed1cf63a2c0038e5c80170024011800b04ca00046ce8da100de013c6ac801d913a15a2008c1e102a607b2006c00903c2070469e400b801a002c01d400d804600f417490470252003417e821911ea32ec041400d80123564978806f255e1472005c00900460ba469f8d3d1a7634846a08d2f0cb21a7c2c6854909f6157c413882d105e3f1c17387330f0a34e4005826d02520e6c19e81570705002e2c680e504a609447e28289001a04b40014009801201f400e81408013020400880230026010402a82650016009c1a1806d067e00740ff800902564d5c1f883ff0139002e02a82650022004c0058027803a00248c48070804b04a40758024801701540088023003a07fc109805504ca004401180130626010400e812b02aa000c094800b04da157400782e9121a087c023804b02b6001416680870d8e462401981e11ec6084477882c10819002e008805500260274020812b04ca008c00e82e9008e056c16680b3012e462446e81c10512002a00dd2ff025100460098041003a002415c805b035209ac0398109004e0164118854d04f644a42a885b701b609fc30a801100360ea48a0839680e7009c04e405b803a20e2020c01d019e133c18980750192032c05e8265003a004c02082b92312016c2ae82e9121a01cc109800f00ee0a24001821f0696001417682210d8e05fc43c803303c2046414e4077876604a2039c01d0012)) (q (ReplayFast.packedGroup 3 0x4c0028001000e00241d6894a801300c40ef8013006e018c0404007a08e01b4000800500060174003803700ee0df48a981f6800f001405e8b5c8003002c003807d000200140ef800d0011002e03e8001000a077c82380070f8e083c1c282fd08e2337403f805b0015001e00380c5000e0024132807d000200140ef8087041e3ed40369047003200440078643038a0262008c1730095003e07880030376005401d801b0091002603e8001000a077c036866b041e09ac048805b06821b144f2400780fa000400281df0cd6425403e8001014600140ef8087041e0024003805b0162002e05f8092801301f4000904703be) (ReplayFast.packedGroup 1 0x1000a001c00180a90011000e823800700020014001803300da01dc1bd805c800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25700 : (runProg 6 (evenMask 217) (s25700,get4 s25700 0) p25700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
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
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h76 h82 h84 h86 h88 h94 h98 h104 h106 h108 h112 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25700 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3791,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4993 u38 38) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1896 u38 38),Z5837,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2881 u24 24),(R Z7057 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4087 u38 38) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R Z5157 u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2204,(R Z6223 u82 82),Z2204,Z2204⟩,⟨(R u63 Z3128 63),(R (R Z7242 u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4524,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1371,Z5429,Z1371,Z1371⟩,⟨(R u49 Z2524 49),(R Z6671 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,Z7576,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z659 79),(R Z4778 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1521 u22 22),(R Z5678 u38 38),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2698 u84 84),(R (R Z6838 u94 94) u122 122),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3595,(R (R Z7732 u94 94) u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R (R Z5026 u38 38) u76 76),Z960,Z960⟩,⟨(R (R Z1971 u98 98) u104 104),Z6015,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z7118 u94 94) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4184,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1262,(R (R Z5225 u36 36) u84 84),Z1262,Z1262⟩,⟨Z2295,Z6338,Z2295,Z2295⟩,⟨Z3196,(R (R (R Z7286 u82 82) u108 108) u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),(R Z4584 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R Z5522 u36 36),Z1401,Z1401⟩,⟨(R u113 Z2540 113),(R Z6731 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3376,(R (R Z7633 u94 94) u98 98),Z3376,Z3376⟩⟩,⟨⟨Z706,(R Z4850 u38 38),Z706,Z706⟩,⟨(R Z1628 u24 24),(R Z5724 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2743 113),(R Z6884 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,(R Z7843 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,(R Z5071 u84 84),Z990,Z990⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6102 u82 82),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u63 Z3025 63),(R Z7173 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4334 u38 38),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1292,(R Z5260 u84 84),Z1292,Z1292⟩,⟨(R Z2347 u111 111),(R (R Z6515 u94 94) u108 108),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3239 63),(R Z7338 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4682,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1427,(R Z5554 u38 38),Z1427,Z1427⟩,⟨(R u49 Z2597 49),(R (R Z6763 u82 82) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,Z7664,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z739 15),(R Z4909 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5759 u36 36) u38 38),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2790,(R Z6922 u98 98),Z2790,Z2790⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1059 86),Z5127,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2113 106),(R Z6182 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3092,(R (R Z7222 u82 82) u108 108),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z335 79),Z4466,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1308,(R (R Z5282 u38 38) u84 84),Z1308,Z1308⟩,⟨(R u112 Z2390 112),(R Z6559 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3264,Z7395,Z3264,Z3264⟩⟩,⟨⟨Z581,(R Z4745 u76 76),Z581,Z581⟩,⟨Z1493,Z5600,Z1493,Z1493⟩,⟨Z2660,(R Z6813 u108 108),Z2660,Z2660⟩,⟨Z3515,(R (R Z7694 u94 94) u98 98),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4936 u76 76) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,(R Z5802 u38 38),Z1813,Z1813⟩,⟨(R u63 Z2826 63),(R (R Z6991 u94 94) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z885 u22 22),(R (R Z5003 u38 38) u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1905,(R Z5915 u98 98),Z1905,Z1905⟩,⟨(R u88 Z2900 88),(R Z7081 u122 122),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4118 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5163 u38 38),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2214,(R (R Z6231 u82 82) u122 122),Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4544,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,(R Z5455 u38 38),Z1388,Z1388⟩,⟨(R u113 Z2528 113),Z6691,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,(R (R Z7587 u94 94) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z676,(R Z4783 u84 84),Z676,Z676⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨(R u49 Z2705 49),(R Z6844 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3614,(R Z7745 u98 98),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z5031 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6023,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2972,(R Z7125 u94 94),Z2972,Z2972⟩⟩,⟨⟨Z258,(R Z4206 u84 84),Z258,Z258⟩,⟨Z1268,(R Z5235 u84 84),Z1268,Z1268⟩,⟨Z2319,Z6414,Z2319,Z2319⟩,⟨Z3200,(R (R Z7292 u82 82) u122 122),Z3200,Z3200⟩⟩,⟨⟨Z471,(R Z4592 u38 38),Z471,Z471⟩,⟨Z1405,(R Z5533 u38 38),Z1405,Z1405⟩,⟨(R u49 Z2544 49),(R Z6738 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R Z7639 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z715,Z4856,Z715,Z715⟩,⟨(R u88 Z1649 88),Z5731,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2753,(R Z6896 u108 108),Z2753,Z2753⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3879,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1023,Z5102,Z1023,Z1023⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z6126 u94 94),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3050 127),(R (R Z7178 u82 82) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z292 86),Z4358,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1296,(R Z5266 u84 84),Z1296,Z1296⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R Z6530 u94 94) u122 122),(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3247 63),(R Z7342 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4706,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1443 u76 76),Z5560,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2619,(R Z6769 u98 98),Z2619,Z2619⟩,⟨Z3463,(R (R Z7681 u108 108) u122 122),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z744 79),(R Z4919 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),(R Z5767 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u86 Z2797 86),(R Z6970 u122 122),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3704⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5135,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2169 106),(R (R Z6194 u82 82) u98 98),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3106,(R (R Z7228 u82 82) u98 98),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z344 79),Z4482,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5287 u84 84),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6567 u98 98) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R Z7424 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z590,(R Z4750 u76 76),Z590,Z590⟩,⟨(R Z1497 u94 94),(R Z5614 u36 36),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2670 u36 36),(R Z6824 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3536,(R Z7702 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4969 u36 36) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1854,(R Z5808 u38 38),Z1854,Z1854⟩,⟨(R u127 Z2841 127),(R (R Z6996 u98 98) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z889 u22 22),(R Z5011 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1918,Z5970,Z1918,Z1918⟩,⟨(R u49 Z2920 49),Z7101,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4142,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5171,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6250 u94 94),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3165 127),(R (R Z7255 u82 82) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z429,(R (R Z4555 u36 36) u38 38),Z429,Z429⟩,⟨Z1393,(R Z5480 u38 38),Z1393,Z1393⟩,⟨(R u113 Z2532 113),Z6713,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R Z7604 u122 122),Z3328,Z3328⟩⟩,⟨⟨Z692,Z4821,Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5714 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2718 49),(R Z6851 u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3618,(R (R Z7760 u98 98) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5059 u84 84),Z973,Z973⟩,⟨(R u40 Z1983 40),(R Z6035 u82 82),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z2988 u42 42),(R Z7135 u98 98),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4222 u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1283,(R Z5245 u84 84),Z1283,Z1283⟩,⟨Z2328,(R Z6450 u94 94),Z2328,Z2328⟩,⟨(R (R Z3225 u94 94) u122 122),Z7304,(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4610 u38 38),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1409,Z5540,Z1409,Z1409⟩,⟨(R u49 Z2548 49),(R Z6751 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R Z7644 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R Z723 u94 94),(R Z4865 u36 36),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5744,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6906 u82 82) u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1045 u22 22),(R Z5106 u38 38),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2096,Z6159,Z2096,Z2096⟩,⟨(R u127 Z3061 127),(R (R Z7187 u82 82) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4378,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1300,(R (R Z5271 u36 36) u84 84),Z1300,Z1300⟩,⟨(R u106 Z2379 106),(R Z6538 u98 98),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3252 127),(R Z7350 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4733 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z5574,Z1452,Z1452⟩,⟨(R u113 Z2624 113),(R Z6778 u122 122),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,Z7685,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4925 u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,(R Z5780 u36 36),Z1796,Z1796⟩,⟨Z2806,Z6979,Z2806,Z2806⟩,Z3722⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4046,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1142,(R Z5139 u38 38),Z1142,Z1142⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R Z6203 u82 82),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7233 u82 82) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u40 Z357 40),Z4506,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1349,(R Z5300 u84 84),Z1349,Z1349⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),Z6591,(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,⟨(R u127 Z3292 127),(R (R Z7434 u94 94) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4757,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R Z5653 u36 36),Z1504,Z1504⟩,⟨Z2681,(R Z6828 u122 122),Z2681,Z2681⟩,⟨Z3557,(R Z7720 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4977 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5816 u38 38),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u127 Z2850 127),(R Z7040 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R (R Z5020 u36 36) u76 76),Z924,Z924⟩,⟨Z1923,(R Z5991 u98 98),Z1923,Z1923⟩,⟨Z2935,(R Z7108 u98 98),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z226 65),(R Z4154 u38 38),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1256,(R (R Z5212 u36 36) u84 84),Z1256,Z1256⟩,⟨(R Z2241 u111 111),(R Z6291 u122 122),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3182,(R Z7269 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z441 65),(R Z4570 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1397,(R Z5512 u38 38),Z1397,Z1397⟩,⟨(R u113 Z2536 113),(R Z6720 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3365,(R Z7624 u108 108),Z3365,Z3365⟩⟩,⟨⟨Z696,Z4827,Z696,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5719 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2732 113),(R (R Z6877 u108 108) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3633,(R (R Z7767 u98 98) u122 122),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R (R Z5064 u38 38) u84 84),Z980,Z980⟩,⟨Z2022,(R Z6083 u108 108),Z2022,Z2022⟩,⟨Z3018,(R Z7163 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z277,Z4314,Z277,Z277⟩,⟨Z1288,(R Z5255 u84 84),Z1288,Z1288⟩,⟨Z2339,(R Z6490 u122 122),Z2339,Z2339⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z7331 u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4620 u38 38),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1413,(R Z5548 u36 36),Z1413,Z1413⟩,⟨(R u113 Z2568 113),(R Z6758 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3434,(R Z7650 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z732 15),(R Z4874 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5753 u36 36) u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2781,(R (R Z6912 u82 82) u108 108),Z2781,Z2781⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3907 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),Z5114,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2107 u42 42),(R Z6166 u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3085,(R Z7199 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z320 15),Z4426,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1304,(R (R Z5276 u36 36) u84 84),Z1304,Z1304⟩,⟨(R u112 (R u106 Z2386 106) 112),(R (R Z6550 u98 98) u108 108),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨(R u127 Z3257 127),(R Z7359 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,(R Z4739 u76 76),Z567,Z567⟩,⟨Z1473,Z5585,Z1473,Z1473⟩,⟨(R u113 Z2635 113),Z6790,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R (R Z7689 u94 94) u98 98),Z3495,Z3495⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4929 u76 76) u84 84),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1800,(R Z5788 u36 36),Z1800,Z1800⟩,⟨(R u63 Z2815 63),(R Z6983 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3729⟩⟩,⟨⟨⟨Z180,(R Z4078 u76 76),Z180,Z180⟩,⟨(R Z1154 u24 24),Z5147,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R (R Z6215 u82 82) u108 108),Z2191,Z2191⟩,⟨Z3124,(R (R Z7237 u82 82) u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z385 88),(R Z4520 u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1364,(R Z5305 u84 84),Z1364,Z1364⟩,⟨(R u49 Z2510 49),Z6623,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),(R Z7449 u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4772 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,Z5662,Z1512,Z1512⟩,⟨Z2690,(R (R Z6834 u94 94) u108 108),Z2690,Z2690⟩,⟨Z3575,(R Z7727 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4982 u38 38) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,Z5827,Z1886,Z1886⟩,⟨(R u40 Z2862 40),(R (R Z7048 u82 82) u108 108),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5000 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1899,Z5854,Z1899,Z1899⟩,⟨(R u88 Z2889 88),(R Z7058 u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4088 u38 38) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1165 88),(R Z5159 u38 38),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2209,(R Z6226 u82 82),Z2209,Z2209⟩,⟨(R u63 Z3140 63),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4530,Z406,Z406⟩,⟨Z1375,Z5430,Z1375,Z1375⟩,⟨(R u113 Z2525 113),(R Z6679 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,(R Z7577 u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z660 79),(R Z4779 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1522 u22 22),(R Z5679 u38 38),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2699 u84 84),(R Z6840 u98 98),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3602,(R Z7735 u98 98),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R (R Z5027 u38 38) u76 76),Z961,Z961⟩,⟨(R (R Z1972 u98 98) u104 104),Z6018,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u113 Z2958 113),(R Z7119 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4186,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1264,(R (R Z5226 u38 38) u84 84),Z1264,Z1264⟩,⟨Z2300,Z6343,Z2300,Z2300⟩,⟨Z3197,(R (R Z7289 u82 82) u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R Z4586 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1402,Z5530,Z1402,Z1402⟩,⟨Z2541,Z6735,Z2541,Z2541⟩,⟨Z3378,(R Z7634 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z708,Z4851,Z708,Z708⟩,⟨Z1629,Z5726,Z1629,Z1629⟩,⟨(R u113 Z2744 113),Z6889,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,(R (R Z7845 u108 108) u122 122),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z992 u24 24),(R Z5072 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2029 u111 111),(R Z6103 u82 82),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3037 63),(R Z7175 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z288,(R Z4336 u38 38),Z288,Z288⟩,⟨Z1293,(R Z5262 u84 84),Z1293,Z1293⟩,⟨Z2348,(R Z6519 u94 94),Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z7339,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4690,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1433,(R Z5556 u38 38),Z1433,Z1433⟩,⟨(R u49 Z2598 49),Z6764,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R Z7678 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),(R Z4910 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5760 u36 36) u38 38),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u86 Z2792 86),Z6929,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4005,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,(R Z5128 u36 36),Z1075,Z1075⟩,⟨(R u106 Z2115 106),(R Z6186 u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3093,(R Z7224 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z340 79),Z4470,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1317,(R (R Z5283 u38 38) u84 84),Z1317,Z1317⟩,⟨(R u106 Z2391 106),(R Z6562 u98 98),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3265 63),(R Z7396 u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z585,(R Z4746 u76 76),Z585,Z585⟩,⟨(R Z1494 u94 94),Z5606,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2665,(R Z6817 u122 122),Z2665,Z2665⟩,⟨Z3517,(R (R Z7695 u94 94) u98 98),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4957 u38 38) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,(R Z5804 u38 38),Z1814,Z1814⟩,⟨(R u127 Z2834 127),(R Z6992 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z886 u22 22),(R Z5004 u76 76),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1906,Z5959,Z1906,Z1906⟩,⟨(R u88 Z2903 88),(R Z7096 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4120 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5164 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2229,Z6234,Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R (R Z7247 u82 82) u94 94) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4546,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1389,(R (R Z5464 u36 36) u38 38),Z1389,Z1389⟩,⟨(R u113 Z2529 113),Z6695,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,(R Z7594 u98 98),Z3325,Z3325⟩⟩,⟨⟨Z685,Z4815,Z685,Z685⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5708 u36 36) u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6845 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,(R (R Z7754 u98 98) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R Z5034 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R Z6026 u122 122),Z1977,Z1977⟩,⟨Z2976,(R Z7126 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R Z268 u22 22),(R Z4210 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1273,(R Z5236 u84 84),Z1273,Z1273⟩,⟨Z2321,Z6438,Z2321,Z2321⟩,⟨Z3201,Z7295,Z3201,Z3201⟩⟩,⟨⟨(R Z483 u42 42),(R Z4598 u38 38),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1406,Z5534,Z1406,Z1406⟩,⟨(R u49 Z2545 49),(R Z6747 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R Z7640 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z718 u94 94),Z4857,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u88 Z1650 88),Z5738,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2755,(R Z6900 u122 122),Z2755,Z2755⟩,Z3661⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z1037,Z5103,Z1037,Z1037⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z6127 u94 94),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3051 127),(R (R Z7183 u82 82) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z293 86),Z4362,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1297,(R Z5267 u84 84),Z1297,Z1297⟩,⟨(R u112 (R u106 Z2375 106) 112),(R (R Z6531 u94 94) u122 122),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R u127 Z3248 127),(R (R Z7343 u94 94) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4726,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5561,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2621 113),(R Z6774 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3464,Z7682,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z745 79),(R Z4920 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),(R Z5774 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2798 86),(R Z6971 u94 94),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3716⟩⟩,⟨⟨⟨Z147,(R Z4012 u36 36),Z147,Z147⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5136,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R Z6195 u82 82) u98 98),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,⟨Z3115,(R Z7229 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z346 79),Z4492,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z5290 u84 84),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6579,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7429 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,(R Z4751 u84 84),Z618,Z618⟩,⟨Z1499,(R Z5616 u36 36),Z1499,Z1499⟩,⟨(R Z2671 u36 36),Z6825,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3539,(R (R Z7707 u94 94) u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4970 u38 38) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5810 u38 38),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2846 127),(R Z6998 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R (R Z5012 u36 36) u38 38) u76 76),Z917,Z917⟩,⟨Z1919,Z5978,Z1919,Z1919⟩,⟨(R u49 Z2921 49),Z7104,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z218,Z4146,Z218,Z218⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5178,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6254 u98 98),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3166 127),(R (R (R Z7256 u82 82) u98 98) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4556 u36 36) u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5509,Z1394,Z1394⟩,⟨(R u113 Z2533 113),(R Z6714 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z7611 u122 122),Z3352,Z3352⟩⟩,⟨⟨Z693,Z4823,Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5715 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6858 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,(R (R Z7761 u98 98) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R Z5061 u84 84),Z974,Z974⟩,⟨Z2003,Z6054,Z2003,Z2003⟩,⟨(R Z2989 u42 42),(R (R Z7136 u98 98) u122 122),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4234 u84 84),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1285,(R Z5247 u84 84),Z1285,Z1285⟩,⟨Z2329,(R Z6454 u98 98),Z2329,Z2329⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7321 u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4612 u38 38),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1410,Z5541,Z1410,Z1410⟩,⟨(R u49 Z2549 49),(R Z6752 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7646 u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z726 15),(R Z4866 u36 36),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5750,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6907 u82 82) u98 98),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1046 u22 22),Z5107,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2102,Z6162,Z2102,Z2102⟩,⟨(R u127 Z3062 127),(R Z7190 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4384 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1301,(R (R Z5272 u36 36) u84 84),Z1301,Z1301⟩,⟨(R u106 Z2380 106),(R Z6539 u98 98),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3253 127),(R (R Z7352 u94 94) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4734 u76 76) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,Z5578,Z1465,Z1465⟩,⟨(R u113 Z2632 113),Z6781,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R Z7686 u122 122),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4926 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,(R Z5782 u36 36),Z1797,Z1797⟩,⟨(R u63 Z2808 63),Z6980,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3724⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4050 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1150 u24 24),Z5140,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),(R Z6210 u82 82),(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7234 u82 82),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u40 Z366 40),Z4510,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1350,(R Z5301 u84 84),Z1350,Z1350⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6595,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7436 u94 94),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4758 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1506,(R Z5654 u38 38),Z1506,Z1506⟩,⟨Z2684,(R (R Z6829 u94 94) u98 98),Z2684,Z2684⟩,⟨Z3559,(R (R Z7724 u94 94) u108 108),Z3559,Z3559⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4978 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5823,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u127 Z2852 127),(R Z7041 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z925,(R (R Z5021 u38 38) u76 76),Z925,Z925⟩,⟨Z1958,Z5994,Z1958,Z1958⟩,⟨(R u113 Z2952 113),Z7115,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4155 u38 38),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1257,(R Z5222 u84 84),Z1257,Z1257⟩,⟨Z2252,Z6302,Z2252,Z2252⟩,⟨Z3190,(R Z7280 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z446 65),(R Z4572 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,Z5519,Z1398,Z1398⟩,⟨(R u113 Z2537 113),(R Z6721 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,(R (R Z7626 u108 108) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z697,Z4838,Z697,Z697⟩,⟨Z1606,(R Z5720 u38 38),Z1606,Z1606⟩,⟨(R u113 Z2733 113),Z6878,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3635,(R (R Z7768 u98 98) u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,(R Z5065 u84 84),Z984,Z984⟩,⟨(R (R Z2024 u104 104) u111 111),Z6091,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3019 63),(R (R Z7166 u108 108) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4318,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1289,(R Z5257 u84 84),Z1289,Z1289⟩,⟨(R Z2343 u111 111),(R (R Z6494 u94 94) u98 98),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3235 63),(R Z7332 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4638,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1414,(R Z5550 u36 36),Z1414,Z1414⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R Z6759 u82 82) u108 108),(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,⟨Z3437,(R (R Z7651 u98 98) u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z734 15),Z4903,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5755 u36 36) u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2783 86),(R Z6914 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3934 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),Z5116,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2108 u42 42),(R Z6167 u122 122),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3086,(R Z7215 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z328 79),(R Z4436 u38 38),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1305,(R (R Z5277 u38 38) u84 84),Z1305,Z1305⟩,⟨(R u112 (R u106 Z2387 106) 112),(R (R Z6551 u98 98) u108 108),(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,⟨(R u127 Z3259 127),(R Z7360 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z574,(R Z4740 u76 76),Z574,Z574⟩,⟨Z1490,Z5586,Z1490,Z1490⟩,⟨(R u113 Z2636 113),Z6806,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R (R Z7691 u94 94) u98 98),Z3496,Z3496⟩⟩,⟨⟨Z758,(R (R Z4932 u76 76) u84 84),Z758,Z758⟩,⟨Z1808,(R Z5790 u38 38),Z1808,Z1808⟩,⟨(R u63 Z2820 63),(R Z6984 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3730⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4084 u36 36) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R (R Z5148 u36 36) u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2192,(R Z6218 u82 82),Z2192,Z2192⟩,⟨(R u63 Z3125 63),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4521,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1366,(R Z5310 u84 84),Z1366,Z1366⟩,⟨(R u49 Z2511 49),(R Z6627 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7450 u98 98),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4773 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,(R Z5669 u36 36),Z1513,Z1513⟩,⟨(R Z2695 u84 84),(R Z6835 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3589,(R (R Z7729 u94 94) u122 122),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1892 u38 38),Z5829,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2865 40),(R Z7050 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z878,(R Z5001 u76 76),Z878,Z878⟩,⟨Z1900,Z5856,Z1900,Z1900⟩,⟨(R u88 Z2892 88),(R Z7067 u122 122),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4098 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1167,(R Z5160 u38 38),Z1167,Z1167⟩,⟨Z2210,(R Z6227 u82 82),Z2210,Z2210⟩,⟨(R u127 Z3151 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4534,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R Z5445 u38 38),Z1376,Z1376⟩,⟨(R u113 Z2526 113),(R Z6683 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,(R (R Z7578 u94 94) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z669,(R Z4781 u84 84),Z669,Z669⟩,⟨(R Z1525 u22 22),Z5686,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2700,(R Z6842 u98 98),Z2700,Z2700⟩,⟨Z3604,(R (R Z7736 u98 98) u108 108),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5028 u38 38) u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1973 u98 98) u104 104),Z6019,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2961 u122 122),(R Z7120 u94 94),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z244,Z4188,Z244,Z244⟩,⟨Z1265,(R Z5232 u84 84),Z1265,Z1265⟩,⟨Z2316,(R Z6406 u94 94),Z2316,Z2316⟩,⟨Z3198,(R Z7290 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z459,(R Z4588 u36 36),Z459,Z459⟩,⟨Z1403,Z5531,Z1403,Z1403⟩,⟨(R u49 Z2542 49),Z6736,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,(R Z7635 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z710,Z4853,Z710,Z710⟩,⟨(R Z1630 u24 24),Z5727,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6890 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3645,(R Z7850 u122 122),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z995 u24 24),Z5088,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z2040 40),Z6106,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3045 127),(R Z7176 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u86 Z289 86),Z4338,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1294,(R Z5263 u84 84),Z1294,Z1294⟩,⟨Z2358,(R Z6522 u94 94),Z2358,Z2358⟩,⟨(R u63 Z3242 63),Z7340,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4692,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5557 u38 38),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2609 49),Z6767,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R Z7679 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4911 u36 36) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5763 u36 36),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u86 Z2794 86),(R Z6960 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5129 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2121,(R (R Z6190 u82 82) u94 94),Z2121,Z2121⟩,⟨Z3094,(R (R Z7226 u82 82) u122 122),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z341 79),(R Z4476 u36 36),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R Z5284 u38 38) u84 84),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R u106 Z2392 106),(R Z6563 u98 98),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3266 63),(R Z7422 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z586,(R Z4748 u76 76),Z586,Z586⟩,⟨(R Z1495 u94 94),Z5607,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2668 u36 36),(R Z6818 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3521,(R (R (R Z7696 u94 94) u98 98) u122 122),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z764 15),(R Z4966 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,(R Z5805 u38 38),Z1815,Z1815⟩,⟨(R u127 Z2837 127),(R Z6993 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3811,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u22 22),(R Z5009 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1911,(R Z5962 u82 82),Z1911,Z1911⟩,⟨(R Z2906 u104 104),(R Z7097 u98 98),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4122 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5166,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2230,Z6242,Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R (R (R Z7252 u82 82) u98 98) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4550,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,(R Z5470 u36 36),Z1390,Z1390⟩,⟨(R u113 Z2530 113),Z6703,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R Z7595 u98 98),Z3326,Z3326⟩⟩,⟨⟨Z688,(R Z4817 u38 38),Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5709 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6846 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,(R Z7756 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z35,Z35⟩,⟨Z969,(R Z5054 u76 76),Z969,Z969⟩,⟨(R u40 Z1978 40),(R Z6027 u122 122),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2978,(R (R Z7127 u94 94) u122 122),Z2978,Z2978⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4216 u36 36) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1274,(R (R Z5237 u36 36) u84 84),Z1274,Z1274⟩,⟨Z2326,Z6442,Z2326,Z2326⟩,⟨Z3211,(R Z7296 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z484 u42 42),(R Z4600 u38 38),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1407,Z5536,Z1407,Z1407⟩,⟨(R u49 Z2546 49),(R Z6748 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3408,(R Z7641 u94 94),Z3408,Z3408⟩⟩,⟨⟨(R Z721 u94 94),Z4858,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1655 u94 94),Z5740,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2764,(R Z6901 u82 82),Z2764,Z2764⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,Z5104,Z1038,Z1038⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R Z6130 u98 98),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3056 127),(R Z7185 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z295,Z4366,Z295,Z295⟩,⟨Z1298,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1298,Z1298⟩,⟨(R u112 Z2376 112),(R Z6534 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u127 Z3249 127),(R Z7345 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4730,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5564,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2622 113),Z6776,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,Z7683,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4923 u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z5776 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2799 86),(R Z6972 u98 98),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3718⟩⟩,⟨⟨⟨Z153,(R Z4014 u38 38),Z153,Z153⟩,⟨Z1129,Z5137,Z1129,Z1129⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6198 u82 82),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7230 u82 82),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z349,Z4494,Z349,Z349⟩,⟨Z1341,(R Z5291 u84 84),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6587,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z7431,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4754,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1501,Z5630,Z1501,Z1501⟩,⟨Z2678,Z6826,Z2678,Z2678⟩,⟨Z3540,(R Z7708 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4971 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5814 u38 38),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2847 127),(R Z6999 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R (R Z5018 u36 36) u76 76),Z922,Z922⟩,⟨Z1920,(R Z5986 u94 94),Z1920,Z1920⟩,⟨(R u49 Z2927 49),(R Z7106 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4152 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5191,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R Z2238 u108 108) u111 111),Z6270,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3175,(R (R Z7260 u82 82) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z437 65),(R Z4560 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,Z5510,Z1395,Z1395⟩,⟨(R u113 Z2534 113),Z6715,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7622 u122 122),Z3357,Z3357⟩⟩,⟨⟨Z694,Z4824,Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5716 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),(R Z6869 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3620,(R (R (R Z7762 u98 98) u108 108) u122 122),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z978,(R Z5062 u84 84),Z978,Z978⟩,⟨Z2015,(R Z6062 u98 98),Z2015,Z2015⟩,⟨(R Z2990 u42 42),(R Z7144 u122 122),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4242 u84 84),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1286,(R (R Z5248 u36 36) u84 84),Z1286,Z1286⟩,⟨Z2330,Z6462,Z2330,Z2330⟩,⟨(R Z3227 u94 94),(R Z7322 u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z502,(R Z4616 u38 38),Z502,Z502⟩,⟨Z1411,(R (R Z5542 u36 36) u38 38),Z1411,Z1411⟩,⟨(R u49 Z2550 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R (R Z7647 u98 98) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z730 15),(R Z4867 u36 36),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5751,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6908 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),Z5112,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2104 u42 42),Z6163,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z7191 u82 82) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4400,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1302,(R (R Z5274 u36 36) u84 84),Z1302,Z1302⟩,⟨(R u106 Z2381 106),(R Z6546 u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3254 127),(R Z7356 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4736 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z5579,Z1470,Z1470⟩,⟨(R u113 Z2633 113),(R Z6782 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z7687 u122 122),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,(R Z5786 u36 36),Z1798,Z1798⟩,⟨(R u63 Z2811 63),(R Z6981 u122 122),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3726⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4052 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1151 u24 24),Z5145,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R Z6211 u82 82),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,⟨(R Z3122 u108 108),(R Z7235 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4516 u36 36),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1356,(R Z5302 u84 84),Z1356,Z1356⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6599 u122 122),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u127 Z3295 127),(R Z7441 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4759 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1507,Z5660,Z1507,Z1507⟩,⟨Z2685,(R Z6830 u94 94),Z2685,Z2685⟩,⟨Z3560,(R (R Z7725 u94 94) u108 108),Z3560,Z3560⟩⟩,⟨⟨Z811,(R Z4980 u76 76),Z811,Z811⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5825,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2855,(R (R Z7042 u82 82) u94 94),Z2855,Z2855⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R (R Z5023 u38 38) u76 76),Z934,Z934⟩,⟨Z1959,Z5998,Z1959,Z1959⟩,⟨(R u113 Z2953 113),Z7116,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4156 u38 38),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1259,(R Z5223 u84 84),Z1259,Z1259⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R Z6310 u98 98),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,⟨Z3194,(R (R Z7284 u82 82) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),(R Z4577 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1399,Z5520,Z1399,Z1399⟩,⟨(R u113 Z2538 113),(R Z6726 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3373,(R Z7631 u122 122),Z3373,Z3373⟩⟩,⟨⟨Z702,Z4848,Z702,Z702⟩,⟨Z1619,(R Z5722 u38 38),Z1619,Z1619⟩,⟨(R u113 Z2738 113),Z6881,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,(R (R Z7811 u108 108) u122 122),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z5067 u84 84),Z985,Z985⟩,⟨(R (R Z2025 u104 104) u111 111),Z6095,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3023 63),(R Z7171 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z283 86),Z4322,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1290,(R (R Z5258 u36 36) u84 84),Z1290,Z1290⟩,⟨(R Z2344 u111 111),(R (R Z6495 u94 94) u98 98),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3237 63),(R Z7333 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4646,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1421,(R Z5551 u38 38),Z1421,Z1421⟩,⟨Z2594,(R Z6761 u82 82),Z2594,Z2594⟩,⟨Z3451,(R Z7655 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4904 u76 76) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5756 u36 36) u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2788 86),Z6920,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),(R Z5118 u38 38),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2110 106),(R Z6170 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3087,(R (R Z7216 u82 82) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z331 79),Z4458,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1306,(R (R Z5279 u38 38) u84 84),Z1306,Z1306⟩,⟨(R u112 Z2388 112),(R Z6555 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u127 Z3261 127),(R (R Z7361 u98 98) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z579,(R (R Z4742 u38 38) u76 76),Z579,Z579⟩,⟨Z1491,(R Z5598 u36 36),Z1491,Z1491⟩,⟨Z2647,(R Z6807 u94 94),Z2647,Z2647⟩,⟨Z3506,(R (R (R Z7692 u94 94) u98 98) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4934 u76 76) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,(R Z5791 u38 38),Z1809,Z1809⟩,⟨(R u63 Z2821 63),(R (R Z6987 u94 94) u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3733⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4085 u38 38) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1159 88),(R Z5154 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2193,(R Z6219 u82 82),Z2193,Z2193⟩,⟨(R u63 Z3126 63),(R (R Z7239 u82 82) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4522,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1369,(R Z5311 u84 84),Z1369,Z1369⟩,⟨(R u49 Z2514 49),Z6663,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7567 u94 94),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4774 u36 36) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R Z5671 u36 36),Z1516,Z1516⟩,⟨(R Z2696 u84 84),(R Z6836 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3591,(R Z7730 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4990 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1893 u38 38),Z5830,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2871 40),(R (R Z7052 u82 82) u122 122),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3795,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R (R Z5002 u36 36) u76 76),Z879,Z879⟩,⟨Z1901,Z5872,Z1901,Z1901⟩,⟨(R u88 Z2898 88),(R Z7071 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z194,(R Z4100 u76 76),Z194,Z194⟩,⟨Z1181,(R Z5162 u38 38),Z1181,Z1181⟩,⟨Z2212,(R (R Z6230 u82 82) u122 122),Z2212,Z2212⟩,⟨(R u127 Z3152 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4542,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R Z5454 u36 36),Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R (R Z6687 u108 108) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3322,(R Z7585 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z671,(R Z4782 u84 84),Z671,Z671⟩,⟨(R Z1526 u22 22),Z5706,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2701 49),(R (R Z6843 u98 98) u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3613,(R (R Z7743 u98 98) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3842,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z965 u84 84),(R Z5030 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1974 u104 104),Z6022,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2966,(R (R Z7123 u94 94) u108 108),Z2966,Z2966⟩⟩,⟨⟨Z247,(R Z4194 u84 84),Z247,Z247⟩,⟨Z1267,(R Z5234 u84 84),Z1267,Z1267⟩,⟨Z2318,(R Z6410 u98 98),Z2318,Z2318⟩,⟨Z3199,(R (R Z7291 u82 82) u122 122),Z3199,Z3199⟩⟩,⟨⟨Z465,(R Z4590 u38 38),Z465,Z465⟩,⟨Z1404,(R Z5532 u36 36),Z1404,Z1404⟩,⟨(R u49 Z2543 49),(R Z6737 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,(R (R Z7638 u94 94) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z712,Z4854,Z712,Z712⟩,⟨(R Z1631 u24 24),Z5730,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2750,(R Z6891 u98 98),Z2750,Z2750⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z996 u24 24),(R Z5093 u38 38),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),Z6118,(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3049 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4350,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1295,(R Z5265 u84 84),Z1295,Z1295⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z6527 u94 94),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,⟨(R u63 Z3244 63),Z7341,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4698,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1442 u84 84),(R Z5558 u38 38),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2610 49),(R Z6768 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z7680 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4912 u38 38) u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5765 u36 36),Z1765,Z1765⟩,⟨(R u86 Z2795 86),(R Z6961 u98 98),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3703⟩⟩,⟨⟨⟨Z139,Z4007,Z139,Z139⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5130,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2135,(R (R Z6191 u82 82) u94 94),Z2135,Z2135⟩,⟨Z3096,(R (R Z7227 u82 82) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z343 79),(R Z4478 u38 38),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z5286 u84 84),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2394,(R (R Z6566 u98 98) u122 122),Z2394,Z2394⟩,⟨(R u63 Z3268 63),(R Z7423 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z588,(R Z4749 u76 76),Z588,Z588⟩,⟨(R Z1496 u94 94),(R (R Z5608 u36 36) u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2669,(R Z6819 u98 98),Z2669,Z2669⟩,⟨Z3524,(R (R Z7700 u94 94) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z766 15),(R Z4968 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R Z5806 u38 38),Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z6995 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,(R Z5010 u76 76),Z888,Z888⟩,⟨Z1912,(R Z5963 u82 82),Z1912,Z1912⟩,⟨Z2912,Z7098,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z4130,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5167,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2235,Z6246,Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R (R Z7254 u82 82) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4554 u36 36) u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R Z5472 u36 36),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z6707 u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R (R Z7596 u98 98) u122 122),Z3327,Z3327⟩⟩,⟨⟨Z691,Z4820,Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5712 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2713 49),(R (R Z6847 u98 98) u122 122),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3617,(R (R Z7759 u98 98) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z972,(R Z5056 u76 76),Z972,Z972⟩,⟨(R u40 Z1981 40),(R Z6034 u82 82),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R Z2986 u42 42),(R Z7134 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4218 u38 38) u84 84),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1282,(R (R Z5238 u38 38) u84 84),Z1282,Z1282⟩,⟨Z2327,(R Z6446 u122 122),Z2327,Z2327⟩,⟨Z3217,(R Z7297 u98 98),Z3217,Z3217⟩⟩,⟨⟨Z491,(R Z4604 u38 38),Z491,Z491⟩,⟨Z1408,Z5539,Z1408,Z1408⟩,⟨(R u49 Z2547 49),(R Z6749 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R (R Z7642 u94 94) u122 122),Z3412,Z3412⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4859 u36 36) u38 38),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1659,Z5742,Z1659,Z1659⟩,⟨(R Z2775 u22 22),(R Z6905 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1044 u22 22),(R Z5105 u36 36),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2083,(R Z6131 u98 98),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R Z7186 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,Z4374,Z300,Z300⟩,⟨Z1299,(R (R Z5269 u36 36) u84 84),Z1299,Z1299⟩,⟨(R u112 Z2378 112),(R Z6535 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3250 127),(R Z7349 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4732,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z5565,Z1447,Z1447⟩,⟨(R u113 Z2623 113),Z6777,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R Z7684 u122 122),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4924 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z5778 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2800,(R Z6977 u108 108),Z2800,Z2800⟩,Z3719⟩⟩,⟨⟨⟨Z158,(R Z4016 u38 38),Z158,Z158⟩,⟨Z1141,(R Z5138 u36 36),Z1141,Z1141⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),(R Z6202 u82 82),(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R Z3119 u122 122),(R Z7232 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z353,Z4502,Z353,Z353⟩,⟨Z1343,(R Z5298 u84 84),Z1343,Z1343⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),Z6590,(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,⟨(R u127 Z3291 127),Z7432,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4756,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z5652,Z1503,Z1503⟩,⟨Z2679,Z6827,Z2679,Z2679⟩,⟨Z3553,(R Z7709 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z792 79),(R Z4976 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5815 u38 38),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u127 Z2849 127),(R (R Z7000 u98 98) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z923,(R (R Z5019 u36 36) u76 76),Z923,Z923⟩,⟨Z1922,(R Z5990 u98 98),Z1922,Z1922⟩,⟨(R u49 Z2932 49),(R Z7107 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4153 u38 38),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6290 u122 122),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3177,(R (R Z7267 u82 82) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z440 65),(R Z4568 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1396,(R Z5511 u36 36),Z1396,Z1396⟩,⟨(R u113 Z2535 113),Z6719,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R Z7623 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z695,Z4825,Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5717 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6875 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3632,(R Z7766 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z979,(R (R Z5063 u36 36) u84 84),Z979,Z979⟩,⟨Z2019,(R Z6063 u98 98),Z2019,Z2019⟩,⟨(R Z2991 u42 42),(R Z7151 u122 122),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4250 u84 84),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1287,(R (R Z5249 u38 38) u84 84),Z1287,Z1287⟩,⟨Z2338,Z6482,Z2338,Z2338⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z7327 u108 108),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4618 u38 38),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1412,(R Z5546 u36 36),Z1412,Z1412⟩,⟨(R u49 Z2551 49),(R (R Z6754 u82 82) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,(R Z7649 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z731 15),(R Z4870 u38 38),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5752,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6911 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1051 86),Z5113,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2105 u42 42),(R Z6165 u122 122),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3071,(R (R Z7197 u82 82) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z315 15),Z4420,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1303,(R (R Z5275 u36 36) u84 84),Z1303,Z1303⟩,⟨(R u112 (R u106 Z2385 106) 112),(R Z6547 u98 98),(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u127 Z3256 127),(R (R Z7357 u98 98) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4737 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1471,Z5584,Z1471,Z1471⟩,⟨(R u113 Z2634 113),(R Z6783 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,(R (R Z7688 u94 94) u98 98),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,(R Z5787 u36 36),Z1799,Z1799⟩,⟨(R u63 Z2814 63),(R (R Z6982 u94 94) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3727⟩⟩,⟨⟨⟨Z174,(R Z4062 u76 76),Z174,Z174⟩,⟨(R Z1153 u24 24),Z5146,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R (R Z6214 u82 82) u108 108),Z2189,Z2189⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7236 u82 82),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4518 u38 38),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1363,(R Z5304 u84 84),Z1363,Z1363⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),Z6618,(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7448 u98 98) u108 108),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4767,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,Z5661,Z1510,Z1510⟩,⟨Z2687,(R Z6831 u94 94),Z2687,Z2687⟩,⟨Z3572,(R (R (R Z7726 u94 94) u108 108) u122 122),Z3572,Z3572⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4981 u36 36) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨Z2859,(R (R Z7043 u82 82) u98 98),Z2859,Z2859⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,(R (R Z5024 u38 38) u76 76),Z941,Z941⟩,⟨Z1960,Z6007,Z1960,Z1960⟩,⟨(R u113 Z2955 113),(R Z7117 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4168,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1260,(R Z5224 u84 84),Z1260,Z1260⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R Z6311 u98 98),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,⟨Z3195,(R (R Z7285 u82 82) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),(R Z4579 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z5521,Z1400,Z1400⟩,⟨(R u113 Z2539 113),Z6728,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3375,(R Z7632 u122 122),Z3375,Z3375⟩⟩,⟨⟨Z704,(R Z4849 u36 36),Z704,Z704⟩,⟨(R Z1627 u24 24),(R Z5723 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2739 113),(R Z6882 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,(R (R Z7836 u108 108) u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R Z5070 u84 84),Z986,Z986⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6099 u122 122),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u63 Z3024 63),(R Z7172 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4326,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1291,(R (R Z5259 u38 38) u84 84),Z1291,Z1291⟩,⟨(R Z2345 u111 111),(R (R Z6514 u94 94) u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3238 63),Z7335,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨Z1424,(R Z5553 u38 38),Z1424,Z1424⟩,⟨(R u49 Z2596 49),(R Z6762 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3452,(R Z7662 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z738 15),(R Z4907 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5758 u36 36) u38 38),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u86 Z2789 86),(R Z6921 u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3990,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),Z5126,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2112 106),(R Z6174 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3091,(R (R Z7217 u82 82) u98 98),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z334 79),Z4462,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1307,(R (R Z5280 u38 38) u84 84),Z1307,Z1307⟩,⟨(R u112 Z2389 112),(R Z6558 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7389 u108 108),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z580,(R Z4743 u76 76),Z580,Z580⟩,⟨Z1492,(R Z5599 u38 38),Z1492,Z1492⟩,⟨Z2654,(R Z6808 u98 98),Z2654,Z2654⟩,⟨Z3510,(R (R Z7693 u94 94) u98 98),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4935 u76 76) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,(R Z5794 u38 38),Z1812,Z1812⟩,⟨(R u63 Z2824 63),(R Z6989 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3735⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4086 u38 38) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1161 88),(R Z5156 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2197,(R Z6222 u82 82),Z2197,Z2197⟩,⟨(R u63 Z3127 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4523,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1370,(R Z5312 u84 84),Z1370,Z1370⟩,⟨(R u49 Z2518 49),Z6667,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3317,(R Z7568 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4775 u38 38) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,(R Z5677 u38 38),Z1519,Z1519⟩,⟨(R Z2697 u84 84),(R Z6837 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3593,(R (R Z7731 u94 94) u122 122),Z3593,Z3593⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4991 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1894 u38 38),Z5831,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2873 40),Z7056,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25700 ok25700)
