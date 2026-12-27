import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s35223 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 14495973412) (lf 57349)) (node (lf 990879889489084564) (lf 1080973874818842696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8560262138234951729288) (lf 927847081589604404) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584211023) (lf 1099000917913403462) (lf 7584211023) (lf 7584211023))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 7305712387385840779306) (lf 9740205138888510980100)) (node (lf 12282290311) (lf 819734300642934800) (lf 12282290311) (lf 12282290311)) (node (lf 51132995624981) (lf 963875879145603136) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 8560090965708674318344) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784716) (lf 783715955561054232) (lf 1062957271447273528) (lf 1224996691971784716)) (node (lf 8929061901273685835922) (lf 1116976278525083672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 860268902083624972) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 7305676342096147333132) (lf 2072701) (lf 2072701))) (node (node (lf 12282175639) (lf 107214866432052) (lf 1044953874094161990) (lf 12282175639)) (node (lf 1441187619047669792) (lf 900805693018800156) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047274567) (lf 14966636582) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 9002812830075578630164) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 3293509) (lf 990899676335603748) (lf 1204359)) (node (lf 1826977) (lf 131954482479188) (lf 1826977) (lf 1826977)) (node (lf 1941707) (lf 1080977167783411764) (lf 1941707) (lf 1941707)) (node (lf 70926084186217) (lf 1099008064269221996) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1812045835) (lf 3449251) (lf 7305793452179133595690) (lf 1812045835)) (node (lf 837765199679471754) (lf 7600923328666862616592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1540295949585891350) (lf 1080973869248577608) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16577880279) (lf 127552476479496) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 783715955829489692) (lf 108864805060676) (lf 1204243)) (node (lf 30239992635415) (lf 8855301930079440338968) (lf 30239992635415) (lf 30239992635415)) (node (lf 23623073824) (lf 122610043158540) (lf 23623073824) (lf 23623073824)) (node (lf 1153060609606975708) (lf 14496661516) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84122774184073) (lf 138551552344116) (lf 8560280157574954451026) (lf 84122774184073)) (node (lf 11953940565910847266882) (lf 819750793317351470) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66528037642341) (lf 14966734898) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440913) (lf 7305793440084505690132) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 129756868476964) (lf 4630618117)) (node (lf 2214797329) (lf 1135043458626453624) (lf 2214797329) (lf 2214797329)) (node (lf 1504262753983479822) (lf 7600923349557583544374) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 17248952553) (lf 7748299118475156291592) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140957189) (lf 3539327) (lf 891810587452309554) (lf 1140957189)) (node (lf 91277957943849737030778894) (lf 9298140877041540218896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441666201) (lf 1135026961187029076) (lf 119311441666201) (lf 119311441666201)) (node (lf 136905775554793) (lf 990910674404868104) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220629) (lf 981891931620196380) (lf 16376332404) (lf 1220629)) (node (lf 66524816023607) (lf 9150666008041444212760) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 1004411578487455764) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 972892977628856332) (lf 2056439) (lf 2056439))) (node (node (lf 6107127827) (lf 927843788759089210) (lf 6107127827) (lf 6107127827)) (node (lf 127008023109831) (lf 7379562416274619760686) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063176) (lf 14966882372) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522845) (lf 990910675210174484) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 120957419880486) (lf 9597689991)) (node (lf 352291) (lf 6715317483540607893520) (lf 352291) (lf 352291)) (node (lf 131955221397648) (lf 864793388674187322) (lf 131955221397648) (lf 131955221397648)) (node (lf 16309182643) (lf 1098953083654012936) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 878301992559493136) (lf 1044953872751984690) (lf 5301985295)) (node (lf 1974417) (lf 783709901536215064) (lf 1974417) (lf 1974417)) (node (lf 12765561280206010400794) (lf 1004384089891045384) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8389615707) (lf 9002677717688710758412) (lf 8389615707) (lf 8389615707))) (node (node (lf 702645114753925252) (lf 107214061338670) (lf 8560235113882099269700) (lf 702645114753925252)) (node (lf 138001260044443) (lf 1080949679992504348) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 107764957872164) (lf 7047258149) (lf 7047258149)) (node (lf 1056881) (lf 118757188206612) (lf 1056881) (lf 1056881))) (node (node (lf 51129237020685) (lf 927848738507571264) (lf 51129237020685) (lf 51129237020685)) (node (lf 14564270279) (lf 9298239972726016966702) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023324234301610) (lf 1004413780731969604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408175) (lf 11408850980) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 13153894436) (lf 90119)) (node (lf 270363) (lf 1135017070347386952) (lf 270363) (lf 270363)) (node (lf 12175256455500754599946) (lf 1080969471201902644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 118761349333055) (lf 7449731119) (lf 7449731119))) (node (node (lf 84122371432583) (lf 3375473) (lf 118758664765482) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 927820693310439440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327672045637) (lf 1135012667535818816) (lf 64327672045637) (lf 64327672045637)) (node (lf 138555110105330) (lf 891787497708126216) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731956877) (lf 878304192119652376) (lf 990900775847247928) (lf 9731956877)) (node (lf 29140480991253) (lf 7600878297068635340824) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369885) (lf 1004393985764278284) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419804) (lf 801717703244398604) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 107215269134388) (lf 8707854103567829532742) (lf 12282159239)) (node (lf 17248559265) (lf 9298059818845317169180) (lf 17248559265) (lf 17248559265)) (node (lf 16577798375) (lf 1004418176765280294) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 118757188370452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3227975) (lf 118760543928356) (lf 1335435)) (node (lf 1826971) (lf 1080981571400237142) (lf 1826971) (lf 1826971)) (node (lf 1810629) (lf 131948912214068) (lf 1810629) (lf 1810629)) (node (lf 1657395039200723048) (lf 6272523563778688778248) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9597722763) (lf 3187075) (lf 9002893906963499352106) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 9150449830861283524624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441748119) (lf 9150666034429723279432) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 972885280778911752) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 878301993364799516) (lf 127556503011396) (lf 3422773267)) (node (lf 93696104730988573316399126) (lf 8855337958876459368472) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 843877) (lf 1098983321835044876) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 134149814779916) (lf 1056887) (lf 1056887))) (node (node (lf 119307817394325) (lf 900827140072210486) (lf 1062970472834891868) (lf 119307817394325)) (node (lf 11953940565910645915652) (lf 927837185984856110) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004680) (lf 122610043469874) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178773) (lf 8117450179329202356244) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3227987) (lf 1099005860212703268) (lf 9463472261)) (node (lf 270353) (lf 6715299469142098378768) (lf 270353) (lf 270353)) (node (lf 13893197967) (lf 9150449851752004452406) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 8707529810309797806088) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 107214866432035) (lf 14496972850) (lf 10537246859)) (node (lf 11745419407) (lf 6420169582758764707864) (lf 11745419407) (lf 11745419407)) (node (lf 119311374549144) (lf 9298140915524447191126) (lf 119311374549144) (lf 119311374549144)) (node (lf 141303956283609) (lf 8560280116893024223240) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 46731190542357) (lf 1134996726765027356) (lf 129757942218856) (lf 46731190542357)) (node (lf 66524279119897) (lf 7084333436405832597532) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892547) (lf 122610043224084) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 1062968268711362572) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 963877535123947578) (lf 10537361547) (lf 10537361547)) (node (lf 8486430125394151096454) (lf 8855301942174068244526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960523) (lf 14094426194) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 8560280123490093989908) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 7748515307749944885286) (lf 11208351879)) (node (lf 1466531) (lf 8043483056850111528976) (lf 1466531) (lf 1466531)) (node (lf 47834460741651) (lf 1116994970223018042) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727329415253) (lf 6567806576947399835656) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11745222795) (lf 878307490117713936) (lf 13556596792) (lf 11745222795)) (node (lf 63225610018867) (lf 7600842268271616311320) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003407855819) (lf 860280996443275272) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 9395535884) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 1080959579020197934) (lf 1062968272469459012) (lf 85771907383428)) (node (lf 1126004372998013082) (lf 819740899725983772) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564549) (lf 122609103093796) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 91269397528596) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164982626875817996) (lf 981891934036115520) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 119310502125705) (lf 900819985864507444) (lf 119310502125705) (lf 119310502125705)) (node (lf 8389533805) (lf 990899676335603775) (lf 8389533805) (lf 8389533805)) (node (lf 3162419) (lf 1044928579017981988) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 1769508) (lf 286739)) (node (lf 221199) (lf 1080977171206242382) (lf 221199) (lf 221199)) (node (lf 14698537163) (lf 109956800512052) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 1098993770618060882) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268778629) (lf 3506545) (lf 108863060230186) (lf 10268778629)) (node (lf 1908873) (lf 1116971880478572560) (lf 1908873) (lf 1908873)) (node (lf 12544308438262509879364) (lf 8855419045659984740416) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 1044909887320424456) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 107212584943640) (lf 118761349333048) (lf 9731940489)) (node (lf 64325255864357) (lf 9297978751853001097240) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832853149) (lf 122604942196748) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025498824900700) (lf 882782497342423052) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1253401) (lf 117660831105076) (lf 8117513259410799607882) (lf 1253401)) (node (lf 581699) (lf 1116978477548601372) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 12819185706) (lf 16040911015) (lf 16040911015)) (node (lf 3227913) (lf 108861583835156) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 1098987168514752548) (lf 7158066364012550996100)) (node (lf 1564815) (lf 1080983770423492698) (lf 1564815) (lf 1564815)) (node (lf 1810573) (lf 1135024762163740724) (lf 1810573) (lf 1810573)) (node (lf 16175194349) (lf 972854494452875272) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 3391869) (lf 8117513241818613563434) (lf 11476787339)) (node (lf 7315169293) (lf 9150485859658302554128) (lf 7315169293) (lf 7315169293)) (node (lf 118211661586583) (lf 1080977167783460942) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440295481) (lf 972886380290555912) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10403094675) (lf 878307490923020316) (lf 120959567364166) (lf 10403094675)) (node (lf 1107989974220161190) (lf 9298086838244058185752) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 843843) (lf 1004400583371014164) (lf 843843) (lf 843843)) (node (lf 1007679) (lf 8560172032700990390284) (lf 1007679) (lf 1007679))) (node (node (lf 7969714099905612644488) (lf 981891933365026870) (lf 1099008065946943596) (lf 7969714099905612644488)) (node (lf 47834058006599) (lf 1116988373152989230) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016103) (lf 122608700391480) (lf 16712016103) (lf 16712016103)) (node (lf 3408153) (lf 8560181044298291658772) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 7231889380094826070054) (lf 13221666949)) (node (lf 12953329821) (lf 684626313834856464) (lf 12953329821) (lf 12953329821)) (node (lf 1695945) (lf 9150485880549023481910) (lf 1695945) (lf 1695945)) (node (lf 16577896691) (lf 9127100424) (lf 16577896691) (lf 16577896691))) (node (node (lf 702640716170477700) (lf 878285499884830736) (lf 134152364916786) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 7379400274593406222360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136354006106264) (lf 122604673818632) (lf 136354006106264) (lf 136354006106264)) (node (lf 1153058410315284712) (lf 9003056017858387312648) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 83417800140907063963435012) (lf 819750800632234030) (lf 8117459212916736180292) (lf 83417800140907063963435012)) (node (lf 11511308765289750364184) (lf 8043564128240474112028) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1925283) (lf 1099000914557960212) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 9003056020057410568204) (lf 1958079) (lf 1958079))) (node (node (lf 14698111123) (lf 1116999922454822970) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 9150485876150976970798) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 14967079004) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 765703198936973348) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 972892979373686822) (lf 13356032135)) (node (lf 30239724199943) (lf 783705503489703952) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438020455122562727954) (lf 8043681241621995257920) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 972870987127537672) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892968591) (lf 107212048072720) (lf 15570108472) (lf 13892968591)) (node (lf 92487031319405306755432466) (lf 9297942723055982067736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675162) (lf 882810539452432392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1044912086343516172) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691192343) (lf 1116988373153112110) (lf 9003002007648207601732) (lf 3691192343)) (node (lf 516155) (lf 837755298235498524) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 122610311200804) (lf 16443580645) (lf 16443580645)) (node (lf 17248952513) (lf 765693304271880212) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572230805) (lf 1116999922857476160) (lf 121506572230805) (lf 121506572230805)) (node (lf 13490495625) (lf 1135007169977434164) (lf 13490495625) (lf 13490495625)) (node (lf 16980484331) (lf 1062972120760156228) (lf 16980484331) (lf 16980484331)) (node (lf 3424565) (lf 882803388063301668) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 16375513124) (lf 1204357)) (node (lf 1319067) (lf 117660831105108) (lf 1319067) (lf 1319067)) (node (lf 14698504331) (lf 1117002666804314164) (lf 14698504331) (lf 14698504331)) (node (lf 16040714415) (lf 129757339123820) (lf 16040714415) (lf 16040714415))) (node (node (lf 110511187435657) (lf 3342709) (lf 120957688315946) (lf 110511187435657)) (node (lf 58827831894059) (lf 9150404794865009737744) (lf 58827831894059) (lf 58827831894059)) (node (lf 1761367) (lf 9298276011418640646208) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 111059801817096) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187981) (lf 1080971123154092056) (lf 127557845188664) (lf 1187981)) (node (lf 1499191) (lf 7600923333064909127704) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 1004410478438940684) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 1062926485121597452) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330320810210796666888) (lf 131952334995508) (lf 990910679370924114) (lf 10330320810210796666888)) (node (lf 1630403) (lf 9298140883638609985564) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 1062954526829281322) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 120956211920916) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 1044950569250865188) (lf 2483101701)) (node (lf 2214830105) (lf 1117024662070427760) (lf 2214830105) (lf 2214830105)) (node (lf 15906414733) (lf 1117024657037197364) (lf 15906414733) (lf 15906414733)) (node (lf 16175177961) (lf 666607514057605128) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624500363) (lf 3359103) (lf 8707908131370195288106) (lf 13624500363)) (node (lf 11142112669538808283150) (lf 1080943082922999824) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798002144061571222) (lf 1080981565829988436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259515448) (lf 972888579313844232) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 89620667334684) (lf 120960372670546) (lf 14161207443)) (node (lf 35737953558581) (lf 1134990677303263256) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 12819005460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 8560181039900245147660) (lf 2105591) (lf 2105591))) (node (node (lf 972865490711117960) (lf 1135014320695902262) (lf 9003074085033454960744) (lf 972865490711117960)) (node (lf 118211393167559) (lf 9297978763947629002798) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241481) (lf 14967046200) (lf 15638241481) (lf 15638241481)) (node (lf 3522841) (lf 972892978165727252) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 972875387187380262) (lf 2617319431)) (node (lf 864779649611399312) (lf 9150269686876188377104) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 16174932113) (lf 9150666024534118629430) (lf 16174932113) (lf 16174932113)) (node (lf 16577880275) (lf 118756382900232) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 878297594512916496) (lf 972886383109128242) (lf 3154255887)) (node (lf 16174817455) (lf 8043483061248158040088) (lf 16174817455) (lf 16174817455)) (node (lf 67626206978123) (lf 122609103093823) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410180968664) (lf 7231790286609372577804) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 83418980840616371454885892) (lf 864786796906020910) (lf 8117477227315245695044) (lf 83418980840616371454885892)) (node (lf 11585104751532957909018) (lf 819740897712701468) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 122607492284452) (lf 1876069) (lf 1876069)) (node (lf 1056893) (lf 81367618846740) (lf 1056893) (lf 1056893))) (node (node (lf 8043618171440365453450) (lf 900825489529700416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1477237857281687620) (lf 1080959575597416494) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040943787) (lf 16376127604) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 118758396182564) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3195235) (lf 1062968270456193062) (lf 13745036271621)) (node (lf 10847144912192639614982) (lf 783705505637187600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970752647314) (lf 927847081992372288) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582258228) (lf 97865662087176) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 18143082815497) (lf 1080971122617221136) (lf 945863679390810168) (lf 18143082815497)) (node (lf 837769598262853778) (lf 927825091356950552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869909) (lf 1004413776705437704) (lf 6241869909) (lf 6241869909)) (node (lf 16846250203) (lf 8707610877302113878028) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659591) (lf 1135002771931029550) (lf 972888583474593862) (lf 5838659591)) (node (lf 1564859) (lf 8043645193033766928412) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 134155384815652) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 97866467393556) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682637) (lf 927851487487967304) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638143177) (lf 1080966172666970164) (lf 15638143177) (lf 15638143177)) (node (lf 1135039063399416036) (lf 1004418178912763974) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506487) (lf 1062947375842476068) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90117) (lf 3473723) (lf 120952453529636) (lf 90117)) (node (lf 990879889489084556) (lf 1117002666804314147) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663051) (lf 105558753935412) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 1004418179181199434) (lf 7584210991) (lf 7584210991))) (node (node (lf 9740205143286557491204) (lf 3309929) (lf 972875387455815722) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 837748699420852240) (lf 15503646887) (lf 15503646887)) (node (lf 64327135158341) (lf 981890277923520576) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 9002812823478508863496) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971784712) (lf 878297595049787416) (lf 1098986069003108408) (lf 1224996691971784712)) (node (lf 31339638579237) (lf 1134990677303001112) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605853) (lf 1004384090159480844) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558109) (lf 972870987395973132) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14429659287) (lf 105557411659811) (lf 1062968272603676742) (lf 14429659287)) (node (lf 11806492703664705568800) (lf 8043681221830785957916) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 1004410480183771174) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 9932570644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3342661) (lf 1044942872669356068) (lf 1335431)) (node (lf 1269911) (lf 136352529055828) (lf 1269911) (lf 1269911)) (node (lf 1663117) (lf 1117005965339246644) (lf 1663117) (lf 1663117)) (node (lf 13577380161132323242088) (lf 1099008066416705644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033271307) (lf 3473785) (lf 972885283060613162) (lf 5033271307)) (node (lf 1053944579064422562) (lf 864770298930003984) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1540295949585793046) (lf 1117002666804412488) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16577880247) (lf 129751499767816) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 115461874925636) (lf 3422724115)) (node (lf 65424633258023) (lf 9150449835259330035736) (lf 65424633258023) (lf 65424633258023)) (node (lf 193522637176864) (lf 990896930777956364) (lf 193522637176864) (lf 193522637176864)) (node (lf 1153060609606910172) (lf 120955675049996) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 119307280507029) (lf 878304194132918326) (lf 9003002015344788996178) (lf 119307280507029)) (node (lf 11953868501719538221060) (lf 837765192095268910) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 66528037642313) (lf 882810542271004722) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 7453367392674450538516) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 134154915053604) (lf 2483200005)) (node (lf 4362346521) (lf 5756068777307456864272) (lf 4362346521) (lf 4362346521)) (node (lf 1504262753983447054) (lf 864791189650931766) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1974505) (lf 972858892499451912) (lf 1974505) (lf 1974505))) (node (node (lf 1946296333) (lf 107212852977692) (lf 118759201636402) (lf 1946296333)) (node (lf 11745452199) (lf 9150666003643397701648) (lf 11745452199) (lf 11745452199)) (node (lf 136903762043033) (lf 1117024657037197396) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775554777) (lf 1044953869933412360) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46730922074131) (lf 1080953531236483100) (lf 127558113624156) (lf 46730922074131)) (node (lf 66524279136281) (lf 9298239960631389061144) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 1004413777510744084) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 9002956940865608237068) (lf 2056431) (lf 2056431))) (node (node (lf 3959644171) (lf 927848738104918074) (lf 3959644171) (lf 3959644171)) (node (lf 118211393151111) (lf 7600923345159537033262) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925227) (lf 13289119814) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 1044953870738718740) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3244381) (lf 127554489745446) (lf 10134560903)) (node (lf 417827) (lf 7084252365015470014480) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 8855301948771138011194) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6272640657369000624136) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 837759150552727568) (lf 1098997068280528946) (lf 9731956875)) (node (lf 131954281660560) (lf 6715398552731947221016) (lf 131954281660560) (lf 131954281660560)) (node (lf 12765696388745191374874) (lf 105012487553032) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8389615675) (lf 747674506507878412) (lf 8389615675) (lf 8389615675))) (node (node (lf 702645114753925252) (lf 963865988708352046) (lf 9002956971651933814852) (lf 702645114753925252)) (node (lf 855786745484361882) (lf 1116978477548339228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852630117) (lf 122608700391460) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 990873288056274964) (lf 8657969217) (lf 8657969217))) (node (node (lf 10477894764999764770828) (lf 107215269298240) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15638012103) (lf 9298276001523035996206) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 945863686705791044) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 882798990016725028) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 13288128548) (lf 155655)) (node (lf 270359) (lf 113262784577614) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 1116998268757737524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 122610043732050) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268778631) (lf 3408241) (lf 1062942977796014122) (lf 10268778631)) (node (lf 1368201) (lf 79170474770448) (lf 1368201) (lf 1368201)) (node (lf 51132995510293) (lf 8855401031261475225664) (lf 51132995510293) (lf 51132995510293)) (node (lf 136355885498596) (lf 945830694041878536) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9731956873) (lf 864780748853870616) (lf 1044943972181000248) (lf 9731956873)) (node (lf 64324987412517) (lf 819738700702728216) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718556701) (lf 860280996711710732) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025499227619436) (lf 97865930522636) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642887) (lf 109964249595956) (lf 9003002008747719229510) (lf 14429642887)) (node (lf 140750441922720) (lf 7896134290838605381660) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257863) (lf 122610043371558) (lf 15638257863) (lf 15638257863)) (node (lf 3482023) (lf 990873288056438804) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3293511) (lf 990900775847247908) (lf 1597579)) (node (lf 1237135) (lf 1117010368419266646) (lf 1237135) (lf 1237135)) (node (lf 1941701) (lf 136347495596084) (lf 1941701) (lf 1941701)) (node (lf 1657395039200706664) (lf 76974940848136) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10403029131) (lf 3219847) (lf 972886382572257322) (lf 10403029131)) (node (lf 2885984269) (lf 9298023783451228373008) (lf 2885984269) (lf 2885984269)) (node (lf 135804250415303) (lf 9298239987019668127816) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150697582724241866934) (lf 8117450172732132589576) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570256915) (lf 837759151358033948) (lf 129755526299716) (lf 5570256915)) (node (lf 100617327796375) (lf 9150485864056349065240) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 1099000914021089292) (lf 942181) (lf 942181)) (node (lf 1056879) (lf 7305793435686459179020) (lf 1056879) (lf 1056879))) (node (node (lf 119307280490633) (lf 927848737836482614) (lf 1098999269853921372) (lf 119307280490633)) (node (lf 15369543813) (lf 95663149187118) (lf 15369543813) (lf 15369543813)) (node (lf 13282196226605860028488) (lf 1099000916571226162) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277077) (lf 8560172037099036901396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 1099008059235991588) (lf 10000343173)) (node (lf 532513) (lf 6862873421732043227152) (lf 532513) (lf 532513)) (node (lf 16040714439) (lf 9298023804341949300790) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 765686706262540296) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 107215269134371) (lf 120958225186866) (lf 9731940485)) (node (lf 16040452263) (lf 702645108243398680) (lf 16040452263) (lf 16040452263)) (node (lf 136354006220952) (lf 9298239996915272777818) (lf 136354006220952) (lf 136354006220952)) (node (lf 136905641238745) (lf 8707854069482969071624) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46732801155093) (lf 1135014318951071772) (lf 134155988795496) (lf 46732801155093)) (node (lf 66524816023577) (lf 7379481341585722294300) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 1004423673115541524) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 1098997065730392076) (lf 2023647) (lf 2023647))) (node (node (lf 12550643867) (lf 981891933633462330) (lf 12550643867) (lf 12550643867)) (node (lf 8486466154191170060422) (lf 9150449847353957941294) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255266891) (lf 14966997074) (lf 8255266891) (lf 8255266891)) (node (lf 3522847) (lf 9003001981259928535060) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 972885282792177702) (lf 13355835527)) (node (lf 6778429477) (lf 8855139796094808195088) (lf 6778429477) (lf 6778429477)) (node (lf 63228026200147) (lf 9150666026733141884986) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867093) (lf 93467615510536) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 900809545336029200) (lf 14093533240) (lf 13892706443)) (node (lf 63225878470707) (lf 783709903683698712) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407855771) (lf 122604673761288) (lf 138003407855771) (lf 138003407855771)) (node (lf 114248065300118170422165562) (lf 882782497342259212) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 85772108734596) (lf 1080971124630487086) (lf 1098997069488488516) (lf 85772108734596)) (node (lf 9224227823600260169882) (lf 8855256896282189807644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 122609640030244) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 7231871355800711905300) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164980977407000588) (lf 1080969474624847936) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595147913) (lf 100061195714612) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501029) (lf 1004423676336767044) (lf 8389501029) (lf 8389501029)) (node (lf 3195187) (lf 1098971775351734308) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 14764703780) (lf 77978150488493595035746308)) (node (lf 188431) (lf 1080977173353726030) (lf 188431) (lf 188431)) (node (lf 15772278987) (lf 963880277192015924) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 1099000918718709842) (lf 16040943791) (lf 16040943791))) (node (node (lf 110511187370117) (lf 3539313) (lf 111062083518506) (lf 110511187370117)) (node (lf 15570616456) (lf 1134986279256490000) (lf 15570616456) (lf 15570616456)) (node (lf 12544200348022960848916) (lf 9150566950839874437184) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147479) (lf 1098953083654176776) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 963859940656201752) (lf 990907372917112888) (lf 9731940489)) (node (lf 64325255864341) (lf 7084387477402337886232) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103053766813) (lf 12818939916) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 945832893065134092) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759301653) (lf 119852807651363) (lf 1062968272872112202) (lf 31337759301653)) (node (lf 614467) (lf 1134992876326518812) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 882810541734133802) (lf 16577781959) (lf 16577781959)) (node (lf 3260681) (lf 111060607123476) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3195211) (lf 118760812396580) (lf 1089541)) (node (lf 1826959) (lf 1117012567442522202) (lf 1826959) (lf 1826959)) (node (lf 1941645) (lf 1080983764853276724) (lf 1941645) (lf 1941645)) (node (lf 16175194345) (lf 8559919828922833928200) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624270987) (lf 3416479) (lf 990910676686569514) (lf 13624270987)) (node (lf 1433647) (lf 9298059812248247402512) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 1117005965339295822) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926621122665) (lf 8117459179931387346952) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 900805692213190684) (lf 127556637229126) (lf 12013707411)) (node (lf 1107989974220161174) (lf 981868287690965016) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 843811) (lf 105013293023252) (lf 843811) (lf 843811)) (node (lf 974959) (lf 8707745985290935238668) (lf 974959) (lf 974959))) (node (node (lf 972865490711134356) (lf 1080971125167358006) (lf 8707908158857985982556) (lf 972865490711134356)) (node (lf 56630687948871) (lf 1135002771930906670) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 122608834625592) (lf 15638257865) (lf 15638257865)) (node (lf 3424537) (lf 8707754996888236507156) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3408215) (lf 7305676356389798494246) (lf 1105927)) (node (lf 10805780625) (lf 7895891089861657165840) (lf 10805780625) (lf 10805780625)) (node (lf 1974479) (lf 9150512902146787754038) (lf 1974479) (lf 1974479)) (node (lf 16846332147) (lf 882780298319003656) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 734172510832263184) (lf 7305793456577180106802) (lf 1171471)) (node (lf 1581231) (lf 7600761203478323494936) (lf 1581231) (lf 1581231)) (node (lf 1794139) (lf 122605479125012) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284696) (lf 666609713080860684) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 83418980732527781374738436) (lf 878301994572759086) (lf 8707755023276515573828) (lf 83418980732527781374738436)) (node (lf 11511308769138242387992) (lf 8855220867485170778140) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1990851) (lf 122606686879780) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 9003074034455920082956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627467) (lf 1135009371618508858) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 9298059828740921819182) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 15571083368) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 91263223513124) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 9002956955159259398182) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 6862972500923845558288) (lf 56628540203047) (lf 56628540203047)) (node (lf 1089990970954113218) (lf 8855337980866691924032) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329169461) (lf 8560054936911655288840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 15838576696) (lf 7600842263877932630150)) (node (lf 102816619585683) (lf 819738698689445912) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956933029609626) (lf 1004410478170505224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 1098955282677268492) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838675991) (lf 1116999921649516590) (lf 8707908145663846449220) (lf 5838675991)) (node (lf 516151) (lf 7379562406379015110684) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 127556167467044) (lf 15638241477) (lf 15638241477)) (node (lf 1157563659344281792) (lf 93468420816916) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121506572230797) (lf 1135012670153392192) (lf 121506572230797) (lf 121506572230797)) (node (lf 128107668906181) (lf 864793387331960884) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091621) (lf 1098986074036666436) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359031) (lf 891810587452260388) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 891820483057057828) (lf 1335429)) (node (lf 1319063) (lf 119852807913507) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 1135017065582231604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 134155385634932) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13490135177) (lf 3252619) (lf 127554758180906) (lf 13490135177)) (node (lf 102816082649227) (lf 7084387473004291375120) (lf 102816082649227) (lf 102816082649227)) (node (lf 65426781003847) (lf 927851480038883400) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130791) (lf 115457848393736) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715081) (lf 1116999920173121560) (lf 134154915053624) (lf 10805715081)) (node (lf 31339772796967) (lf 864774696976515096) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 1004411577950584844) (lf 1827031) (lf 1827031)) (node (lf 139104664527069) (lf 1098955282677432332) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428900450345598996) (lf 131948912074804) (lf 1044953874899468370) (lf 10330428900450345598996)) (node (lf 1663171) (lf 9150666010240467468316) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1062972119015325738) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 127553281785876) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 1098993765584617508) (lf 4630585349)) (node (lf 2214830097) (lf 1135039058432458864) (lf 2214830097) (lf 2214830097)) (node (lf 1062970471896088716) (lf 1135039055815114804) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 17248952557) (lf 81372987424776) (lf 17248952557) (lf 17248952557))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 9003074050948594499626) (lf 7453250302387237781643)) (node (lf 11142328850567594852390) (lf 1116971880478834704) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061472918) (lf 1135024762163740756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164280) (lf 972892977360420872) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 107212853379100) (lf 14765719644) (lf 12013756563)) (node (lf 31339772813337) (lf 8855401009271242670104) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 14966489108) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 8707754992490189996044) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 864793393975787578) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 8855274920576303972398) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 134153237332024) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391773) (lf 8117513229723985657876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 11140530214) (lf 4764803079)) (node (lf 1335331) (lf 9297843639466133225488) (lf 1335331) (lf 1335331)) (node (lf 1974473) (lf 9298276005921082507318) (lf 1974473) (lf 1974473)) (node (lf 16577880243) (lf 990866690986508296) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 89619861766160) (lf 8560181060790966075442) (lf 5301739535)) (node (lf 16174669969) (lf 8855139800492854706200) (lf 16174669969) (lf 16174669969)) (node (lf 51133398212635) (lf 122609640030271) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 7748299120674179547148) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371656237060) (lf 878307492130979886) (lf 9002920942854914785348) (lf 83418980840616371656237060)) (node (lf 11585104751532957843482) (lf 864776894657495068) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315726437) (lf 14965735460) (lf 7315726437) (lf 7315726437)) (node (lf 8658067521) (lf 9932406804) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 900825483422752832) (lf 1286173) (lf 1286173)) (node (lf 13490512069) (lf 1116988373153251374) (lf 13490512069) (lf 13490512069)) (node (lf 16846250187) (lf 16376389748) (lf 16846250187) (lf 16846250187)) (node (lf 3309863) (lf 1062940778772611108) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852274697) (lf 3228003) (lf 801734195918815274) (lf 40133852274697)) (node (lf 12282355879) (lf 8855220860888101011472) (lf 12282355879) (lf 12282355879)) (node (lf 8929206034056095482002) (lf 8855365002464456196160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 7231925392399170682888) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10035172900632860393480) (lf 1116999919636250640) (lf 118760409694264) (lf 10035172900632860393480)) (node (lf 1089973376620322978) (lf 83568521281560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8389369947) (lf 1004418174752014344) (lf 8389369947) (lf 8389369947)) (node (lf 16846250171) (lf 765688906225369100) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 1135014320159031342) (lf 972892981521170502) (lf 5838921751)) (node (lf 1564855) (lf 8855301932278463594524) (lf 1564855) (lf 1564855)) (node (lf 1099008067021611204) (lf 1004400584578973734) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3219847) (lf 7231925398996240449556) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 109964249694280) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564270217) (lf 1116994970222805044) (lf 14564270217) (lf 14564270217)) (node (lf 1957999) (lf 122610043633734) (lf 1957999) (lf 1957999)) (node (lf 3277113) (lf 458788) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 129749620293668) (lf 155653)) (node (lf 990878240020267148) (lf 1117002666804314179) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979639883) (lf 963875879145439284) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 122610043666506) (lf 7449960527) (lf 7449960527))) (node (node (lf 9740205143287027277830) (lf 3244397) (lf 11408965674) (lf 9740205143287027277830)) (node (lf 15503515783) (lf 864770297587728400) (lf 15503515783) (lf 15503515783)) (node (lf 46734814781461) (lf 1080969471202066496) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982863588) (lf 9127264264) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971768328) (lf 107212584681496) (lf 945864778902454328) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 7084369463003828371480) (lf 31339638579221) (lf 31339638579221)) (node (lf 8389369941) (lf 105012755988492) (lf 8389369941) (lf 8389369941)) (node (lf 70926889492573) (lf 8560054939110678544396) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12282159251) (lf 105564055535668) (lf 1098997069622706246) (lf 12282159251)) (node (lf 1441222253865320480) (lf 8855337961075482624028) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6912794663) (lf 1004411579695415334) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 882786895388934164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3162439) (lf 1062957271447273508) (lf 1597575)) (node (lf 1269903) (lf 138551552344148) (lf 1269903) (lf 1269903)) (node (lf 15906463941) (lf 1135020364117164084) (lf 15906463941) (lf 15906463941)) (node (lf 1657386792662171752) (lf 5460866824533992112136) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033287691) (lf 3506553) (lf 8560172049193664806954) (lf 5033287691)) (node (lf 1053937981793255562) (lf 7896071233846752313360) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 119311441748167) (lf 1135017065582329928) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 134149546344456) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 89620667072540) (lf 14497120324) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 9298023787849274884120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 193522637176864) (lf 1044940126306500620) (lf 193522637176864) (lf 193522637176864)) (node (lf 1139548161054703836) (lf 127552744914956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119307280507017) (lf 864791194952532022) (lf 9003056058540317540434) (lf 119307280507017)) (node (lf 11953940559313576148996) (lf 864786790262145070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044900) (lf 1004410480989077554) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490065) (lf 7748515297854340235284) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 1098999263142838308) (lf 4630683653)) (node (lf 270361) (lf 6420151563962208682000) (lf 270361) (lf 270361)) (node (lf 13893198023) (lf 8043645207327418089526) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 8117233999950018412552) (lf 2105585) (lf 2105585))) (node (node (lf 9887580933094851559428) (lf 89620667195420) (lf 990889780730855474) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 9298239956233342550032) (lf 11745452175) (lf 11745452175)) (node (lf 136903761928345) (lf 1135039055815114836) (lf 136903761928345) (lf 136903761928345)) (node (lf 136905775456473) (lf 1062968268442927112) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46731190509587) (lf 1080971123422527516) (lf 129757136912476) (lf 46731190509587)) (node (lf 35737953542169) (lf 9298275989428408090648) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925351) (lf 945860935041040404) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 990910674673303564) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 102265520816186) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489772093634) (lf 864786791604420654) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 14966898758) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 1062968269248233492) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 129753513033766) (lf 11208302727)) (node (lf 1368227) (lf 7379400270195359711248) (lf 1368227) (lf 1368227)) (node (lf 50033618231379) (lf 900822185693216826) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 7748380183268449107976) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731956871) (lf 878304191582781456) (lf 13153894456) (lf 9731956871)) (node (lf 1466419) (lf 7084333434206809341976) (lf 1466419) (lf 1466419)) (node (lf 12765696388745191309338) (lf 122604673597448) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8255332443) (lf 801717702841630732) (lf 8255332443) (lf 8255332443))) (node (node (lf 85772108734610) (lf 963877534318641198) (lf 990910678431400004) (lf 85772108734610)) (node (lf 1126004372998078634) (lf 1134992876326256668) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693637) (lf 108864469516324) (lf 7315693637) (lf 7315693637)) (node (lf 1056833) (lf 1062930883167944724) (lf 1056833) (lf 1056833))) (node (node (lf 85837127537679366701088780) (lf 963877535526600768) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13490512009) (lf 837769590141796404) (lf 13490512009) (lf 13490512009)) (node (lf 7584194667) (lf 1004418178778546244) (lf 7584194667) (lf 7584194667)) (node (lf 3506479) (lf 891806189405683748) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286727) (lf 3408193) (lf 13556596772) (lf 286727)) (node (lf 270351) (lf 963883583041880142) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 1135012667535654964) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 1004423677276291154) (lf 16175194343) (lf 16175194343))) (node (node (lf 110511187370119) (lf 3457393) (lf 1098971775351849002) (lf 110511187370119)) (node (lf 1908903) (lf 963849490866274320) (lf 1908903) (lf 1908903)) (node (lf 64327672045589) (lf 9150548936441364922432) (lf 64327672045589) (lf 64327672045589)) (node (lf 138554908754148) (lf 118756383064072) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1187983) (lf 878307490654584856) (lf 1098987168514752568) (lf 1187983)) (node (lf 64324987412501) (lf 8855256894083166552088) (lf 64324987412501) (lf 64324987412501)) (node (lf 12839492372788973043740) (lf 860285394758287372) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025499227619420) (lf 972875385442549772) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429905047) (lf 113262784528436) (lf 8707908146763358076998) (lf 14429905047)) (node (lf 1597507) (lf 981870486714220572) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 1062972118746890278) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 1098959680723943444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3342663) (lf 1044943972181000228) (lf 1335443)) (node (lf 1564823) (lf 1135024766928781398) (lf 1564823) (lf 1564823)) (node (lf 1613965) (lf 138546787287092) (lf 1613965) (lf 1613965)) (node (lf 132507192107241) (lf 7231754255613330292744) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 3244411) (lf 8560181056392919564330) (lf 11476770955)) (node (lf 7315218469) (lf 900799095949033488) (lf 7315218469) (lf 7315218469)) (node (lf 119311441649815) (lf 9298276015816687157320) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 8707745983091911983112) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 878304192388087836) (lf 134153572876356) (lf 5570453523)) (node (lf 135801968418983) (lf 927825091759816728) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 122605478903828) (lf 876647) (lf 876647)) (node (lf 1007735) (lf 7748515293456293724172) (lf 1007735) (lf 1007735))) (node (node (lf 119307817394313) (lf 107214598209590) (lf 1062977069904658536) (lf 119307817394313)) (node (lf 1026930679425286276) (lf 981880382318608430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 1564728) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293461) (lf 9002893894868871446548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 765703199876530214) (lf 13221568645)) (node (lf 10805813401) (lf 7084234350616960499728) (lf 10805813401) (lf 10805813401)) (node (lf 13893165199) (lf 900819986669961270) (lf 13893165199) (lf 13893165199)) (node (lf 8255332435) (lf 801715503818375176) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537279629) (lf 13086916643) (lf 127555295051826) (lf 10537279629)) (node (lf 96218744414351) (lf 6715317487938654404632) (lf 96218744414351) (lf 96218744414351)) (node (lf 1117012018962432152) (lf 9298276025712291807322) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141303956185305) (lf 9003001974662858768392) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46731190509573) (lf 95668450787374) (lf 134156257230956) (lf 46731190509573)) (node (lf 11511056563710617616408) (lf 7600842270470639566876) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1990891) (lf 1062972117538930708) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 9003001976861882023948) (lf 2023615) (lf 2023615))) (node (node (lf 14698127515) (lf 1080966176089964602) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 9298023799943902789678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 1769663) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 8707908119275567382548) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 9002893904764476096550) (lf 11208417415)) (node (lf 10773348927598900822020) (lf 9150287701274697891856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 102158438020456222141603906) (lf 7600959383852160712768) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 7231889363602151653384) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 900827137522073616) (lf 1769528) (lf 11745222791)) (node (lf 92487031319406406334308386) (lf 8855220865286147522584) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9224371956933029675210) (lf 12818907144) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 891789696731217932) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 1116988373152940067) (lf 8560280149878373056580) (lf 1237015)) (node (lf 1564735) (lf 9150404801462079504412) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 14497079332) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 7748380189865518874644) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164982626875768844) (lf 1080971125838446656) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14564270277) (lf 1080963973643681844) (lf 14564270277) (lf 14564270277)) (node (lf 13429788193594314408036) (lf 1044942878508122180) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277107) (lf 97860293378084) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 15570108452) (lf 1106053)) (node (lf 516119) (lf 1117005970372755534) (lf 516119) (lf 516119)) (node (lf 13893197963) (lf 981894675969933364) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 120960775323711) (lf 16040911055) (lf 16040911055))) (node (node (lf 13490004101) (lf 3277173) (lf 115460130095146) (lf 13490004101)) (node (lf 1400875) (lf 7084369458605781860368) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879316) (lf 9150666030031676768320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147447) (lf 107761266884616) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 963877532842246168) (lf 1044950569250865208) (lf 10805715085)) (node (lf 64324987297813) (lf 837753099212242968) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353181) (lf 14966423564) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245789) (lf 118756651499532) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 31338296188949) (lf 119859854393396) (lf 8560280153176907939914) (lf 31338296188949)) (node (lf 680003) (lf 8855419025868775440412) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 1004411579963850794) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 115458653700116) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3244363) (lf 118761349333028) (lf 872488965)) (node (lf 8191210140627507527822) (lf 1135026963804553306) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906611397) (lf 1117012562409111604) (lf 15906611397) (lf 15906611397)) (node (lf 1974511) (lf 8707493781512778776584) (lf 1974511) (lf 1974511))) (node (node (lf 11476885643) (lf 3506557) (lf 1062968270724628522) (lf 11476885643)) (node (lf 25841409253391) (lf 9150512881256066826256) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 9298276019115222040654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077753) (lf 8707754990291166740488) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 927831143905607708) (lf 129755660517446) (lf 14161191059)) (node (lf 1107989974220062870) (lf 1080947480969510936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 942187) (lf 122605479067668) (lf 942187) (lf 942187)) (node (lf 14093889000144529899582) (lf 9002893890470824935436) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 972861642219094152) (lf 1116999922186387510) (lf 9003056064037875679324) (lf 972861642219094152)) (node (lf 98531217785703672605851654) (lf 7084369475098456277038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 122609640030264) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473689) (lf 9002902902068126203924) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 972870989140803622) (lf 1006706695)) (node (lf 12953329817) (lf 8043465042451602014224) (lf 12953329817) (lf 12953329817)) (node (lf 1695889) (lf 1080963973643927606) (lf 1695889) (lf 1695889)) (node (lf 16443662547) (lf 891787497707962376) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973579) (lf 878287698908119056) (lf 972885283597484082) (lf 1140973579)) (node (lf 1433745) (lf 702645110390882328) (lf 1433745) (lf 1433745)) (node (lf 51133398278219) (lf 122606687084582) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933528) (lf 6272559594774731063308) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 83418980840616371656237074) (lf 837765199141748782) (lf 9002902928456405270596) (lf 83418980840616371656237074)) (node (lf 1531963) (lf 9150368772665060474908) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 105014769303588) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 765693303332306964) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 1135014320964337722) (lf 14698111115) (lf 14698111115)) (node (lf 57729259986953) (lf 9150512897748741242926) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 15839256684) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 11140382756) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3539297) (lf 990910676418134054) (lf 1122313)) (node (lf 10846928735012479320070) (lf 7084333429808762830864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 981902380672499858) (lf 9150485886046581620800) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389332) (lf 8707628889501600137224) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187857) (lf 981891930814890000) (lf 16375513144) (lf 1187857)) (node (lf 133603213631667) (lf 864774695634239512) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956382669815962) (lf 891817738707189768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 6272640659568023879692) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691175955) (lf 1135002771930857507) (lf 9003056050843736145988) (lf 3691175955)) (node (lf 516143) (lf 7600923335263932383260) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 129755190755364) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 8707628896098669903892) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 1135014321366990912) (lf 88521223348365) (lf 88521223348365)) (node (lf 119310502109321) (lf 900822184887795764) (lf 119310502109321) (lf 119310502109321)) (node (lf 16980517101) (lf 1099000917779185732) (lf 16980517101) (lf 16980517101)) (node (lf 3424567) (lf 118759201587236) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 945863679390810148) (lf 1597573)) (node (lf 1319055) (lf 119857706909780) (lf 1319055) (lf 1319055)) (node (lf 1663173) (lf 113255335444532) (lf 1663173) (lf 1663173)) (node (lf 1974385) (lf 1099000919389798492) (lf 1974385) (lf 1974385))) (node (node (lf 7379382255801213173892) (lf 3375481) (lf 129753781469226) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 9150422809263519252496) (lf 129205167055019) (lf 129205167055019)) (node (lf 1540295949585891398) (lf 8043708267617806041160) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16712130775) (lf 14496628744) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187977) (lf 1134996726496591896) (lf 1098999263142838328) (lf 1187977)) (node (lf 31339772796951) (lf 7896071238244798824472) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827023) (lf 945860934504169484) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131228) (lf 107761535320076) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345598984) (lf 131954482479156) (lf 1062968273408983122) (lf 10330428900450345598984)) (node (lf 1728707) (lf 9298239962830412316700) (lf 1728707) (lf 1728707)) (node (lf 62129454243913) (lf 1098983323848310826) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326221) (lf 129752305074196) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 120960775323684) (lf 1409392645)) (node (lf 4362346525) (lf 1135039060579942512) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 1135043453861691444) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 7231790284410349322248) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 3408255) (lf 11945836594) (lf 1155085)) (node (lf 11142328850567594852366) (lf 1134986279256752144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 1080983764853276756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 8117513223126915891208) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 15571026024) (lf 14161240211)) (node (lf 66524279136309) (lf 8855419023669752184856) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 882810540257738772) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 9002902897670079692812) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 878307492936286266) (lf 3959660571) (lf 3959660571)) (node (lf 113812943986823) (lf 9150422825756193669166) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712081641) (lf 134155384815672) (lf 16712081641) (lf 16712081641)) (node (lf 3473693) (lf 8560235087493820203028) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 118758396330022) (lf 4764917767)) (node (lf 303139) (lf 6420169578360718196752) (lf 303139) (lf 303139)) (node (lf 1646737) (lf 7379562422871689527354) (lf 1646737) (lf 1646737)) (node (lf 16846315731) (lf 1044909887320260616) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 107212047810576) (lf 972892980178993202) (lf 5301723147)) (node (lf 1581201) (lf 9150287705672744402968) (lf 1581201) (lf 1581201)) (node (lf 67626072694859) (lf 14967046207) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 972858892767887372) (lf 8389615731) (lf 8389615731))) (node (node (lf 86321931657363) (lf 900827139535339566) (lf 972892981386952772) (lf 86321931657363)) (node (lf 102816351084699) (lf 900805692213329948) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 1564708) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 882786895388770324) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237069837) (lf 900827140743299136) (lf 51129237069837) (lf 51129237069837)) (node (lf 119310502125765) (lf 1135002771931168814) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250155) (lf 1004411581708681284) (lf 16846250155) (lf 16846250155)) (node (lf 3326247) (lf 801734195516096548) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9739988966106397196292) (lf 3309923) (lf 97867943788586) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 9150368766067990708240) (lf 11745419399) (lf 11745419399)) (node (lf 51132995625029) (lf 9150512907644345892928) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676543674628493180980) (lf 7305712368694143107080) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10035172900632860393480) (lf 1135014318145765392) (lf 990899676335603768) (lf 10035172900632860393480)) (node (lf 1089971177395601554) (lf 981868287690702872) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241869853) (lf 122610043125768) (lf 6241869853) (lf 6241869853)) (node (lf 16846119099) (lf 93467883945996) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893331) (lf 107214597963828) (lf 8117513257211776352326) (lf 10268893331)) (node (lf 1564847) (lf 9150449837458353291292) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 122606687027238) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 7748434233061047418900) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 963880284506996808) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638012041) (lf 1135009369000722484) (lf 15638012041) (lf 15638012041)) (node (lf 7584211051) (lf 1044943978019749958) (lf 7584211051) (lf 7584211051)) (node (lf 3309881) (lf 107756703383588) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 286725) (lf 3522875) (lf 134148203675684) (lf 286725)) (node (lf 990879889489035404) (lf 1117002671837872200) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829174300683) (lf 981890277923356724) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960495) (lf 1099000918181838922) (lf 7449960495) (lf 7449960495))) (node (node (lf 9740205143287027277828) (lf 3285391) (lf 882798990016839722) (lf 9740205143287027277828)) (node (lf 127005875364007) (lf 900799095143563280) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135158293) (lf 1116998268757901376) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 882780298319167496) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956877) (lf 878301993096364056) (lf 118760543928376) (lf 9731956877)) (node (lf 64325255864371) (lf 7379517368183718068248) (lf 64325255864371) (lf 64325255864371)) (node (lf 6241820701) (lf 122604942032908) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366109) (lf 9002776796880513089548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 105557613084724) (lf 8560280150977884684358) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 9150485866255372320796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 1004413778718703654) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 945837291111645204) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3211591) (lf 1098986069003108388) (lf 1204363)) (node (lf 1564827) (lf 981902379597906006) (lf 1564827) (lf 1564827)) (node (lf 15906463885) (lf 119852807913524) (lf 15906463885) (lf 15906463885)) (node (lf 1657395039200723052) (lf 630578717038575624) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5033517067) (lf 3539321) (lf 8707746001783609655338) (lf 5033517067)) (node (lf 1053944578863022218) (lf 8043645186436697161744) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 135804250415315) (lf 9150566955237920948296) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 7748515291257270468616) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 107212853116956) (lf 120959433146436) (lf 5570224147)) (node (lf 93696104730989123407757334) (lf 900803493995544600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 23623368736) (lf 1062954524816015372) (lf 23623368736) (lf 23623368736)) (node (lf 1153060609204256988) (lf 129751768203276) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88520954912905) (lf 878307492667850806) (lf 1044956074325377116) (lf 88520954912905)) (node (lf 97926681115941660810297348) (lf 900815587817979950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040712) (lf 1004411580500721714) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522833) (lf 972885281584218132) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 1062977062656868388) (lf 4630814725)) (node (lf 4362346513) (lf 684626311687372816) (lf 4362346513) (lf 4362346513)) (node (lf 16040714443) (lf 8855301946572114755638) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 8559955857719852957704) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 13086654499) (lf 1062947375842525234) (lf 9731940491)) (node (lf 16040452267) (lf 9298275985030361579536) (lf 16040452267) (lf 16040452267)) (node (lf 136354006221000) (lf 1135043453861691476) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956283625) (lf 1098997065461956616) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29139004497941) (lf 1116999920441557020) (lf 134155183489116) (lf 29139004497941)) (node (lf 66524816023605) (lf 783712100559470620) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 1004418175557320724) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 1044953870201847820) (lf 2056383) (lf 2056383))) (node (node (lf 10537361555) (lf 107214866645050) (lf 10537361555) (lf 10537361555)) (node (lf 7896134315035445444742) (lf 7896071250339426730030) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 14966931530) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 1098997066267262996) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 134151559610406) (lf 13355786375)) (node (lf 1400995) (lf 702640712344371216) (lf 1400995) (lf 1400995)) (node (lf 63227757764691) (lf 1080966172667183162) (lf 63227757764691) (lf 63227757764691)) (node (lf 66528306159669) (lf 972868788104249352) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892722831) (lf 864780748316999696) (lf 13288128568) (lf 13892722831)) (node (lf 32439284441139) (lf 7379481339386699038744) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139091) (lf 1004393985495842824) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255266907) (lf 76969572335628) (lf 8255266907) (lf 8255266907))) (node (node (lf 83572884127876) (lf 981891932828155950) (lf 1044953873959944260) (lf 83572884127876)) (node (lf 1126004372998078618) (lf 7084369465202851627036) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 122608834625572) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 1098959680723779604) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875818004) (lf 981890282822516800) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 128107668906183) (lf 864791188308672564) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584194661) (lf 122610043617348) (lf 7584194661) (lf 7584194661)) (node (lf 3522863) (lf 118758664650788) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 14093533220) (lf 155659)) (node (lf 221207) (lf 981897981551394894) (lf 221207) (lf 221207)) (node (lf 99740291233317385788735498) (lf 927851479636181044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 1062972121699680338) (lf 16175194319) (lf 16175194319))) (node (node (lf 13490004103) (lf 3482023) (lf 107763548586026) (lf 13490004103)) (node (lf 15637733513) (lf 1080943082922737680) (lf 15637733513) (lf 15637733513)) (node (lf 64327135043605) (lf 9298122889031309770816) (lf 64327135043605) (lf 64327135043605)) (node (lf 138555110105316) (lf 990866690986672136) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 88520417976457) (lf 900827138058944536) (lf 990902974870536248) (lf 88520417976457)) (node (lf 31339638464533) (lf 9150404799263056248856) (lf 31339638464533) (lf 31339638464533)) (node (lf 16980353243) (lf 105012756152332) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025499227553884) (lf 9395699724) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7896026202252887867526) (lf 13086916660) (lf 9003056051943247773766) (lf 7896026202252887867526)) (node (lf 565315) (lf 1080949679992766492) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1099000915765919782) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3424585) (lf 1062958370958917668) (lf 1597587)) (node (lf 1826967) (lf 1080983768276009050) (lf 1826967) (lf 1826967)) (node (lf 1941725) (lf 981902372551442484) (lf 1941725) (lf 1941725)) (node (lf 16175194349) (lf 7305541231908302716936) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624254603) (lf 3375485) (lf 8707755008982864412714) (lf 13624254603)) (node (lf 7315218445) (lf 8855337954478412857360) (lf 7315218445) (lf 7315218445)) (node (lf 135804116164807) (lf 981897974504915022) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 9002893888271801679880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10134659219) (lf 864780749122306076) (lf 14497136710) (lf 10134659219)) (node (lf 855784546461073558) (lf 9150512885654113337368) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942183) (lf 1004393986301149204) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 972885281047347212) (lf 1007727) (lf 1007727))) (node (node (lf 720660063086346376) (lf 963877534855512118) (lf 1099005866923688040) (lf 720660063086346376)) (node (lf 1630279) (lf 1080959575597154350) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 1826872) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326229) (lf 8117459186528457113620) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 93469628776486) (lf 10000375941)) (node (lf 10805813393) (lf 7379382255796850196496) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 8855337975369133785142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 74770549080072) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 119859854393379) (lf 129754318340146) (lf 10537246853)) (node (lf 131403384971431) (lf 7084252369413516525592) (lf 131403384971431) (lf 131403384971431)) (node (lf 1117012018962432152) (lf 9298276037806919712880) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9445854497302812360920) (lf 8707908112678497615880) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 46732801187861) (lf 107214061076526) (lf 972886384317087812) (lf 46732801187861)) (node (lf 11511308769138242404404) (lf 783712102706954268) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1925315) (lf 1098983322371915796) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 8707908114877520871436) (lf 1958111) (lf 1958111))) (node (node (lf 12550627475) (lf 1080971125435793466) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 900815588623450158) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 14765514844) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 9003056024455457079316) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 972886382303821862) (lf 13355901063)) (node (lf 1368103) (lf 9297861653864642740240) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 900825484228100160) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306045013) (lf 7305676339897124077576) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892706439) (lf 927848735286345744) (lf 14764703800) (lf 13892706439)) (node (lf 92487031301390908245950482) (lf 9150368770466037219352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191345281055680184474) (lf 14966390792) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 118756651335692) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 1116988376039227438) (lf 8707854102468317904964) (lf 1677910035)) (node (lf 532543) (lf 7379535384781250838556) (lf 532543) (lf 532543)) (node (lf 15906709733) (lf 14967046180) (lf 15906709733) (lf 15906709733)) (node (lf 17249018049) (lf 9002758786880050085908) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 1116998271643877440) (lf 86322065875085) (lf 86322065875085)) (node (lf 15638012101) (lf 1116992771199516724) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091627) (lf 1062957277017636932) (lf 139104396091627) (lf 139104396091627)) (node (lf 3309875) (lf 11945787428) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 15838576676) (lf 1138821)) (node (lf 10551816850932691550222) (lf 1135020368882270286) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15772377291) (lf 1080973869248479284) (lf 15772377291) (lf 15772377291)) (node (lf 16040911023) (lf 122610312216668) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268844169) (lf 3309941) (lf 14496907306) (lf 10268844169)) (node (lf 3959808043) (lf 8855256889685120040976) (lf 3959808043) (lf 3959808043)) (node (lf 12544308438262509764628) (lf 9298239982621621616704) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986667575) (lf 108860778528776) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 981891931351760920) (lf 1098993765584617528) (lf 10805715085)) (node (lf 11363716797751741415444) (lf 7379562404179991855128) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 138553297944732) (lf 882810539720867852) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719085) (lf 990868890009927692) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 131948911951907) (lf 8707854105766852788298) (lf 31337759285257)) (node (lf 1614019) (lf 9150566931048665137180) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1044940128319766570) (lf 15503777959) (lf 15503777959)) (node (lf 3326217) (lf 14496727060) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 990907372917112868) (lf 1409359877)) (node (lf 1318945) (lf 1135026965952036954) (lf 1318945) (lf 1318945)) (node (lf 14832672909) (lf 1135026961187029044) (lf 14832672909) (lf 14832672909)) (node (lf 16175177961) (lf 9002641686692668473352) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624369291) (lf 3539325) (lf 9003001993354556440618) (lf 13624369291)) (node (lf 61026049810471) (lf 981863889644453904) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 981902372551442516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259515496) (lf 9002902895471056437256) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 927848736091652124) (lf 129755928952906) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1116976278525345816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876579) (lf 9932627988) (lf 876579) (lf 876579)) (node (lf 2105595) (lf 972886380558991372) (lf 2105595) (lf 2105595))) (node (node (lf 972865490711134344) (lf 1135007172595253302) (lf 9003074078436385194076) (lf 972865490711134344)) (node (lf 98531217821732469624815622) (lf 9150404811357684154414) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016101) (lf 14497079352) (lf 16712016101) (lf 16712016101)) (node (lf 3490073) (lf 9002920916466635718676) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3473751) (lf 8707628905994274553894) (lf 1543577607)) (node (lf 12953329809) (lf 8855121781696298680336) (lf 12953329809) (lf 12953329809)) (node (lf 16174932169) (lf 1116992771199762486) (lf 16174932169) (lf 16174932169)) (node (lf 16443662515) (lf 945830694041714696) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973575) (lf 783715955024183312) (lf 8560172053591711318066) (lf 1140973575)) (node (lf 1974447) (lf 7895909108658213191704) (lf 1974447) (lf 1974447)) (node (lf 51133398278171) (lf 122608834625599) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315186392) (lf 81373255860236) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 83418980840614172431630340) (lf 878304193596047406) (lf 972888583340376132) (lf 83418980840614172431630340)) (node (lf 11584834533905444192282) (lf 9297942725255005323292) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8929278100447367282850) (lf 122606955348004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 801722100888141844) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 900825483422728227) (lf 14698373275) (lf 14698373275)) (node (lf 57729259970569) (lf 963865983540953134) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 15839518828) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 891803990382395428) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 1044953871946678310) (lf 13745036271623)) (node (lf 10847144907794593103878) (lf 7379481334988652527632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089988771729391762) (lf 9298059838636526469184) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389300) (lf 801715504221143048) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9346855575561) (lf 1080953530431176720) (lf 891820483057057848) (lf 9346855575561)) (node (lf 133603213598867) (lf 900803493190074392) (lf 133603213598867) (lf 133603213598867)) (node (lf 1810525) (lf 1004411577682149384) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 91268860657676) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838659603) (lf 1135002774548742190) (lf 9003074065242245660740) (lf 5838659603)) (node (lf 1581247) (lf 864776895999770652) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 129757338239012) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 801722101290909716) (lf 3187075) (lf 3187075))) (node (node (lf 121506840682645) (lf 927851485340483656) (lf 121506840682645) (lf 121506840682645)) (node (lf 128106595131529) (lf 102260219002932) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484325) (lf 1004413780866187334) (lf 16980484325) (lf 16980484325)) (node (lf 3473719) (lf 1044932977064558628) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 118760409694244) (lf 1138823)) (node (lf 1564833) (lf 119859854393428) (lf 1564833) (lf 1564833)) (node (lf 1810635) (lf 981897974504865844) (lf 1810635) (lf 1810635)) (node (lf 62129856946281) (lf 1062977068226936936) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 3424633) (lf 134151828045866) (lf 1138699)) (node (lf 129205167022219) (lf 7379562399781945344016) (lf 129205167022219) (lf 129205167022219)) (node (lf 1540278906820018198) (lf 981894675970031688) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16712130743) (lf 120955406614536) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319057) (lf 1135014318682636312) (lf 1099008059235991608) (lf 1319057)) (node (lf 65424767508519) (lf 8043645190834743672856) (lf 65424767508519) (lf 65424767508519)) (node (lf 23623368796) (lf 1004418175020449804) (lf 23623368796) (lf 23623368796)) (node (lf 1153060609606975724) (lf 115458116829196) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450345582600) (lf 138549404860468) (lf 1098997070428012626) (lf 10330428900450345582600)) (node (lf 1613893) (lf 9298275991627431346204) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 12819251250) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375377) (lf 134150351650836) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 127557845188644) (lf 2483134469)) (node (lf 270365) (lf 1135043456478969976) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 7379562420672666271798) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974509) (lf 7305577260705321746440) (lf 1974509) (lf 1974509))) (node (node (lf 1140957195) (lf 3506559) (lf 882803388063350834) (lf 1140957195)) (node (lf 11142328850567594819598) (lf 9150566924451595370512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 136903762043081) (lf 1117012562409111636) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872528070710125199416) (lf 9002956938666584981512) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161436819) (lf 981874339434151964) (lf 15839461484) (lf 14161436819)) (node (lf 35737953558553) (lf 9298140881439586730008) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 1004410478975811604) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 972888579582279692) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 900827140340645946) (lf 6107144219) (lf 6107144219)) (node (lf 118210990497927) (lf 9297996778346138517550) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016073) (lf 13154902084) (lf 16712016073) (lf 16712016073)) (node (lf 3490077) (lf 9002956945263654748180) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 14496874534) (lf 4765048839)) (node (lf 319523) (lf 702640710196887568) (lf 319523) (lf 319523)) (node (lf 1974417) (lf 7600923351756606799930) (lf 1974417) (lf 1974417)) (node (lf 16846315699) (lf 1062924286098178056) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 819744752043212816) (lf 9002956961756329164850) (lf 5301723143)) (node (lf 1974465) (lf 9297861658262689251352) (lf 1974465) (lf 1974465)) (node (lf 50033349713947) (lf 860264503768612872) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 8707529812508821061644) (lf 8389615723) (lf 8389615723))) (node (node (lf 86321931657349) (lf 927848737299611694) (lf 8117513256112264724548) (lf 86321931657349)) (node (lf 138001260109995) (lf 85767544537116) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 1826852) (lf 7047258181) (lf 7047258181)) (node (lf 1056889) (lf 945837291111481364) (lf 1056889) (lf 1056889))) (node (node (lf 51129505521677) (lf 927847087293972544) (lf 51129505521677) (lf 51129505521677)) (node (lf 128106595147973) (lf 9150666020136072118318) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 909834889686761540) (lf 15772246187) (lf 15772246187)) (node (lf 3359023) (lf 93462246801444) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760533807327459983364) (lf 3178857) (lf 7231925411090868355114) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 9297942718657935556624) (lf 15503581351) (lf 15503581351)) (node (lf 64327672045651) (lf 9298086860234290741312) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187076642734132) (lf 972875385174114312) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1224988445433233416) (lf 878287699444989976) (lf 1044942872669356088) (lf 1224988445433233416)) (node (lf 1089973376418857106) (lf 1080947480969248792) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605909) (lf 1099000913752653832) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298289549712696230074) (lf 7231889365801174908940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893319) (lf 102265520603188) (lf 990910678565617734) (lf 10268893319)) (node (lf 1581121) (lf 9298023790048298139676) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 12819152934) (lf 7986815079) (lf 7986815079)) (node (lf 3260675) (lf 972875385979420692) (lf 3260675) (lf 3260675))) (node (node (lf 8117288054694580748428) (lf 981894683016511560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128107668906121) (lf 900825483422728244) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211047) (lf 1062972120894373958) (lf 7584211047) (lf 7584211047)) (node (lf 3359035) (lf 108856349229092) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p35223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a661ce9298a4fb099c93e520d8a364832915c2692455486e1bd921aa5df15c434352ed83364bae43687b391421eca3e2c7c5042d4ba628292c6a5cf01141d352e5a4d60e9a971c5470d0d216643988588feb22843fa52e1839607f296fc67b112f0e9c41088969edf048c8364f6b9ed63dba96ec2c501620a9296dc641112d4b662ca858d0da14b5e2f785f30aad0196032807108014b560388597079903a607680e900610e9e1c783a6a5a70dec34f8181066541a63b285229edb3db424384831f4d3db67dc848f22b911de1ce84769ed73dac7b6848f20d13dae24384831ed54b4628392c6a59f121c8af52cd891e121c8b048538ebe4b14232885d10be22ec459886910a6148c105c20b09414b2e3af8507256e4b2611f887503ce1f0640b87c0a58f092c95652c5838a1ba4961c46509c54b0612981aea57f1bcc1b2523d818648f40f2528da51a40747ae848120410eb602683ac8c1b146c263460b8c1a182c2ab52bd86f6060419752bb8ebe148c35b92b990da227e450889ea56f08fc2838522a56b38ec71581e11d3d4ace16182a2a3473f2c8b88485234541ce39c87410e3941b61c7804502ae49ac1d344778cc211da7b7cf6f20e6121483652b19aa2384c2428df488ef04fc23b52af880211141e64f1f9e3e3b5c2428f1ca55b1d94291923723ad4aae1cd85df0aad4aa6027920086cf0de41b352a78432088c0d752a5844208bc0d752a3a52a09341118200a54304d423c529fa06a11f480f529d8a36132a94dc30100620a6c0e98368a533146428d8472a52f16542c8875285df098c1775295849a06ba949c39d026a11da948c6f306cd4a3e76084811d754a369468f5f08fa3d8a946c48b090a40da917c769245d4a2e3b5838aa5130e7423b52878b02016c2d4808311061e564338794a3f3094c0db47dfa3f21f7a942c0d9057d4a0e127851524fd0da61bc8368a5030de43798368a4ff072c101527d8bbe02e4153527b8eaa19b438652798abe16a293bc6170c26155a1d1c38f074549d6200844b07993c5678a916707aa453a8c0d1d108013c561eb83d323013b7656e80c314b12fbe78a81971db92c061eb855f074d2bce5878af316022f9c1a58bee96030cfc1a18c0a95e72c3c5808af306822bd2939c7410e6e1b5a938c183097149be10c8223036149b62b283a89043219c41047ad8432088c0db464190ce1eb2319c6410c661d4a935c8230f5f20243d752699d7a3b342418eaaa4cf053c0f352658ed61c8a931c60306ea036415e5261916222cc445525f8eb20e161b7824b0709497630185e90c4d496e3ad83828a4b1d842925259a47e1d9c3a952578732147428d83cc8fd322a43f441b9837215ac2b39176837340942b19026836b06d410d81b8a4ab04fc23d432586e60c9203fc03b074a01fc929c78f10350e1e1b78386a4a300ec1d2524f8a36061c01881c70469493645d87dea49714940f2924990d61eee45987baa48f0954922c183036d490e3b08601088618a4920d1f9107948fe37786ed0aad48f61088100a4771bc42898722a473180c3145237902621c64398870870f092c1c35235809e473c0185233830209540db52318dd207141ac522f8c161d4a916c51906f21bf43a9522b8cc204fc17e42078ca2155c34d868a840b081410c8206a453158413652278b0a017c1db522584a60fe40db5223810222ae3e7878f91561e3a36cc6f30ea51b5636c87390da9488612681b2a43f03440f781f50469487640e88859136221290dc6a9031a0cca90bc0ab242d20c641888a91031486601580170759485e00f80170152044c04e9215834e068411a52138ad2011424783a8a423197c37e82fea41f121c0928158a41b1aa40c684b8a41708fc10b85230f8622ec43452098fa21eae44387aaa40f1b043638752a40b05cc349819d0d7a480e3db8873114905ae37884f082cb05ac00c8164a40302b406851ff87f217048fec6c50d9a1d4a8fdc39707e60eb28fbc0ad05860a928e7c131025e08d2003c583000e16a43ebd1f70fad1c9e28e8619089d1c9639287370e4d1f7613491ce8f131e243ee482b90ce20aa8fcc8bb1111209645488308eef1ddc4124007800e00042c18276a3ef22a443f51f5804e05a2425c18304691e063c0884a910316041da477b8ef622023f6c7810fd9209e3bd8826a3e70e5c1d651eb807600e401a803323d63bac77891f1872e0fbc1d651ef8eae18a23ecc8ab0fb147b6313878b911a1e2c4378526907304cc0b447858f0a20e28f5ceeb0ae63bc28f4c8a90fad479e09a8168a3cb04148f1c86f0f47223c3d14187830e062c01851e18312061401851df82fe05f401851dd8de2073427851db81b2040a8ecc7ff117622ba8ebc36f0709475605882c50551474e09982fc8d1f030c07d46898d1e14fc3444b0f961e474c1a4833d1609474e5878c4906762c8a587c34706720d1458751d1879611441e651cf8266195c17e51cd8436088c10151cb849a06040db51c98e7e1cf40f881f70469471e10e822504054716244847d222d470e1e883d71d6146fe132854705ea0a228ded1bd237e406418190d0a3831cfc39b81cb06cd46fe18383111fdd46f67fd90bd061643d248dc345068e246a8ddc06900da08d271cc04f02d138968dd8e25006a00e47694e25a37638e401f8e24a37700dc01e80431c4d) (ReplayFast.packedGroup 6 0x2234931938f02014e7639c87410e454e6e3508752a733182422053978dee0d9c9cac65b0ea54e4e30482bca723094493f538f855e189a9c6c5a90ef61f3a9c5c7850f914e262ee82a8a70f1bec1b44bfb81b204025b1cbfb16c54d763a482d0a61b1d642914bfb95222fec6058a9104764c349564bfb84760b7c1698c3917621d8406180d90c064d7492d810117f6178c2f487a3187a21bc379852509ee49929c2c16b24564a429c1c1bd0dc60d6a9c0d22b06cd4dfe2ea82a2a6fb15e48f9484b8a36212a9bdc75b23ae1c3c44a880ca6f3057c0ae8030a6ef0b5c5d85375852e0d6a9b9c855094530d603d8102985730d427c8c2aa6e31bc49b7c1cd26614db6124807b26d7149c975819ca6d3180c9a3536781864d729a3c763268d1e863d987a0a6cb1f54411536380f64d86082935fa3c6149a9aec0d9052e0404931935ba49a1e7a9acc22b035d4d5e8f08334a6ab038422153538bd2496a9a8c50924914d3e37e84f4a49308fc0618525249221bc10887a302014d361d8869702f6128a9a5c18106654c4e3009312a6930364991d1d7264604029a3d32b268b4c14313534383ae13ca3e2c7bb0f891f063e088b6a6830714374835a9e073c0c15890b48f7b07a43de8100a67f034c07d42f385e60cba99ec18106694cee0b9819ca6731d6c8eb5337839a13ca99ac60108814cce2cb83caa66310442795249847e492298bd31708814cbe20a80baa64f1d5c9938524a6071b8c45c8603052e222492687ff26060af2996c4110c57075c37e84f28c4b18ac3958624a65708f4994532790d621bc44a888d264d4ca63b191d6a64f1c3c3978626a64b0a5c15e53238f4a204a990c24b263f1d948eb931d90264c6e4388526a6331d948eb5317880610ea924c525249207a298ac8710fc94c4e06d8440a6231e8c081478b8ec218043c58628a61f2234314530d8a0e30aa985c1e92613492429153078de213ca982c81511251ec63dd87b08f6f1edc409530384220d6a961c1bf0dc24b0a980c52325ff21c44485251a4a2040a97ec83d0f3d4bee30482be8f7b1e8c3de52f98dc2138a97bc22b036d4bd6291870f25e7225443552dfa3c6040a959c3a5255f20843e4529b90f221a2943c78710d14a160308063046949b63c187c8a3cb4794292525d842e21ea92dc1010c4e49463d38892a49715a496f523d8a0a30aa917c0db020548a63ac85090a45201e4038874a44b04fc33082fea43f00540108168a3ef09a494d51d1847648f2580c04f243d23061cd92ae90a71a4c42948bf87aa4a1a45ec23f249501fe1c7807e8133026491248bb8ebe148a45cc75724b91a3e11d868e916700ec58048b18dde48ba456c265256522a61ba928491430dbc92d489b871e49b2447c38f24a122061c8888090e70974914486784ce47da15ec3750579103e1c9840e90c3091c8ed43b787220eda193c373064d09e612f827884ef097c13b427584be09d215fc375057d0ae61ba82b888170e4c205432986e60ca2160c37505810aee1ba82ba84db097413642f184c60bc2176c26305d90e0e1b7838287030dbc1c04817873247421d2c38f07490e861c783a087530e3c1d4446f872a11ba1dac391076911b61ca846c8f87205c3e14815902e2052403c817100d1f9e40b87e68f73205c3dc47a7902e1e9a10bc873042d1efe43987be908721cc421480990e621823d2c8730f491ede43987b68027202400947d590121f523cec8090f391e5e40487968f07219c3c1488d911e2232420c88f10811f8e44787e2909f228442747f191421fc242ac8a110a920be450882e912b22cc458485f9166217a426c8b310992006459880090f322ec43c478791761e1a42ec8bb10b9214645d8850907b22ec41e47ff91761ffa3f9c8bb0fe5221e443889490cb221c43247fb910e1fea375c89b0dd5218e44d8862906b226c41a479b91361e6a3e5c8a90f951dd64548774908f22a4423473591821cd243ec8bd0e6921ee45f873490f322e439a46eb915a1baa29cc87b0a7121de43c85388f9721dc29c47c990fa14e210bc7c9042d1f1e3e382168f871f2c10b47878f86085a009c78700251e0e3c180128eff1dfc009477d8efa004a3bcc77900251dd63ba801286af0dc41ab435986e20d621adc37106b510261c98408881b0e4c2064471872a11c296ec26725b941a61259068a57f0de495f43ad872e0eb20b5c51902d54a2e1bb928aa4e3146c93852ab84ce4aaa948c37925214a0e0669282a5430e74950452584921492978c765070d49563309254a4270e3c909521184d24842918c3712461489e1c89226a3f715cc8fd51dd8a264772168c37d05a1113e28e844e8543099c15042a584ce0a92151c267054513b628c84ec88370e6c20d51d384d2474a198c37b06610cd61bd8334866f0dec19b4473873a11ca1b5c37906d50d961bc836486c70de41b1428984ca0a22153c267054d475613391d485f309a417c42fd84d20bf223dc39d08f511d61ce847487970e641e544bd8a3612f225dc51b097512e628d84b8865f0dec197433386f60cca180c26906010bee13482fa85ff09a417f42a984ce0aa21e6c39907990f261cc83c8878b0e641e243c787320f1a23cc39d08f112d628d84b4896f146c25b438b86ee0e2a27ac51909e913c628c84f089df146427744f38a3213ca96ac39925a9)) (q (ReplayFast.packedGroup 6 0x37f41d24ce39afe0a2c6b08d5519c600d46824d61a9ae3554a758d609aab35546b28d61885a35826b6c3ed23e535566b68d051aea35cc1578d549ae7536c6bf4d6d9aca10ac6b04d65a96a35cc2af8d7f29620a2c67a83a510361dec411879710321ddc6b28ce300b61604a3c94cb076e1ab40c88499099635b26fed4b51afe52c41eb83d31bf953c632a9288a9df0c4418a8d32a9db09b49b283a4a9d7011c01d8ce2a9d330fc1a18c74a9cf1b2c2e054e587a6532aa71c31104d9538601d83a724a60202a6fc6370b81537601d882310361e5c3bd8083068649e267ac3d107ae33d2a6dc37906f60df4a56c2a3295a0a82a6cc3d724f1535e1458d7ea9ab04b43ba54d386f20dec0998300a9a3044ca67c04b03560fec04e54cd82e650a4901d20303353dbe2478f6ea987011ca61826ca997016c04154c98d6a1fb2a27c043032e513aa63c54d0d0d52fe6ae94bf060636b2a62c0150042059aa5fd4bf1b3d530e3e7877b28f14dde9bb826ca983016c0cb8082a97f0de41bd837d05f60be42a38df380420a226d1c37906f637cca458da2a97b02b41544ce9851633a2a5dc545051152e61ea87d31042223aa5bc85910f54f0e9e185a8a96b0a346bf531b8b9a102a3fcd31b0ff14e362b0938d10e552ce4138778a413048c1849208a9630dec1be94af8b2e01c414454ad8a8a007c14454ab86fa0ddc31f94a982320b8aa53c7d504d9529635684d0a9471294a50c0670795527e05385cd081952762bc83f1075919de3e888870ced526e32a8684a9330de41bd9497827e198418051fb80a247eaa4ac37d06ee524e32182e2a9231f9c39a548f86f20df4a42548d86f20df49bf52db82ae4b6c33d548b8cae0beaa44c1fb1c71521e32a871b0d19521605682a0a907168c3f6520982ae4824439548187aa160402d83b6a8ff15e41d6547d8086055ca3dd20904d951e61e8858124f151de1be837705c551d62529292a8e712941f394718b160f2aa37c2910dad51b609a816695fb2bf427d8b02a8d715e4a34c3f50759519e5f48af7067e2ffaa32c11d0139518e025857907ea47ca1fbc3f70ae60eb2a30c6552541517e8f1923ca8bb180c313545b86e21b8c43c54598ec64c8e1239322a8af092c1248aa0a72b197c9ca54558dc61c3aa29c6930d6d4f1e2cd93c708014e660709398a8a313ec37092298eb208fc9e99228a7cf092406d93e70a4d215e066824f0405210606d885710a2210443484430e5648f2a27c083289b22ac136544b80b200ec0419253074551260b9875f288f0914a22c19b0f6621b429353d58eb24f52a21c0e301ca00c2a20c75909f6148aa1fc76524794e8e12493a2864f1a5c0bd8326a87b0a5c9c1543b8a1207a2a1cc1730d261282a1bc6010c4d48d6056826724694c2e11f81bf09fa4c2aa13c343284d50d61a1943382e21a5419354318bd21c42a17c18d097950b627d8adea8571b8497a54298d261ae2a13c171283d50960e381fca84704f409c8234a843080c93f81c9054d507e3af936b848a4daaa0ec2430eb60d141c1541b86f2072c11a541983960da261cc07b187130668df8c18a82f1d842f486e109f61c3aa0ac27b05a14cbe0e480eb265d504e9ee91bca82301440b3540f86b650348eb531984960a5c37481c526320d6ca06c8011019502e0569406a8134f041d254078baa0a92a02c24b2631500e37481c50ffe0d6a9b8c50f26e150060e59290a7ff0ce454c53fd8cae1a2a9fdc1ab05254d0e20c81d726860da29fcc0db04764fde91493f5a3c604023e3c7c702014d7e124935f02054fce02480d0a50f05cc9438526a7e3016413c53ef80f606729f6c23f245148463a0921106654fae025809ca7d3061419753e788824f96420886ea7c70b9c91853e185ce0d629efc505048a4f529eec13305f14f6e0c684baa7b3060c25d53d78a0a4c9a9eac52327a74bcc38653d181b603645ea4c0b8482302a97ac75925e94f3e1ce839b09dd106620c81d509e54f3601081608f631ec40f153cb8eae08ec2f493738186496a41fd373107d4f263e18844a78f01d408153278bd24c9a9e2c04f01a14f0e3bd8876a717110c2208581271610329e0c5a9277f1dec40d539786f24e5a9dec04b250a00c29ddd1411f2e123c89253b9a5e6148a9dbc0e1052a4e4a9dac59307954cc63789330a76706ac0b253b18a7a15343455343854a0a842ef9342a75f1b6c1b453ad90aa21b29d5c6f327530a541b453a78ae21a2a42fc85f10d54e968eb81e90f7e204a9d1c0db02014dde9b283a69817180406d925a9523214443485268fdb2a4422f8c0a8eff1fb43bf523b8fbe189a615c1c7039200c2605cc2b049648ec6054c3982e20672615cc3926ee48ec61553778ec24c7291dc2dd1521308e0e6820298330cac17e47c78f461f1a5b1c1cb25012a465b1937715222d8c2298c2308b63064321863f049248ec91e876505be302a91ec2490a4d48ee30480db10d221bc926883d0f464e4c221810102060abc1ea9148987b4d7c0804bb18492149c1248875102a4c625b1cc390ec22ec491e8c3d16c62a44124931d18574c646054b6396c609443b593a3086648ec61553a389ee080c0e68c2a833f149c975819e97632ec4548824905a64ab460553a18af21a2a5d8cc390ec22a441248bb1273f149c9c7c60301b221a4437924d0f46) (q (ReplayFast.packedGroup 6 0x4742304cb78e7a1d2c1f688658da2183224dcdd31a76126c6e88865196e4e2e23e8dc099bb146c0d583fb099132dea7e8dca90cb371ca7e886509aa372a50dc5d50bf1219605e843b0aea371c05194fd196e37942af80410752206440f882510ca10342e18a1b0a1a1c04a9a4cb79b82146405e8dc7044208a42af8041075220644128cf51436080c5c64a1b9b8e172428c80bd0876178c0ed81df0a122e4c2fa8cbd10531d848f6464da5fe189a24dcdd30af201448f983cf08560fb41f883db08ba116c70294fd0726028c70b8e0b0936386467e8dfb0b8a00d402d858119ea193441d8829076e11a4a9f80128c9b20d4a9b449b8146146c28c851d09aa32bc50d8cb7156e32f412480db0c021d846fd83930936337470c85270ab61714434883d10f219349c5553f84ba35baa9ec57928d24a94a97553b89aa09caa9cc13305fd54de2e28cf5056235aaa9ac63f0bf11e463c88080aa671f0c43a8520aa63017c2c283b4aa5f146c1f684c8aa5b4ae435e552ba5da148a001c5c510921e0441a881f081a000c44d552980ce495aa93c707198154962bc952380a235b2a90c0bd044208a428c814103c207fc26a84811719547e117851b0e96147496a83c5066a54762a382fc9bc7378c4114b938a322e4c27e8cc0aa37146428e95198172177c20d55178266545632b82feaa271c0428b40df803e034206ec0dd01be1dd2a87c5192a1d544628d851929f150b60998166967f50b427e8509167d543e59984fd15a94e4e0709392aa1b17d4230550b88661c8aa84c3e929ed541e11f926daa02148a664c51b0a3213ec2828cb69977146c28c8cbb09f23322935d26b02a51e6e092864924d91e463cd8790aa0b1d8c3008247261f4c3c1c155038ec21494a80d2ff0c514c3e98788109817208c3cb8c0b299553fe28d851929f553f632a9298a9f704d423a54f9873a495268dc31504d9302e40d877b10461e5c40c87770b02388402d85a718160202684cd1b25aa3422a7bc067078d1c463ac8710a9eb2e4ca79c4fb171953be37e81d706d14cce0389332a9d7141433588bb29bf4ae435c542da85a2b62a6bc76d0dad1b663b486d8a97f157c230861d074252f69df85a6a96b508c94454b180be09da67ac0a319e952ae1558e74a953162c1e454a78a9a0a9aa45c6f109d9521e161940681430e5409580a10ee951ee26893a50eda1d4aa17c1cd09e94e96268869d09914d962c1805904ed48160518e1e9c4316041ea805b0769387e2e2840a9c230f548c14dfd8de61c7a6f7c58327e137b63ec87789bc71ebc0ab4ddf8d5250ba6e7c03f007238b26e4c26d04f21f643e74dbb8ada368e023826c9b3b15ac325826d05de36663f487cc9b271e1c4054d7588a60b8a6a2c23d274934e61be83770c8652a2678c56d008e33c2692d47b02b109ce096864f08e102966ae80a51b7e344c139948f1b2109ce6ba80470ada367c69c830904da1f341c78d251b2209cc242848b091e37246e78d451bb12fde38d82eb8aea1a32139cce304be0de41bd837d17d62fdc5d582eb04e5353e1eb80829a8b15d4a434d3d914e20541c14d278a7a531a3c4c789104502960528d5c86db1dd43d44299832e0f5c83640a585ca02942b6856b1b45029605282991a4e526469e8485091e0db47084d3d808e34f418a826d0fa620849094d3d808e33c41bc837b061e0bec32b8dba9a4f52641bc837b291635140238d4f29de120c6784d17808e0c3c678cd2704d920262c58d328b8f15bca6f436d86f20deca4540a58532171ca4c82e51bda378c69e80431b2652546cc8cf104da19242438125072a338c12f836d0f9a1f4c3e888470c82221c2378471241e055c33d867d0d2605cc3708503037e08e43aa86bd240a229402c8809042e1dd405284e499e303d40218d1719e2338a6ccc2e51b4533c613687d30f2a365c0888cf09b2f01640cb807c9b270c546d1429986f20dec9ee427384e60a643e54899a94e22626bfcce31acb09bc1494d338c861702694c0590105171e1bc837b27ba171ca4c837906f634a46a28d3309063592699c37906f634cc6b2d48b1a9d34cea4c8d450c9253bc02388730fa2221c33d86b51a6534a62e380471a5221cc3e98821242635926b9c019004251926b2c04710e652641bc837b1aca522c7084d658fa620846aac485075134a61bc837b06fa0c5417c82fb004e153432b82a91a52367415694ab1c41349e3e988210751171e172837906f6171c9ee8da3062a34f22e3d4991bc60e5468b8ce30b06097c1bc837b06fa0be49ee82fb004e34f4323854d00860aa44398d930f9a1f2c2e385cd1bde109c6ef4d2586f20df42ea94bc9a170464a3b4cf589aa1032674c3d52995338e6748ce31afe536c67a8d0b05560ac42158d989a1735fca6d8ce31a160ab42158d2699eb10b4674cd7f19ea34946b28d7f29b6338c1558ce89a4b338c67a8d7f29b635cc69285611b2e35526b9cd170556364a67acd7f051633d26b0d36510e533d66b08d731afe338c6928561296233d41d28d9790461f546bf8d6119c63494a5f88729aeb0ab46ea4d739afe536c6718d93055a10cc6f74d658516337a6b0cd7f0516338c01c803f008e33c42168cde9a4b52d46928d610866387a6b0cce3296a35fc1568d609a4b52d46928ce3296a35fc1558d61a9b6365a6aacce30072) (ReplayFast.packedGroup 6 0x12146c143b5845e1d2c19985830b0214a42be859b0282017407c8d091ada06440d58cf7007209b43e987951b0e36141da8d8d07ae35f26c6c51d0106021c02980f505120b5c23043b58b0616042be859b028203e40c881ab19ee00e46c38d8500ba34241e7808300a60a241618d95055a10cc1da4d878a3614741e29257079e014c0414cf78a36147467b92d519cd35b62c185810b36050407c805d1a12146c6b684c91aee011c01c8d8307ba518c67b4d77879e14a413687d3104235dc6bec42d1b0535de29483a49adb166c39e851b0e96355e36884ca9aa7146c28e8db325aa35f2684c51b0a3a34226a6c19102cd352e02781669a63011c9bb47d78b521f5c13b40f98a36147407c4ce1815a0a9266dd4ff1b95336623e8de699a736bc1818da0905b1e5c4164cd180ba10cc68a4ccb808e53b265fc047074932de28c851d015e106a64ecd4729f234c25c5c70307411e761e88de68f2309248f2478183564a7239ac2fd06d51b9e1a2819b0f6e0e0a359c6b31739172617085f880bb017421086e70b920174a8d82af1aad1c0e9df92788dcf17246bb43b58a3614742c1858107691abe01381608b930174a8d85c90d5d1ace27e8cca8d5f0ac41558d9a8b93108402e45a78266058229bc3d7111d13660ed95128937076c28b43b59bfe4b546c6405d80ba0ed46eb440987ae53721dac2b11abd0176217805c82eb175415340f98b0616046a992d51acd03de1258765070648dc834405d817a374c28d82210452147424d80f71a96350c66981ff1aa20e4c051855d081234fc020848907522064411881b23d220943cb879d0ef63524302805d081a14dc2e485cb076a350496a846d1a5e338402c83d701f21dd493c808304f205d435786b50d661cd40cd43b59aa2352c69f80bd044208a40ff805d1aa2352c69f848907a202f4110822903fe14645c68c9f08ba030c55b405d8c0a12242ae80410752207c44388190eee0e4c669851b0a32135426c8d47073a495469882630c96169c35786b30f961724202887b10b21b9c24e84a107a201741da46e78a36147427e8b8a8c0b146c28e85830b0234bc96a8d408b4f192c33d83071a69135e26b8cbe881335446e984091a9114d6aa484d789fa2e42204c55d0812351c324847f07da14d46a0858109ad14d628d851d078a15f426bc011085617146a644098a36146494c84750a7e077e00c8d6c83bb1cf43a5886481ef374424d80f703ba53fc65b8e1b0e8a1cf428c8e0b08fe1354215871d2a4e38620eeccb71c0903de6e8849b1ba654fca7f8781071e157c02081dd01ee380c703847d0c920ea440c81df0f9609746b441df8a3614742c185811b0e4b546fb40f78082374c2af838f29fe146c28e80a309ae336c70981df09120f5c45980f71032208c40d877723d220943cb879d0ef6103420580f909b210246fc92d51b12160c02c8def04ee512c2d485a70d2a180c0b886b32a8d10262c0805b087e102226bc04108fa33d441883a883bf374c2af94ff0a36384c67d8489035611b41d48df910361dec1fd84cf0d5a51e20eecdd1093654fc3c08dd329fe14b40ef8e031c26028c2e285c90b96383c0ee870319f50776020855f09120ea440d877b10461e5c40c877729fe336c28e83d703ba03d431f846107c237e402d8409876e16a404186af0d6652dca1c41dd891203dc020855f0752208c3ce80f907ae206c3bd8cdb018a0774a6c94e10d5e1acc02b925c81ef0f5c2af805501ed077e29a8dd1093654fc3c080411ba6157c23e83a91032208c3bb88470f3a102466c8e0719a233e41eb84d708e2003c005812702561b9c30280f903be03de07b94e083bf4f2422040f98082077c07c80c48dcf146428e8e211bba327226bc3d719b201042af847d0752206c3bd881923d21ddc296851b0a3a1b9c26b87911c4237dc96a8d8700b237bc13b944b0b5253842d386950c0605c435980f701f249723c8ccd90f2137761f08df68f23181437380410abe11f41d4881f110e14d427d86750d5e1acc43c887b10d21e44106852699a3126c381953e8f23210c22047358f721cd2381c3fb03561cf428d874b0f2111b628d851d2a1110266e8849b2a7e1e040208dd30abe11f41d48819108e14d4296873d0a361d2c05184d508da11c400584091af21c0c67f81ab07f61e4636884ce8e07206c3bd88230faa1e5c020855f07ae536443985a70f22020c3ae83492999102629a849b1ba254fc3c0847d0082374c2af83a91032211c26a8471025611b40bb812100162094051840910361dec40f888710461e74296870319a253646774cd18abe0ea441187970d6a33440c88d4f19d5334635986b50d5a146c267845d079e1464a248a5501b60924293808310d233443c347038146146c03a804b0356377433a870302c2076c0628de181b64d7a6eec6ad07f6133a3c0cdd31bc237d4aa586b51b61004626a839319ea20dc3c287810f9200442384d838a3614742c185811b064b546ee479183be03e43c880c4aa9737d4a7f8de508fe135439e874b0da25522a9fd53f1bcd552628c8cbeaa8f136c26c925caa7f1d2c24d873d0d9e37446e98e1b2a7e1ad46dc554599fa550e02d858107a2157c28e94bf01ea53826c5c51b0a3a362c96a8dfaaa83146c28e8d8f25aa3802a9fce1b0e8a1cf428c8489197e13ec3908cc6aa6f)))) (q (q (ReplayFast.packedGroup 6 0x148c9f2844289e307342784d09a2fe45ec26a917899f315242a085c099ef01bc1e34cf38446086c0ff4ce78bae106a66ec5cf0ade155a66dc51108f133662c783c899af01ac11a4cd585020cd2668c16703fd32de244848f1f9130be9ca82fe922b090c0cd491384ca0e642cb923e90c713f42914849922624542ab450d89aa54ec286886310912cb62838fc095232a445968c03028e2c6a596c14f02922bd2548cacf16b6052c5bb46118c22155a4c9c0d927ea1492442c5e90eae189a432c0db0c02110a42dc0ad054d2076128838a8c0b06fc302479da58a217c290478184925102302c23f03d1170e3af94288b57192c17745a58ebe0914548943883bf0f44973400d801a077ca7e85a51a42382c214859b00ba385ca90841d1c09169621681df85320ebc2cd800d0b4a077c02e8d3b29fe36042d5828b080116ae6908e0b0f3a015c28e84311c2e3364aa194bf022633f20efc1df051636020efc5a5001a0a641d7859b0802077c0069545053116960068de68aff195c343453180863492006c00d1b8211ae30285792a4634ea006cdaf001a166c235805d1a2911ae14c83d10abe077c02283a710461f542998d5e801b0a641e8855f29fa003423581df008a0e9c41187d50a6235ac299c30f04d914c600694fd1b6911ae66d8d3a801b166c006846b19a2375a235c04505320f442af81df074e208c3ea846b08ce357a235c26d1abd101e3af930a801b0a641e8855f00ae147400684071a7601141d388230f2e1f542358d5b023252fc1fd94c119c911ae1368467861e36ba203c3d10abe101c698846700763374672446787a2157c02b83a71046206c3cb877b0b521ab494e8cdd0322532c672440787a2157c02b84071ab60e84411881b0f2e1dec2d4834919ba339401d94ca880f178c1e8855f00ae1d1439e804708ce0e9c40d877b0b521ab43918688801b0a640ef847d1a76101c0068d5f1ba2119e02781fb1072334a203c03b008e33946b881ab03f60592006c3d10abe0e4402b8519080e11bc3bb84670f9600341db84651325119e28d851908ce11ac617446f90320e92203c55f0b86171465b8d69298609b435694b90f0233e20efc1df0a62101c237830f1b6253f4294c4851b6911be20394fd0a62077c14c853308de37942408deb0a52379a237d4fd00861584242846f1c1514ce20394fd0a62158414c851b0afe121470594c30d5a14ca2bfc531008615840ef8de704da1694356857e8b4b1f3c3bd856100ae14742d485a5079e1874a9b457f8a3614ce265809b098d101e29881df080e37d418a8df50e7a1d2c2cd86d1299236c2203c531008615840ef81410532015c28d85190a3a123c9588e1b073a495423a92991b56048401386470a9a0c2420d8e0729861ab426584c7080e026c67f44078ac209741c8805b04da1f343bb87750f96101c710453183be14c46b1848f1af114c629894fd1ad511be6da814119f64a94237453183be12146b145298a52156c2178df08a5333cc01b8141254a36c4237d29d032e1ab445f41df83be14fc94c8579085214a20efc429028211bc0ef953d0a5314a470e84871c1914a624684811c25077e237851b0a32077c23a446f88de53f470b848d1c3511be70b84811c150ed639e851b0e964a946ab4351a9fa0504240953d1c150c7608c92a88533146c28e8298832b010c68d40f9890e19ea02bc57d0b06160402b8cf72a5215fa02bc5810b060654117851b0e9614746a9846f2a82015c69d80f9060615fc96a83350fba35ea02bc5810b06354c03a8141254a065c2c0858308de55046c583b51b060f5c01d831d0a5214c429985190a3a53f494e83510d5a121409283a7165a2ccc40c8823103603743d787970ef6054c04185ab037e13f402b876124150ed62be83b50afd18160a0953c8aff16046e2446f832a0c4407c43b58a3614741ee83c4863b146c28e8cd725aa335214ccdc525aa36020eec81d110a17b20cac5810b06362c2c185811aa614a418e9511032a33dc0ee8141254a0d4414c952f1b050a66092848505310d4628d851d1b124b546fc41dd83ba160c2c08d53032a33dc18e85290e8a1cf42cd805d1a76342407c8d6d02661f74027803903220c640b4826d03f61f443fd83510d5a1a24668872283bb160c2c0819519ee166c1da805d1a1203e401c8d7703b90fd62418df8876b1cf43a5859b0da206541a9c51b02824a94265419590ca0c742c083b50c0a160c6a9859b07ea360ca88858108da37e46738353024a335c2bf85290a5e14c42998d7d079e0e9c8368819104606540c988470f5e11c42378159094606fc42d87c301ba147460e4d7d8a361322432c31d2a2216042368df9076a18146738353024a14a42cd819102ae1eac40f83f50752360a1fac3f50e7a1d2ca35886499cf16042c18485090e360ca359540876b06ac6b6431d876a181418e8353808603e218ec0f9076a18142c185811aa614a42be851b0a3a09b43e98795063a4b542368ce7032e361a18ec5830b02354c294826d0f9e1dec3e887fb0fa61e5432087cd0fd20ed46be86050a5e146c66b8da702460bc4177831d1b0a33dc0cb8151253a13240de86ad079e16ac1a98087289e1d8c11e80d71b26475a6c2c5830b020a2c6c24d7d8c0a1d2c2c0873d0b360644952846d1b4e026c07c92090c1a1b44a7e946b1bf2) (ReplayFast.packedGroup 6 0xc247fd55b78496149aadac8950e114a663af86932531544ea898b16827f04fc23c55b39d260f4c88155b1ab6256cc5548349149956ce1a2834714b156c63f68a850696291aad7c34706822e82a5bc339176d4ffe9ff94b715514ffe9ff834706822a029ffd3ff0fd956b6024809cab5719b43388abc83c708e40a381e2aa270d245ff4f479e6e0f547a34b6996d2544aad4c0e105814466883911907a243ea9dcc5092771569e26890eca58b30145f98c07258a300aad2c65705f903960728072ab47016c02c906eab3f092cacf55a182461dd2acfc23f048a2b3aaced1651d820f4c8bf559b983613ec60a559995e643b2acbd13d224a0f5c74e559589fa141c64f544fa89e3022ac9c58f0789563629d958c8047008c00f80150502478403955438ce2550c59c46bf896a1afa48dd59312361fb41a58904ab2726244f88349121956461a5834715ed563e1a38c50a4eb49d42c78400ab1b14f430d558ba2e246d41e8918aab13461c1e9916cab0f02ac0548234ab0b005400b80f2ab0701ac1e44f158d260ec478a84a2ab031764152557f816a08d2abec485116536363718d8caaf7007c1e446eb8dd6218a905c4fd037e482a984c3431741364e28493091b2555e62ec82a296d3051c0a58b68900f1a248d84357847e06f4a26880706ad55de976820f02924b2aa95c7592a554f961d8852727ca4d52abac023079155ce04b818123f155c61a380f6aadf151c2a6861aa40705c434a9202aadb0d143f6556ba7fa0cca6ffc3651bfe0d9a3e0c1d30549142e28587c0aad30f8425e554d8eaa08fcaa65267837a499aa95c24502961414a9555678b9e17e2ab2c26504d20cc2ab1c5d919c15536284866d2a9a148a308c6150c2155863aa866b0d71557e28381490a424bae9758198aabb09f403952c382e2091419d92c2a4af168c92b4327864e2272aadc04f02c555660c18097098647e225ac39d073212d2aabc269073a19842ab52578682495aaaac30d1fe94bb6122814925da4ada816c6e9038a138a394d02d07a6408a35fc18709751aee35f87290d75554e1d78d14aaa3073423c554f81e608d2531c23f14c55536436886b113e225435c872d24f5552e05882a4aa934a2427a5547995a32943388c1aaa8b052c0a48b46907f03840bd883eaa8719ac3368afa8f831c343e081e6aa7f54fc5ed95418ce61fb2a9fc66d0cd62eaa9dcd3b928a9542644f88950cda542241fc3b10d2e20faa9ec4631bbd54ee0e6851109e554b62899336a407480c35c55298ebe149aa93c18d066d1c469dc8710aa4305ec250551baa42546c5b05521828e0524614551b82962e3a964d2c90a45544e5ac814917d520b602d9481105a0202a84c70b0e5a1ae2a76c73b0e921b42a75d2271f99537e3ac85050a4520fe41f8442a9bb0914a5f4cd1804e072466854d982e24daaa66c223066d1de63c78778922b13cc27681d125111ec60a387b08f6f1edc48a544d8ec2149aa1ac7610a3d1ec611c87b103353c5610984428ff31fe4a1a4ec39e2a3b0a80dc3d707aa406a03ed44d00f9530e1ae8234a98310b42bd54bf8ec20db429354bd83ae073c23c54b1831a0cd298bc021013946367a78e3507aa3cea767cecf22e60f4c8c64fcd8b0a52c2421c8711086147c29384f7041a4c5a7d9cfb307aa3f320f6cec522d20f4c8c141eb83d608240f654b9837a053c96554b7952a0cf454243278fe60c9a54cca99296e291c19e8a48a96f0d0c1a48a8095332a643f6833b14b1518ea3187ed17da0d0c57f5463a8c60d2419e8b0ca8c7316419d8b40a89f2c841a48c94a8931d7c94c544183ae0daa929d253010d380e7018288a877016492a54318cda537c29351c38d2a373a761cec323863aa2a15ceb71da20f4475753df848a1a540b8875f0a4e21b43d987f5113e346c0cd830d0d714f6e3c68080a7933eac65b8fcea77f052c5514317829619c418b53778eaa19b435c536f8ebe4d8e122852681bf005406f4fff9ffa3ffc72752278fb620ac91351dd802e47729a4ce6107a640c29a1ce59203e0f4c814533187a649527ffc3d31ffd4b9e01b8e52a587051ca2241e38336083c0f152b184964ac28a9c3d507ae454a958c765263a4bc2375c6e9253514e63758538a55b009c0685299aa5a149a943c27b0669497613d933ca4af1a5435e5255807649521f5c3eb00ce52a292ac0812413494c44751e5a572149a311c1cb06cd0db6437888d0c450b3e167861a82b30db40ac51dd803e027270ec13705f9385e03383c885e3192c09182f09c1f52f41d24e0d8f120e92702c1230b55380e00f82a49bff02d41524df7a9fa52d20cfc245033d37ae12292869bbb09049b1450d88fa14323cec4f90f3935560228d549b3b0c2c6ce4dcf8eaa53aa6d3c4fb2855366e2af94c2983301b460c4d958eae50c26c9c23f287536363ac93de9873090461c4d8b8dfa4d0a6c4c247269133762c38cdc90c708fc43149938492264a302c4fd0c09361e08893f28a67010c29941df8abe077a36cc3790db1332602083a89977332465d4d85848e2fea6c1c2492559140628092c2997f15b465f4cd5831233526c0c0471b9d35ee11e93389aef143c9984d718a224dba459c38f116535b628c91dc8a6f157c29b4d69a39e05a26abc04b0356059a6a9c6a927b534962c385890ea5346e34a83249a2b)) (q (ReplayFast.packedGroup 6 0x494243864908e1227644e8f8109063df244ec48f090a437a3f9c33d05ce1a5437187f3113a4dda3f9c7f30ffe5722914c50924510e0eb2b923707055a2606c87c683ab162c1e241d183aa0742b3fd67f0e155a1e12684d0ad0b168c35b568383ae4d3c23b86fd06cd5a0612a838aacff22dc40a91d683a30744018534f83ae4d3a37cc6f50df2155ab3ec05123e51abe00b86ae8d43162435085568c6318c43a954a387d2528ab3dc3e92cf3012c0d5809c8ccf199c3e5567783f64f12087c0ab2b0e485408795acaceb02b4018567380424a228fcc1350061193e32782ee811302248fc56718b8a1032204c58300b2206420491e927e146be3008507235d4eb62618084894751349d684a2acdf1a043418610a3770dec34f87528b6b01c4b3845ad8b6a16b42ab50a18d3a1b4280dd1bb051139b685090a507aa39b2394d66f20361ca2b38c597079159be72e8e5307a23952b36c6a5097559ae9ca82faaa8f551caa08c110cda328ab34d669144a290433889a0acd35504511866d131d55063359540accf197432c8752a03b11fc80e5037890640dab32c489091e3d8a8ecd1d906b5598e32986510ea507a611d80c303d113fe37084ff0e114dce11d9372a7a71d6428286730dc64bee9e9851e9b73038497d4db79b7236dc11a5661902621c491e565f8e661af2b2ec56f0b81596e34d86990aad4b5e3b692d70d321a04368511ba222446c24190fa8b7716eca6b56598d3e49729f7c24127dd595e3b0923c9a7b1d7c1a38d3d0b8559563b3871caca71d7491e886d10de227c44686b70e6618a2800d0c322360c2c8004087896201bc1e540858d3a12ea000c08700020212b28c57323e5493e1cc80670122493ab27c3c52b2659362c98752ac9734942e05649a4de07faad9c57723e54436ad9910cac8f1864ac951a588fa12248d2564582be05741be80e9046a07249bc564384ca0b42aaec08b2ab94d761cd839708750cde9ae8336ac8301ac1e3563f99e606cab1ec24723ad48e62d19238ac77180c31387df057d57763ae95dca9230dd43049491057d58e60c081aeac6f45b42409160ac6b15c42e08547274d531e2ba94c70bf158ce2a385c0abbf3d7c8ba55758a9655d2ae3c6011c65516606d9458aa0f14ec2a285f89b930d1419f8dc8a81f216ca8382a6a68b17442fc4325901e202c3fa87ff2b8e0c92994c75d2bbd200614581ae8fc316d42d6923e870f0a5c3b18603070e0af41068211281d0e1e3f0924d1002202c1ad82092651056e0068dd282ab1d8c9a28386800b056c0028154aa0b30a46018a8b2a0a3072a83c0b5040546be3b09506a30b46bc1ea9184ac63161ca7356178ec21d6464b4b798a0e13e45bc4d97806e365a60cc1371831214e27c8852859f176416755f98ada585aafac5e32bf14d563049354abcb00e4439552d8de254b2a58c6a92961302e1ea8c0aa303573c8c05275ab9e49d2975d5f5289933662258cd89fbf0ac47ef50b9848a4baa7f1d0b52bc93bfe77f82b1055e3f8a77fceff055a3baa823ca29146211945104f4fa08e42e47a750b5a16a3ba41568efca16b0ac485a41d9816a0d7409d81d8ac5f019c66c562d8b0e186ab15d0151e4a0aac84d562996ee13f464156278aee0eb2b08c4fd18e1332e2b68cca9f9f121c7964f5fa34a12147e74f499e9258447b34f498906123c7af48978ad2011424788970cfd3c0e7818f488c9b1d843269434a6031d849808626ac47588c1c154ab9bbe132a167c591059d488e2b083d500b6488a845d0051e320aac84550b5855e3f82725ce4b29553c0e7818fe7055e3bba725c2af0562392a7a4d0b51e920aac82056258b1e112c30d4e33ac464ca2717ce2f07a238ca8c7c3d707a6463ab11d3052ba15886053931aac3f3c8480882ab212d5876244847d1d7d52d63a8874f2969586e2b490489faf016402d8fd69f0f3e147c684831f0d41b6092848520d95866241924a8a63121429856178aca157c82356158ac2159c2b69172ac2700ec9255117ac26123c2429116ac27440c24390f8ac23121481d467d8c9619f2b07c819104a1032b06c6490cf920c6418840aac1740747ae8487204d582626884c7030612f2a55ce29055a389a584c341161142e615590b89cbf38d4a558e5eac0f01649114f03855a3c0ab02cf61032e4002911c039244609b2b01d1df036d494e447803b24a558068b491b109064672affc045091e492a09fc661027d57f60218e3cabf7159c13655f98aca06e26b0cea32292405c895803b1ac214daafbc34101ed57d63b09500a4db1d8493655f387f20a4aaf8d24d272557be2609244abdb06f46a255eb835e57a60da8183098d31061a18c40a4070d0c90155e79e4a0ac480a55e59e4e42741559016abc7508c23a55e1852e4e4aaefd44d0b465402aeec5a30c51576e7dd84831f5150ee2b6943a87071d8c1c155d9a86a4bfe97f86249e730f4c79c55d784ca0a4aaeac24510512cb60a48b2c81974c1499440c7818e032c8f047c1a57e1f0494855d3855640f2ae8c7630c4d573e1cc8397080115fe2ba857ea8631d7ca1855cd89ee49fa8f2c75f23ca170aae5c223045602ec8ef55c99a36571e1078358ab8b19ac28293d4ab8712f44f255c1a44a377aadfc05f04f156f61dc84bc877f0efc25e47f78fc61fdaaddcc0d067a312aadccf83217a) (q (ReplayFast.packedGroup 6 0x154c2a08397073a1a148ca84d12ba346648b28483235546562a985410d0a0e641ce8397030612dc8ca9669234546562a985410d0a0e5c1cc839d035649a4b349171a3160f4c8b851598c7e45628c3c39d072e457c0179171090e355c7d4515985b21da439186f30056153c1539151a28a4264156901285b34f3c1cb839b0a0a13e451b87690bea10ec39180bd019a114c37988f5141e272c6f489e905b2259c14b935a9bd31d945d84637864a0e6c1ce86370a0a13e44a5948b128118de19295d1072e0e641ce8de908a624dc31b919922fe567424283b11f8224f40d084b68c6f0c946f4845f11aa0924290886f0f4621a4ae8802507320e7431b917d090a3ebca678eb307ae190c8c3463788a624dc06d8249072e0e641cd839d07a20f4c1d880fd127a02f46ef843b125218dc1b991a12de646526f4c32508be2354124852110d257441cb839907360e748b2915f22a245646f496f308a624dab79c3cf07320e6c1ce83b1087e24f46ef84c31252251cb04875f0d2a1d0443c84ed09ba2502ae8c02f003a058c22f88ff079e00941cb801d11aa027403d95d12de63aac2428e44ade7120423e8e3caba30e5c1ce8e411d7a122c75353cf839a4f3a98cc397073245b47558c3d87aa4542192c93b05b730f419281cd143e089416d88f104924c64b7c8a24a63309249ae85e30bea28843b091ed07320e6c2fd8601089e282a16dcc3d064a073450f81cb138e0b6c16e89e285b70e5c1cd824b0eca4c644b082db1442475c408888d0876178c22a95d10c02282a61ec325044a30f44f196f3023223c2b79c765017a5bcc9914c3d817a0c940e589c7023223c461e82d912c20a5c9ad845314154d6e9d1935b272530f61928225023223c4b798a210ec2092405e8c3cade70e641cd80d901b65bca192c325131d1c9e0788726adf30e5c1cd843b0bc6369ab7bc9ad1bbe2862b79ca0b0e4e2582192c5530a820c943468a25279e287c015854f09f6451cb3496f3228a215c4789013264e0ab451090992deb0b5c15256f38eb213ec370802f003a0e6c1ce85e30e1e404c45b8311062a2054b7992f102ce5a044f143258aa61504192868b0e4a5bd421996f8adeb15042a983250d1600bc17f91bc864b4f3c50f8553005e0074b7a89ad05fa50044e386e905ce0c9448881670676080412889e325e25034918432585ce0e74b4096c113c6286419c8697064a4bc2b7ac7670aa600bc34f96f705fe1bcca0c87232df2502c92e802f003a059cb7a56f9805e007493f8205049a059ab7bc02f003a4b4c0b3820104365a32b7ac69f0ece081401787210e465bd4100821b066a5a3413d951528165062b7ac22303965454b4656f39f263e6426a8f94ade3197423956ef849a506ab76d6c1244a4b4ab75cf9d202e0c548a656e9848a092c59056e783020cd42c986a929415b9611f84fd25915b8e284823f25e95b863b384c90dad5b7e05b841aadbb164c34e94a0ac5f183cb1745d18b9e17443a9554fab0e553a7b0cfc71ec20c2c7bf56db86224502a61c32b29855b66a8d8adb029e2bfab69c7670dad05ae287816aad9b5b34b69833f06763022b0ac65508f157e63a4873b0dad4096b0a95f9204a156c81156d78d021a0c2ab56d5a07e1ad4821569d8ede5a72b69caff06722c825dbc33b176d5b46126964503655b3e3b58dfcad9b2fb45868345188d3d067a084831e955b2e15282a10bba0d9ab3ac26700ce0e640249674ad93151420d56c7808a0e92b62c55f0b06383a58dc993163534c62b68d30ad87489490d56c183061a7426184b8a58b21749625529849254a2a84c64b060e5422972d2e50009549e35495268e070f5c3818536ad7f0954b1c56bd8b2e486c14456bb803e005ca3256b98172177c15256b7acce11e2b5ac53d1a655ace2a3853f0b815ac618583151ef15abe7cf830921a15ab68a3848f224d5aae2628efeac470cfcb1156818ede5a02ae0d5c124355aa629e854d0d195a9e2448cc8ad4b0a440db55cd85ce42f29cdc51b2735503e9ca8300a5b746f43f651f98c92049496d4d8ba39a471c126941b281d041602591f881ff03fc106810496730dcc0b887c2909b148c24b884d10d52cce3ad81bf0a063512272c52310be13924c9d5cd05ba294459c8ad501860b4c5758993222e2c5427b84fd1b162ccab51c6f324c94bfe29d85470d192ce659c96a1166d496e97f852496735a7c59c875504a20b7416f82d314a22cd492d8aeaab9b0b7c59a525b8c0617a406c82492606496c9c78523162a02f4ae656a18ede2072b4fc251251555fe15080b12afd5a7634f86d6aa03180c9cfc7612a02595a9b3c761273d445e11d93669f0f445c7c3569b827e377a327c465287104b6096864ead3316c42db8556ad2f152c2a185c0ad2b15942af85692371586e2af961aad2743ec88884851f115a462a2853d0b81590e1339642a33b0ac48ce568f8b7a535ab46c69f0665429e34f933c9e6730ac0fe4eff813606d26f6ceff214e40941558f3284ef37b413b568b822256b2ae4d1cf009635a40b381f1242946767e29169090a467241fc609107d1f5e02f87d6aa13160c18d85a910fe47a43f4827900160bba9bbc6cb098d47c602891f0a46f190c23048998ad62264b0650df82324f12450c56f0c7217e2407c75b068e2284407950910191c463ac87109efb) (ReplayFast.packedGroup 6 0x332c12e838d07320e74ad18081010609044d382ab055a136c0539621293e05bc3ba80db1c2a46640e081270f8d136e1cd919308663cfa0b7c241104a0e341ce80a72c42527c3ba80db09aa136c0b78e090f8d269e84490ab20aa0cec498c5852b7d20ae1cb839b073a40d480f9033207a396494f8fe709aa00ec1d180a70b9a583a3c4c3cf072e0e641ce82b3126220ac814901f1fb2396494f8fcd00761e241d1482b82ee0acc1cc83970802166c1e7839b134e453c87d915720d63aa402f8fcd00721f6c8f4882b0f2a1f34a988083087e0d141a595fb29ba28e24d3ccbf1996011c40c882323d21e5c4de8fcd20ba269c73349bd9d62441c4d3d5a3068a020a498c397073245fc8b2903d126241d24c4c02b0a9e13dc218842f1e060a944add2c702ed24c67e68789197d24361cb839d11d33db48b58fc7090a467a42fc6d10ff31d0438f450b9372377c516450186e60dd44a944dd879e0c7c230846985be03f218fc2dd01fb0c7c4fa80fd088627a207ec17712b6142c4f080e10c121404498823f09ba03f41ba8399073a06fc27e852110d220f49aa8787076205b44f2845f097a27b434e84688a17115407e450181fa140418f89f502ee1fe428589bc8ff305dc4ad80e10c120c7c4fa80fd08be5c4c4f685e30ec20a5c91d82bc8a1700ac2a784df854a2d8a26ec0fd08ba2772221c50f2df503f60bb82e302ee256c47480d9063e27d41ba8399073a1da428584df09ee1454287893113d208ec0df87f908a6116c4f089dd0f1a21a44378871107a1e1c3d18443088205b41d889e50a3612f434887410e924d344f8875f10f613740618397073a03f41e98f2c8ff30c7c4fa801d0056137c28a80d089bf278c18f89f50bea142c0bb895b11d203641ba8399073a5bec9ae89e908a6116c12484f913c2277426f89310a4206fc434883d0f0e4e74221816d0762570a26fc0bd11d20c7c4fa817712b600ac2a782a516c64d6c14b89bc896b0924080431f93125c6c22f84df096a1d6418f44df93124fd425ac4b5126213dc27d87f8863f23a4124852310da1ecc43a88692e3a20f4474824902ee256c06c8759096a24c442f8375004a152400e8399073a142c288887913d2114c22d93c713c227744f8844127ca27946ef96c10512269c486809d18722ce403d831f09be3992b8ec9892e3717a44f653f58bc61d640bb895b26ba02f4b8d93f511d15c6e25a80cd126126264c489e2ae2f557c43d4989896a24c4b8b93cf13d213ec3ac885f0a3e21ac44a8988ae2f1d6442f84f713c65c5c4c4c7090ce62622b8cc5bd0da15c5e27b87592dfb22d4aafc8710a3d4fd606c8ebd84924fd4291485f87360e743718ebc896b142c25a89f10eaa4f1c0bb895b06ea0e6c1ce823f0a12148c434887110f6516c75e450b82ee256c301860913da114c4f0450188aa278225ac23f0eb20e6c1ce89e3096a4d3c4de81bd0dc6142c4c444b593c6142411f81db0e0200bc1cb801d07320e744f485170a0227946ef869d2d82269c25a890d02c605c425f81491f5e3ea44ee83d32abd1406284823f0eb2140442f8522ab9f573cb7e894aae2b13249d284bc82ef0b540bb5713872e0e6c06696b18a2a10eab57d6b12d5d5c461249300922f245c9a7890893ff0e6c1ce89bf269e27fab87c761037e051cb72570d8d2221e2b85c5e30c4d5c262f49454ae0f23846ef88f2ae0b1d7c28f57038ebe1d8451c5701849220a20bbc2d302ed5bfe4948ddf12795bf627e8a36adf70e6c1ce948aadf31b8cb7156f38c0220a2ae7c50909f62502ac5c5090a0a24eaa99c4bf0d3a12d29e3c399073a1a5434989a71bbe27929a6d1bb0d3a269c4f2817b2a65469e1248521119721bc3d193a28ff34f3c4f4478d89ee14820bbc2d702ed142e0a786730a1511a699489f082ef27b437f89e111d20acc8d384610ec2092403a860111960e341cb839b079e05dc35685bf2b9e12fc262852723da4f9c4f2890d13c621b4434886f0bc601dc03c884f107a1e8c4468865274618a41d980bd0146156c2d48703087621fc27b8775028611a42494177879e1d84124860111960e344f887f903224c644f286930a4e4f9c436886910de215441e87a310ca4e8c02d80a3006a020c3c689e30eea05dc23484a0a6330e641ce8183098212da3fcc9f1079e1d84124860101b60e5c1cc839d121a4dbc434886f107a1e8c44688650c524f1c26584991bbe53ac3fc89a6a34f23a44f686ff13c2036c8b8c2490206457e3d1886f2cad456628893ce8dff186437f4ebd937a1b849a789e890830ec4420934c8dff0e641cd80f1089d18de111821b04010b66192863705b20f3c2a9854122b21bfc75e915f0d0a131c8ca515f872e0e641ce91a722be49a48b885bd2632120c1e9917ca2e30e5c1cc9170a2bf16f48af5195872e0e74ae8515f872e0e64ac5915f03561b528afc397073a46548af84871f51469e2a985410d1946561cc839d230e0f448be84851f5d461e8d084851f913af61e785530a820e5c1cc839d099246648bf916509060f448d591a70b7a1a1237fd15905b20e641ce8ddf232a1db434e84b5097a088c10d822d239a080475e87dd279e37442a9802b0a9e18d43a986ff2dea0d8a75ec3970732461c75e85bd2b15461e8c3864326313af60128399073a120c8be83d329a23af28cac2d9079e))))) (q (q (q (ReplayFast.packedGroup 6 0x29045d8845f11f51e0621f8a23146613e42298a15072e0e6c2fa843b08be02f48d388fa887f154c2a0843f0a2a1a2c5118497121a17d43b48399073a1c7c24fc74108b6582224bc02f003a05a221fca23146613e42298a150aa615043428a410a2e1b8422f88fb087e1e04515886d10d2119442a885d09c6083c24f83b108b6281a21fc399073a377c4da86e1144613e447d878110da21a4427885d087e138c0dd8497121a10c422d968703f9125e51181412a82125221fc78110da213c43483730dc21d6451184f9087e0924511849709064f5224bc1411446550424b443f88a62854511839707320e6c1ce890d1d66121c242915b22aa10fc22d88790d225822759ca23121a114c50a839707320e6c1ce8eb308b658243488879087e3e8c2418fb69d670e5c1cc8fb509063e82755ceab1d660f4476449a9935201ec47046bb8d721aec34a8ea89edb0924061957117f605dc20389669e5b5a7c07e495daa5221bc3d18249072e0e6c7b6895d17f63ae405e8f2d14013db67b681769eff092c69e4f6d93163d061a392b09e7f1d7c4314f37813a003a48dd69f12353cb62fa843a9d830b7c51e837f02ee25ec16e88fd1d7309249b34eb1868e4bc2754c9a90b4626ca738c39b073a1b8c3708981269e26523f5c399073a1a4c34a87ea9ccf154c2a0854f0a920e641ce86930d2a21246ef89069ccb506439b881c9c871d242274bb18eb22ec270ac24b0eb24c7492f4e0987360e7443c945b0dc2255c9a789669b47025c9604d9b8c124f926ccc739267905be47d8a1501b205ba48bc39b073a245a6c2c399073a26ac6ef8a0c9a9b0e641ce97068a170e641ce817302e2142a684c75f07320e7435c85c30d2a142a67cc399073a254c6ef896499930e641ce86930d2a5bfa5fbc36306ca086439b838a9313003c015898893fb289c6ef89b093f356d443549f5849a07f44f8c2230365039e073844e93db1d8c31449e992be11444ae49e58dfe25824f1c1bf2dc927863018a1293bb401c84682ab1e3526f614592bc934f27249a78a269313361c78148bf84521d4a43fc2b120211fae4be8ddf13211f662a985410d1504b67a08f2e80ab43b402a83032021015602a800f0fd604b414587d8825b1fac02a800f07320a4409687cd10fe36ec8149479207d04b61cc839d23d21fa4498812d22f51fae007831b051622fc14890768fb30e747ec90710ada04b46cc8da280ab003c1cb87d9063601523ecc397073a45741cc914f001e04b43f587d912620152487c69f0661232e8f48930917f0e5c1cc8fd920d6366c837482b82ee25823e3c1cb06c51e2646596568f0b44bc1e8913c881f004c41d840e881b0a2c85343a98aa61504346890c83db1d649054081873a444202ac28b20d5003e2a9802f072e0e6402a8ec3051a003c18c8081220e41bc18d82fd21b102060078319072e0e6402a8ec3051a154c017808107a643ec835831b05fa4352040c39707320154761800f06320a342a9802f1d1a399c18d82fd1cfd003e0078399072e015476180810c860a3467c802b0a9e0e6c1ce840d03da0ea41e9915722ba379c835842f126245943ed84d50f0a527c85182a5054e0b1c450934f0de61d9c8dd89b087530e6402a8397081a07b40078ec326860a342a9839d1d523aec73387c70ada24c43ed8821075211f4241959d17ee3b1a206c00f072e0e6402a8ec326860a34017839d0ace10347548ebb1d1a399c3e3893105621f6c8f48e3110421f341d4853308fa390ca44959c881b0e5c1e99124801f0e5c1cc80551d864d0c1468eb1229e41bc2b6878923060ac479b843107320e6c8bc85c5072e453c01d839d22f645fc684847d00060ea440c91e9104a4fc4206852f001e11c23c4c39920de0e748bd8397229e0e6c8bc842f086645fc79b847d199220648f4882527e214b467a46e78b021c0a135c4090a6d015604083970732262c02a914f1d52407c01c882b04d643ec3738345068e22fc8b38397051a1e2487d482b872e262c2a9802f13520bf486a830b06120b9c8b58fa7131226fa02ac05520211b9e040817701fa0b7c16e89bd11d9055634f968e80ab020402a82d705be0b844ae80fd11da1b9c409815510e21cacadb46e785be501407e415581b203f4409880b0f4a493415e82ab1b09015604087c71056269c4c58a0100aa1bfc0bb82d504f627e4476878928b21804158815480ab020450087c710560e641ce89a71bbe27f44c5856d12ba180c4de88ed05ba55cc07e890f0ec6090c0b9834507021b9c405814b249a538402c8055057d26f6040895d140203d41719233121e09049b349a78aa600bc00e839905fa269c86c89bd13ba3534a6549dd8f2e208c65f49bd873a43747bf848513f5269e4c583091f2e262c18591411352262c17389bf0aa600bc17e89898aa600bc2a0801d0d1a50040b4482b9cb23a341ce8ebb0102262c2a9802f07320c0c73f82fd05fe377c1aa89fd13fe11944fd47c78076011c72c4789868a0ce41a3890f1352429c50344db890634c20e0c6030c0228540b7c6ff12e5049e9048082814f1d0439b86d2810326241cc83970802190c1e7802b0a9e16fc1468789054a20ac04090a305560ab4797843322d102061e7898910560e6c1ce8cbf103220940408ebb1ce23ae476084d5293d020665f88230f2e206441291e9008e) (ReplayFast.packedGroup 6 0x22e4518449facd21bac0b6816f07360e744ea934f146e13e4b82886d113e34244d083471d8203f21b9c6eb02de0dcc335861f142d0dce1b9849f0c3f1bfc0b7897b08aa114c22888fd147a282427fc5a32a01127e0b7875f06e61bfc375816d07360e74282970510da21bc44f888d09fe114c22889ff0c3e4d3c24f96851461187e0b6816f139e48e44ab44ff82de1bac282970510d622543af86e10e190dce375816d02de0e6c1ce8a1713861d549a785052e0a283c436886910d621c43708855113e217444a84ff06e6361434984650942083c97c43738eaa0dcc34a86b710f6558430f834108d2284a375c16d02de0e6c1ce86eb138e28949a78755143e1b844158889126e282a444c82b144a0e741cd816d138e4d3c50f86e102de1d5437584fb2e0a21a443a881510f218244b081771d62263a415c36f06ea20aa429c553005e0bf4a0047f387320e744e48ddf13451f0e893848322711e063a0872086e35154979906882db0dc4444816f02da24ec335958b0eaa1b8c3c095c50e1a082610491d88f0322240b7816d1276252c0bb829712450dc61b893cf02da05bc3c08a1f09f623ec4d687f3131d1e060b7816d0eaa1b8c335850525f50dc627b816f02da1d5437183710a2223ec4a384f70a22214c0b7816d07320e7433587810d2212f40c18d8d1ccd1e0627b87810eaa1b8c3e14781929603f40bb839907360e742fd895b0f02113c11584bd0e7220723c0c78113c2257a4adc46912971b8c12595c490a705b40b788fb1296214c4d787f31321252e0b7816d0eaa1b8c1b889478dd626b449b8a0b2abe204c43d8609128e258247dc16f02da1d54371837111f61bac49b8a0b2abe21ec304895b12c124de37f845508a625844788a212cae180c94d48fb82da05bc3358399073a377c18c87550dc6214c51381c52b8a1c3412588af02ee1ffc9ba8cf890a705b40b788530d2619ac3aa86e32b8a1c34124824b115e23d40bb945b08aa259c3048a0e82db22240b6816f07320e74512894b11f6377c516885322b228da47dc8fb02da22248ac894a91f705b451b81c5137222244a588fb02de289427c970510d221d43ff835b126e20544a3c17706824bc249bc29712f523ee1cd839d0db61ba4a178a36911305b40b78889144a141c3af823f0a4621ac3dd926713412226371816d2cd248a20b6c44302d91fae1cc839d1bd62ce4b7f47798ef2020a375c16f07320e744b2416d82de05b4375875f08a6283c3f5845f11e91fae91e886910ea493440a963d02ee57844b346eb82da114c37588fb08b624ec27e89fb258e1372375c5f506aa154c2a0802b0a9e0e641ce84f90dd6145422d82a70fd6582434590728fd742cc81e82ad23511bae27c816f10a61d7c22986e906e20e641ce86eb199224dc49e8ddf125257dc0bb89230c125c5a375c6eb25a205da375c4f9047e05bc79f886b0f76499c4298453129e05bc3af83711112361430487eb0dd522263af83710d2a1bac304898c82db05bc1cc839d2e0605b45108a3110a613e45148ddf1366222428f886f0f4657dc0bb80fd12d61824509845511f25a7c4ce8f6d128922261cc839d10a628a46ef89b30d2a1ba427c87c386e25c5a0b6d70302da287c3e18a0f0dfe11544b38eb911e91f0e3e1924d0c022224adb8875070b20541c2488982ee259c07093248f8718044348889256e595c4a088f52e165c4a21fc4652a4105b6b81816f02da1f0c22a843f0c02180c505895f10a613e40bb95f71b0910feb81816f07320e7421f894712cb1a4c34a96f6928f0dc4375893b11f7145416d443fae0605b43e186e906e213e428f886910f21a441cc839d08ba10fa477c8690a3d1f0e374837102de23c442984f91a9a1a543e1887910d25c123e1c6010c0623bc37f88d882db0714374837102de0924b2b886902da1a4c3ce87c282db595c434816f07320e740b68a191bbe26b434a87c390f2180430189e5141505b6b2b886909f205b43e1869510f218043018a0d0dfe25923e1d65710d209244b988792a061ac41c18eb902ee33e20b6d65710ea21a41248399073a23ec4b988790d2212f40b687c301b2036c4a349738c02180c4a3cd850dfe33e247dd65710d2092434a88790c02180c47d817706820e0a47dc695049227a42d192bb0ce2253a3c0c6010c1225aa24fc399073a1a4c34a89fc887f58240e0c11d001d05be21f8a3902de25cc0e08eb911f507060b789730f0221bc4468869249a127c519843f14720704b818455142a189c9c985e30bd20abc520930b2e26251a0b7c781087e5c0c51c81c110de2234313843f14721e0443a881502ee17a452089b50a2a05ba4dad32b128d1e06511849f146613e421f97030a3d05be511849f146613e421f97030a3e05bc437888d0bc610fc51c81c12e06189a0b7ca23093e28cc27c843f14720e5c1cd843b017a0334a1a88fb10de09243d18101274605ba24fc49f22b2251a24fc44314820e741cd934f13a210fc51c9703047e17a49dc443f94460e6c1ce843f269e110c4e88a410eb2127c2888947047e4adc0de88692772364c3ff82af2705127e21f84431482288c28285530a821a141ce839b073213b424f9194887f114c50a89b502ee25cc304837514661e0452086e10eb210fc51184f90aa61504342919507320e7422d851f2c125c3443449b58f02)) (q (ReplayFast.packedGroup 6 0x1fc3b7881d02da24ec28089ad02e201fc3b7838b04ae0e741cd934f06aa066c0f68a3724160b7c3b08a3c83db07b416f93511461066e47e81ed0db905e634f833482df03643e281e882db06440e0807f01fa1dbc1ce85530a820e64346816d1bbe1a7c368802f003a058c1d4807f0b7e13220b6c55303821504346802f032200740b18177004a0e5c2a4839d05fa0a247b5816d06760c6c493889d02923dea0b6c553005e0bf40e085410d1a064400e8163137224a44be867302923e041818f6680ff05bc03f816d02f20d2c16c4179873a0e6c0b6934f05b601fc122816f0ebe066c49d8cc902f222ec436889f0d7219c4493419b85b60dcc0cd85150649066e0b68373280201fc0c88553005e150400e8399073a1a2c0b382fd295624320b6c2db00fe09140b7837302da271c496836d0886272c27c88bb10da1ecc1c6819b029626021c6c07f06e605bc1a58f2c85b705bc3af807f06e605b416d89c7256e110c43689cb10aa0db497683430c9e1fca1b6c07f02da05c40b987f285b70e741cd934f02de1d7c03f82d9069655dc0b7807f0696287c27e80f685b30dcc0e0c0fd0ed605dc379802b0a9e0e2c10c8081854a0da203fc1c108ba0dcc22181c1079e05b40b7802b0a9e0e641cd839d00fe145416d836d1192272c472890905b20a9c3af84f904924c648c8917d216222ec4e485cd10da21a4349885510ba128410784e30dca02021b6c37300fe1454015854f16c60a940bb836d071a246c07b438d9ba200ac2a7837316c60a940e586f306f2154c2a0824d10a6362c10081810d162c0439082cd1b310db61b9807f0a2a00ac2a78b63054a05dc12582db088607040b6816f09f2245c98c849f132a19c469e407f86e6110c03f8179143e13f449d417989f2141c4a0407f86e6110c0b7807f02f21d7c45d92b7049223520bcc16f143e3cfc49d407f86e605bc03f891103ca03f4ab8898e80ff05e403f846502de0dcc221816d122e2654ab880fd03cb0954945417990da227c0e0816d03ca4c6424f8179143107960b7875f0aa615042a7854907320e741b6417983824c64479893d037e05e4124886b0f76030c0f242d986e6110c0e0816d138e272c484846526322722040c0810ce22602040c89f109e05bc1c6808080ff21b444f816f0aa615042a7854907320e7403f875f05b20db64248e671bbe241c1b686b9067a24121b6c91102de19c448242d982de070403f886d2632286449e82d90ce2264216cca19109e12540bcc14f1321020635b8495092216042af8045256501fe0b7837308861d7c03f894102da0dcc221886d10aa05bc34984a1119e287c10a8213093a21a441e884f03821c041c6845b08a228c45078601266a0ecc43c85cb010212540a7899481031994337853880ff05bc3af886d10aa1a4c250820f10d221740e0802f003a0e7427084e30b961b9416c836d0742123c03f86b501020fe40b48fbc81030e7400783fd233501fe247816f0cde21b442a8693094205e424e889f0d7a160404081c1079e0e341ce83fb092e3eec720843100fe14dc76d88190f96030c46144078076049a1d0c84f092605041ce839722ba05bc33181c107f2458435a8f8686db21a442e886d10aa05bc34984a1041e138c37284e10b9612740e083cf072e0e7449d9123119a05bc1c685690742206441287cb0766102c051840685b321a442e886d10aa05bc34984a1041e138c37284e10b961d7c24e889f03820f3c1c686b70b020b64466836d0abe4abc1d0436d8aa615041cb839d0d16458a16cc16f0d2621b444f875f10aa127435b858110d22174250820f09c61b9427085cb109e0e3424a8491008a157c1d288190f96230c0a788c683830b641b681c107320e74b04837309ba117c268825325160e641ce84c71bbe1ce434883730bea05bc3af86f301fa56dc436889f09be198c27fc42f0e41137e35d84df0d6d137622f8399073a0704b04873909b9137e1a08ea889bb1bac1b9445f88aa0dcc221816d02de24b44e589bf13863cfc436886910aa227c41e84dd08be0b844e7445f82da05bc3af860124ae3c543f9436d85b20dcc0b6816f073654b422a92832e26117c4e389cb137e273c4e185e32e0613e4a1a85a30c020db216cc6df06e605bc16c88ed0a2a257216cc1db06e6145416c83730056153c23086ff09be13fa375c6f30dd51b7e1b9802b0a9e1b7c26387350bea5bd44c447358e6a1bfc230473580560074068854f054a587a36fc6df0056153c1cc839b073a377c0c184bd0e921d043aa84610dfe113c27f8225054a154c01787348eab0e641ce86df030612f43a0873906e617d41b986eb8fb21c7a27fc16d02de26fc4e788e509fe255a36fc025003a134479b46dd87360e7447a934f11c9127e1cd839d134d0dce1b9816f0dd6127c282970510d62254b34875f1ce21c3230fc6df0dba21da1b9c16f0dd6127c282970510ea2054434924d10da227cb34837302da154c017839b073a3ac40bb861f05fa1cc44a989a3269e26c4a288929276e1f1a398c695067a558230fc553005e00741cc839b073a377c39881810c3e48449a784ed0a2213d417f8169137a4a9a398c6eb0aa61504342802f003a132c0b3890c8c3f05bc375849f0a0a5c1443a88151d6203f40bb886f111a21ac44a88692cd21d7c386872d0e5e1cc43708e0905be) (q (ReplayFast.packedGroup 6 0x255413495cd129914be270895104d200a4132801b0ede0b7446b881d124203440618ef71e1e0c6c78544e18a16240413482652a4e258c0b984dd12aa00b4133801b121e25bc27089772d3e24840b0894d037a051c1a48f590f620aac7b844e192de138426e89550dc60b7c4b4852d0a16240445a887126dd142e13482650a164af44a8452d8eae17a4385450bad0213744aa826912de2534173833d217913864a684e112ee19b44b784dd12aa09a42a1855104ca243c4a882e705be25a42fc85e9218e0c447fc44e189c25a7c49044e1929a142c48084e112de076c016801b0692051c0b082691eee0c2c7ac450b89c225bc0ed84dd12aa09a4014826504ce006c4a692bd12a20cf41738fed20f60aac78482dd01a11386134894d09c20c54280c30d06263fb2270c94d03b613744aa8269005a099400d816909c2429c4a882e71eae0c447bb44e189ba25540ed802d003624040b0826904ca243c4a8894d06760b9c0a38f7689bf1d5cb8444dd84d2099c5fb40fd83ae03f224fc61305a1127600787e10c650c96192943e85db09e429782ec892f0f4c2b4803b063638344984469894a4cca221c36706c6102e2ee8ce0873b2bfc2f48b0287371b0c364875283bb14b40ee4399a9a2044c90b806300c22c021b9c62f0c76598a1b6d3332dcd0dae245848522250c7e2c185610b51070602281c0842b1a6c2cc420f808a04940e0d26b074d05de07b8bfe82db003c37b86fb0b5903f613482670dfa0daa03fc23d0476239a02ac00f045603ac07781b7020a06ca017c763261d00960128e9507aa44a2012c3d307a23a82007c39b06e6009446e8177004a003c75c894e804b01fc012839b092d00960178025256203f4007817712063ae416e88d0805f003c012839b02ee03f4122944d10da21a4435886f10ea1ecc92687bb111a1d840178213041e08540b8817312e633e475c88b9057a47b46a6850b055e178c0f197130fd500be0078245289a0094a22814b05ba003c478938f12c100761ea90f6801f0e6c234800f136600bc00e802506e623e4120807b18721ed43d191db12d61bfc9178a12805f0e6c07e82df0886246200ec01d14020b7c07e82e1063d0076007802500fe1ab42a9802f003a015417e90c2803b01fc262816d001e00942a9802f003a0bf40b3836d136628a45108919133a05ec0a583992a5628f40e08f7705ce273a1b6c2df06d90e6e01292b087330094510814b0f6e4bc2007d321001d0e5e74483d11d2100ae1e983d72215003e03f80fd0ede1a7c007838d0665003e07e807f05ba05dc3b7800f07320e746ef839b05be2464514896b11f205cc1ba824100564d3c0e0881d146228f44a28503037e05ba015c5530815003e007807f0d3e066cb2c92d3214e060424e80250056153c1cb801d07360a2c17082a50c7e127c94a80d1087613dc07b449f8aa600bc2a0801d02d2545c5b1868c893b01fc24bd68101f9003e00784970136280224bc00f00fe429c1cc839d1bbe00941cb8497093a0a3c88c449d804a01fc1cb8399073a06ac51090471f0e441487c86cb07a2445224bc07f25a6154c017839b073a1272007c07f25a60e641ce8ddf0aa600bc1cd800f098a280424b9047093b4d3c17f4497804a0e5c1cc839d220a43e41e98e8a887f1a5c21f445f889e1182012d32100fe03f4b40802488875a0403f402588d2009448c80fd05ba23440bb89030886242488b930311fe5a7c48f444388d2009448c80fd00fe0b74468817712060364301876f0382207448f93cb11fd0dce16e836da64203f218fcde911d90096012836d063d066e3b6971882db54cc03f4025804a0a2c0b6807f0aa600bc1b9802502da00ac2a782a705160a440cd83cf00fe1ab42a9802f072e0e64180844300aa43547fa90e120b2420c86c856d1996160c3eb82970676268a221c19b07f6009603f819b0b7e110c012854908be124e144829288bf0db40bb444386da01fc07e876f02da154c01782ff2d1a0e3610d838a83db180c0f6436d84864c7a0cdc16d07320e741b68177067e066c1c689a8833705dc12186ff088626ac47080db0336040a221c07f0aa600bc13d8372881700bc17f43b39c96397a1d4c7430e410e861eb90ac86db0e641ce836d071b377c012801d03220274264800e86e70bfc487436d805605b42a782a9004a00740c8809d0aa600bc1cb854907320c04144836d01fa0dcc1d088e511da236414b838d07520c6c82883d320a50ea61cb839921020f4c83f43a182da0db407e83730676253c0b6836d01fa0dcc19d80250a920a240178553060200740c8809d074201ec4c543a18056153c154838d052e26021c6ce690636398a1b9c0250056153c154801d032202744d189a911c2254c1b9892901a20a5c0618e2886e715042a7969f13720b7c2fc89b3052e17a473a436d867e0d144be419b8f4621bca1f416d82da0cfc1a2819b12f90c968f18860833705b41a2819b11ba115446e82d5131a0e641ce8ddf13222374121894f0eca366c22e898a85b721bc91e42d990d248f20f6c26f057d066e6f4816d873a0e6c9a7835500fe05dc07e876f038220740b6838b2b9e08dc12b893b03da066c16c88fd0dba4c3416f886b11f22254a0b42d981b225ec16f935112d507b603f876f0716086c2a985410d3e05e4146868d0da1066e0bb80fd0382) (ReplayFast.packedGroup 6 0xc5e3b295b685cf15a4b5342b78ada586a15ac5610a6502260bf808884e31d94b0b40e9801e0acc26e80e884b708fc964423d8ebe55da104c3d51059070e1a4831682df19546fb40fd86924f7a016c5650bd900a613384dd005a0a5c01486430c7e426c7f180bd0232116c229842d2aea423c84883d111d64d6c4fb402984ce137401682971fc2099482780fd01ea00a40668fe308aa1174215811d2aea423c73590910ada0164998402d89ba0acc0b781c305c600b4b4f802883870b7c016863f02de099c13492bf1fc602f447184dd13761d946c4416f84d2099c01692bf02de27343b084dd0c0600a406690b50c4e224c40a820882df00a4066816e81fb00a4016969f01f904a61a592b080ff095c945402980fe09a4133802d257e1374014826500360a5c495812905560ab40e180d111c63f8c77b80d9056e18fc4e6876126e5070e170826904ce00b495f892b04d2099c01692bf038613741348267005a4afc9b489cc8253137414b802904ca006c7ea82b70a7204a2104d40503870b744dd412984d2099c01692bf125642d47f18ee90a9217d44e682dd268e26ea07ec4dd05660b8a03fc26904ce00b495f84dd01fa04a44dd807f280a202c926939308aa2702094c26904ce00b495f84dd0052006c16e80d111c642d409482df139903f607e82dd038603f408c826705c2137485a820913d6180c3b0845513be48ec9c9420984ce42d411f81bd280a202c3ff835b0e5e115426e9405101649349c982e11c6628420e1c2671fc209a483e90850606249207ec26709ba00a400d80d1216a01fc07e88d30252250c0b7c02d04ce17d47f141298c061d8491d926281fb09a4133907d1dfa030c473838d11be0b9c46d407f803600a4068826709ba0acc1bf85411fc500b626e82690052096c133801b0c2608f403f802d01fa082406890b502de0ad419084d30eb61a1c14b862f0dc6202c406907d1fc23bf492687ff112a00fc9c9943d06b61c2c4628935042204a40e18d9d08220af413890930c0e103a104c0fd005a01fc11e84dd06420a5c17082088643142449542b58a1224ba104c0fd00fe08f430985430aa2099c2fc909d0bd2142a07ec5430aa254d413384dd01fa0a5c016823d0c260acc7f1909d017a033438282e308b6114c321842d2aea426c847909107a227646c488ea81fb01fc11e802d0a0a2712016c07f0c2600b496389ba805b03f426e8267052e4264016842f213900b613384dd052e3f84134907d03b608f42aa802d216a17ac0fd8f7302460c2421b8cdb211e14c484a40fd80fe08f430984dd0052099c00d80fd125e24ac14b86e3070e250c104852f21690826371875b28aa08249bd40fd80fe08f430984dd258e26ec14b81bd287a201440187ff0f7e1f8c45781e909be239c4f584592726277a03fc26904ce0d8c0e580fd047a01fc0b7c50902dd01fe134826706c6072c15a80bd064201fc11e83650db603f419182e10aa50c8e125937a856b0ad4190c26904ce0d8c0e585430052154400d80d12a6a3f8a0b7c4fb127d01fe134826706c606ec0e5864f01fa08f430984dd06ea00a4132801b13ce269449785030646239c068807f018605bc77b83211e150c8e309826904ce0d8c0e5892f047a03f44f385030c9e26941b286db04ca0ad4219863b047a184c1338323213a17a417089ea8647184c26e823d06ea09a415b82e113d61d5c2f4870f219e0c8c45742b58a86154413385c91fc508f626e861313e609a41338665052e274c1b1864f039606ec4db8949047a267c19c82b510260e02332c61313e609a41328267209e41f4842831b136e199495e8a3f0696247215ac4dd06ea09a41328267067242f482d908506420ad410b46878eb658f46bd88d286470c8c43c466f84960914485466584d20994487464f84d20994133836506c61d04a66463ba09e3f5415690648c5f13741328267052e413a309c2dd05be184c31d862f133118ee16f855504d2150c014855104ce006c8de86870ede20742fc80d11fc518be26e826904ce236c317873706ca4c0c4bf462f903a4d4449246138c26155413485430d0e46f44cf438d84d20994198832f0e720e32309c269005a099400d876f2d022074487891d133e25240b089b7028e0cec7c145cd84a2308a2a4c92b0186238a26ec4dd05aa15222e5c1832759152699085cb09ba152416988e713be173430082490ec2099ca2691ed10de178c3d18f03017a4e8a2e6c4dd0a920b5c23082d30b96239c4ef85cd0c2627bc2df826507f60a4a309c60104921d84133936f27ce47b443784030bc617a43d189f3274602f40618f03125e0fb4b5845cd89ba0b4c13482651216026c30989ef0b9a4af44d2461384ca13822e6c4dd05a6173419e89848b9b1374169890b013615244ef860101b609243b083cf04ca099c149859b253218a4921889129d61e947e9904d05564e8a2e5c4dd05ae23dc26e82d705a637a44f5450b93d61d9451d89cd0a8615442fc826712863f8c284850a8b5b092c98045a98b5224fc27c89388b5313f42838a1c8aa7154c4a18a3b166628ba2a9c7630bd2252451a81bf1a89153e12395c68a9303c430c964289bb152426e931f12b1152626e824b12b1150631f82e28a730464068452f85c20342285c0bd2bd913862df829289bb13844a8850b120214bc4b7834309ba)))) (q (q (ReplayFast.packedGroup 6 0x37448fd88d289b753fc6da83cf08ce136a294cd3529fe36d401c84670d5a14a4365835123f636f46d98db10c920f4cb0c45298072119c0018dd11ba6017402b8d11271a10dc1eb8db088db15a42d4440987f2133a1d3c5b30a5d0a66aff86470c9211cc6da400d844208bc0d7800d00ae53f428d80450abe0a6467d8cfd090a132426583cf074d0a660228221045e06bc02b851b05320f5c20484cb0d5a49e444187951042020c45981970a511026119822f044208a46db8e0b081255f2235c3cf08d611b2470c5470d1511b62368dfa91bf30141d88c0091bb000c2148dd0915722ac46d43a78d5a4f041d348db807234a246cc55f1aa9234e02e84371a211dd601382a68e9f00549e6446788ce36ba3a2ccff1bea0f4c700446788ce1d3a2d3c04b0136169a233c467045e1d2c0ad85710eea1b2c1ff956b0e891dd63a5822f0eea0cd4233828d02b51dd63a28d49061e35ba233c4670e9608bc13783350e8a1d3e6af83111bb51d163ee8cd31abd19f660384fb181916a61868f6e88cf357c2338d3a8a6b15b468b446d99fa0f4c6f3446b8a3614740ea43518a3614741f381d484e715ac185867c841f19243258d6b2a22356204fca6f09f629a2001c53511ba0d440ad826f013e4fec46e835102b609bc3a5809f0a6a236c28c80030b5213dc3a787450e7a146c952846d0136166426386e50be21c8a04fc09f11ba0d440ad826f0e9608bc19a82730006238c46c816506762da469d409f86a214d46e9805708d609cc28d8db10abe027c26584c90d5a0f3c5c5409f88d636c446e835102b6374c1398191013e33ac1eb944a813f06441a88dd308d636c42af838f11ba53f46da853502b6097c139800308da06ac6d98d3b07a2077c02f8045024a083c40c877503c2027c6c38d108a6b2374235835111c2056c137874b045e0cd46e982730466146c11082290a3a379c6db853511c606cc045809b0fba0f1c6d48d6f1bf60c0c1e88d308a6b234c29a827311bd2386119822f044208a46f38db704d633f2469c3510e7a1d2c36b435191ba000c119822f044208a414883510d9606dc471816511c90d46148846b04e608cc1178221045214d41a881b711c6379c6db8d6f069233c229ac273000614d2235c22f08d6088446988e10362238c119822911cb33f46a481971b6d238e13980032a1d2386a4e88dc91bf0d2446c48d391ba15e402891f307e2234c235822f044206da469c00302c911ae23588dc84e7237428d82730902237c46988e107e64dda470c57923e23522469c8dd11be09cc240805d11a610b469048dfa71609ca1a8c4d511b909ce46e94fd00060d446f2848b1a8e382c0b28db5035633ec139826b9ba609ac0ad435191ba53f42bc83511a8e01448f983ef085a017468f435186a2237639e874509ee236c46e871c91b7000c46f88db1725237e27c85190a0e14145cc48dd91ba238c46f94ff11c2123469d48e19aa2122c47048e388fe11f4470c42b1be9237e70984890856379246ec00309ee1d1439e88db0e422e4a46dc0030a321424a7948d98006146461384fd16bd235e06d860126a52356021938c87ff08bc11086cb253a18341ff81ae91a7056c2bc94691ac9233ea06940489ab1b2c26a4273a9fe09cc26ac3f90c1909ce36591fb1c2612246f24003845213dc11082030402233c65d94ff0a3214746e5842d084610cc6e08dc71bae11f426a8003195e330413985e91b4232f4099845b193e547c1d88dc491a32adc2828ac0919f13dc110822904061d1439e950a919b0b5c15048c982e6511a14cc05900b60a62463c6490c963794a888da4918b11e432a86ed0e4118f63ac936c8c6318f431848c39ea60aac85d48bf8be217dc33248af8626065c8fc489d83ae1bf4a7783672d7248ac9a74889857a1cbc9ba487b81864fda43bcee71e360c2c78448618d3a1b4a429cfdd055e3fe2424c2af209520b612491e48f7b08ec06187bc90571d84314481382e205cc37c41e98f7607a2406c5710d19202e2b785f8900701bc66b45bb898a16ea3f9c0c326451fae0eb93848fc7154c0ff47e1849a4a9c0fe47d9a0fa3fbc15690ce8a03140480c47d781de00c23e3c5190a1e481c83987528f8b0924ae247b78caa52f494844e5837e08fc27247b1ad3e0b8a238c12508e11e962a5858d0b161d8e03980308eab1824ad44735974a2ffc6008be7107e3012387d5c10b6a52c2385c6e109f621e4434930c8e0b090403d92512bb91bfe028946c8df3489c498458f8b1e5932375c28d05a1082e34984f908ca082c45d400f801e5b42372c00f2dad041600781048dbf003cb4c46dd801e1be2350c00f0d41074600781d08d77003c79946b7801e30aa34bc00f0fc11a1e00792d68ccb003cb2d464f801e591231dc00f26ad18be007966e8c27003cb0140c7801e031a308c00f2b95008e00780228c17003c3084607801e33722f6c00f288517ae00793788b93003c91a4557801e49da2a9c00f27791546007860a8a93003c8fb4541801e4962103c00f040d14e6007923e8a67003c8f04531801e477a0c3c00f030d00c600780308a5f003c2ab450b8b46514a22cc2ad05623bd2207cee3055e3f421d1d05705563be21c6c04107450e1e11388be86e31d6c1b843838c0627b21c0c0712d790d6e125838286471584a7140ed81da5572190c5712c61) (q (ReplayFast.packedGroup 6 0x24d6a6b86d50aea1992497c6b703bd24b609980309257045408381de925324a44958a47029e290a495c1490296297a494ca511516051c53349278a721c72492c5312441248e3f6930915c124861a087ec923f061c25e491d817600c248dc30f0626410a48ccc7d067e314a2c4c179066a16242e049178e8e13ca0cac56b032924460c384b6921b119c17e49039206243479d82ab215d243615682b11e01106e2ed841a89d713ac1c346dd8dba13ca484c37902da083a483d2250c5653e2482cf61062a0c2487149039dda40bc1578fe49203142427d8b8283a7074c47fc1cf006123f6369869905f912ce25993b491f73a741e9912e91f35ae4a7748f78d5a550428291aa91eb08749ac48f386f606040ef40e381d6038c23048f186fa060c12685a9109606bc04886b68a035abc2808f5a91db0f7423448eb81d20b42473c2c32d712396036806903bd1f3e7ce91351d4623943c787cf056a405a472c05b07aa065c01b808291c70d740ef48dd804e059a46cc1ef03bd234e46988d91f7e12247d248d988fa11fc7d648d3abb63f2a463c6f30e4122ce2df94a8916302d40ef48ab8d3e1b4244bc25125c1220e2ba82eb2d52194432986310bf1207e34e84bf0dad200eb028e5889371a143f186510ca6126a3f1d6330d09000e00188028b1f000c2c7479580061f8a318c0030c610e66001839886e7000c1b9449d800612721cdc00307351dfe001966a8ea7000caa745d1800617423a5c0032d6d1d1600196ee801f000c007473d8006530a36cc00323f919ee001957e8c9f000ca07410f8006043a325c0032b9118ce00195e28c1b000c61745c98006592a2d4c0030c9d154e00195868a83000cb3345298006598a28ec0032c9d146e001901a8a33000c8dd44db800635a226cc003242913560018d248937000c319446d80061b62235c00328f5119e001939487ff000ca0d43f5800617221dac00328450d4e001855286a3000c9cb42ef80064a1214cc003160109ae00188b0846b000c94b423380061502117c003240d08a600191fe8443000c8e7420f80061d4a0efc0030469056e126963e80bb525c20e862a80af1994369400d8006099438987170be24a5c297400380ae017426d851d0a36003400183cf29ee083c233873d0e9634ec6e9804507a2132430681910da253f46fc8485024a378c46c405d89b6000c1e7800d0a3606ac264405780060f3c006851d0c8654da001c20f001a119c119822f044208a4135829907ca0ff46fd8dd300ae157c1778e0b000641b424281df1032206c8f4877b00ba056c6db9279068624c202ec3511c35000e0018dd100ba10c46904351841e120c2af81df1046207c3d7888706a10bbe135800d05320ff46e983e51bf6083c03a846729fa53fca888e1b1a9236a424781df05de192c40c95ff0fd2509c702429984d60fec006426b8532146c263826b1add0d46107848f008a119c0018dd10a32483c26c960c85df083ca7e95111c3611b46d4429986a20644356820f001a119c0018dd10e7a1d2c1a986d303560bbc14c906d0aca15a42178e228533083c2338d51090619242d4829885df00341a8874b0e7a0d4c36981ab0da20644356851d0a3653dc107838f08ce14641fa951108ea11cc09080270c8e1534147841b05de354469a8d41076a34bc6a185a904c60c6c02f8d030b5601041ff42ef8a3a146c00694f7041e0e3c23380452bfe38046de8dab1b1e381c2d482630636017c69582ef07ff028c3bf43f5841e119c0018dd10a32384c6a38569112e0114247870109364b921a9c3510d5a083c006873d0e960d4c6e986d700ae157c0d58d3b008a50221a9d4fd08ce146c28c86cb1c16304c60a846518210d46006873d0e9635f4a3742999a060104925420f91ba3702006ccef05320f3c26d800d041e00e4233873d0a361d2c26384c90d5a1b44952835129fe47ec3a2856b04da1f4444383530cf637041e983f486a7231c32483d31bf10a66107826b88ce332c0018dd111ba10c42178d19056237c2006c20f08ce2374006846b1996379a006c0031ba210c4006829911ba050426a826b00ba346214cc0031ba208bc11081af06a610a414c43538a360f3c264846a8533083c2338ccb041e00346f38d3f07fe065c3ca420f9ade3394006822f04420d4c14c8141032e06bca9786ad08ce358c2948dd306a21b2c6b38d7907a6083caff429986a61ab467284671a5a0a644418dd306a21b2c8fd8d671af2358c107848307a6584a1a9c74b1156374c1a883531a5a53fc1fc9608915708bc28d8221110606bc265488399ca003402b859b000637440a0805d1a0e10dc6b1870304d61ad46bc45a9800610c46e8452988ce358c2af83d720da35aca7e95111af211b46ac44db9ade000c6e88431085e34841588e1888d733f40018dd108d6374c1eb84291bcd11ae46e846a876b146c28c8c9c853335aca7f8d2c801b08cc11782210452136c0a081af001a0f3c14c400d844208bc26d8141035e08cc114800d053335f46db400d844208bc26d8141035e119c119851b045214646db83ed1b6200341ff8dbd253a1ab414c400d8282374c00683b489b7356c6758039046608bc28d8221045234d46db8529098e132c1e781910b5236c426d8dbd0f2a0d446d994cb08ce1e3c3e78dba8f2b119c6e9815b115657922d4cd350006) (ReplayFast.packedGroup 6 0x1b4265bd3c9196e34a2593cb271822051c5c04d478dca145a64ec76b1939176eab785288baf175c2ed4d45869655b26a1c0290465350634182329a6b011c69a4d3f8e76113a65bd3c9196e122c8da4d3d8ece25da69dc7670e4127661bd89d8976f01045db4d35807e010c76c4d3188fa467a697c1e1224d283e3b38a0e9a5b180caea4d2b8a7e17e2694d175091a45b2692c21b03f928360d58a0c92131db4484400d8bee0032457c487115d139627e84e487330fec1cc4055843a0152684c2431a11043e054810e8d7700a435d45a9849a16a24fec22d13f9277e16689de928718b44a146eb8c321baa285c75d0a150bce0c282f2918f1dac4634d218ebe4ada076c17f01d9347e1f896269a3302540478d17805200c211ac26f04693446126924e84ef097c13b4d098c06588a087c01f021d16b630085ac8e7b0dec39e4d07849a592246ac58311a9340e35b93f299ff45948b5848d1f4d28860148a2099fb1d7c3ac8c9886670cccab28532939b12044e6916299f71984a5e922499f30cbc19a82690d4d18eeab2863a99df0d246434ceb868e0d1459b4b2b868a2caa4c6c98d0672563a672cb2518960cec6064b07a8ce0ce41a28b0699bb1b943694cdb8276077a66bc0290bd90c267cb901106124322510c55114410aa605a82a89397468c4e592cf11a5334e1da874a93f31d644fc852282371a74b69410b8236042c0ef49c99392083a664c7690e45283e3328a0f0e26083a65dc529274d32be14a95f0993b1bc41074c538e861c8a11acce30469314674a90e5032e3e3a61cc0290406081402586b683a307442774917844e245a617c2ab1cd530ae1af937e97ef52345fb4c239e1e3fec1559084982b426479182ab2025304e1f4821497ef357468982ab1b212fbe070949092af0bbc4ab4bc78a121c425dbc0451da52e663528598972b42ccae98f449727421c78882ab1ff92e461bc81de971700a4372871e96734054156909a9667013c26d407d807201f2480c9012b2a2e22580c4f917310f36037818307992b9e8428ffb055a43ca1d1c3a31fb52b8e02396c4957b0ab41588f048daf1b44a3586d6956f39441568e6a94d314ec9714a17942e184a457c037115d29064119212947f14c40188221036528f62ee82a29477440478882af210d28e62ee820e946f4c846374a359de20abc7f44a33a64231da518d12b1d460f5c8a44a2f93a20e84157897c91c70dec0c688e3243528b68458a2d055e3f7a516cee7055a3bea515c4f7258d0e1e1b08386945315141524a2785460a842a2957a944b28945958b0706822c5a0c7c69d031d2896a74833f06963142511d321164527fe02895b29247248c4ff8349176d27fe4ff8aee895f12bc1074a218bc214ba50fc21f045a06ba50ec0b5054d28662b78a06942f013c0da46bd8eba1af250ad5451592053c57045698ad215b4afa904a932723a44c94a13868e0ce45b64a1196fa2d6c19e8b668d671acc28484fb17291bee3a4873b0da51bde37b86fb0dbd283e33286ce941b1d3ca674a0b92824772504c6b52149281e2e885f894034b64368869f051127fe19e8ae293fb04dc48646fd8dfa51021b9c57506e61a324fdc76f103d27de2fb85f10d4d21065da8841178d27ce2a0928893df546cb6c8b3493db14ec28d49eb87c24b54b61920c93d3030c5b048ab8ede22aa001c0030795279e01380f293cb37cc17e49dfa9b608744ef49e1922a11ca4efd54b0a8a146a4ecc6a7041d27464e88e2f07ae3ce24eac5472511274e3b3851893a33cac79883d51c59273e4e79021091a409a4e7c48b091e41124cac995236d273624588d29397234c24791a293934e6c352852e938f1a5419e943092d745ac87d90d522ce25ac83549059ec22414aaa90428f8b134485084c88e5b09243e2872d1b9d27167a38e3088af115c96a49c3987e31d4a198b1691a3234427c84fb157927061228a4c937f141497a49bd82ca095426d496592ca3b124ddcbef1c6126e62648767214126de79a86b51e6126d6242848f1e8526ce2a083b5251126c676c8ee109063b6a4d7cc85166a0cfc62a49ad935a122c2469102935b43f4247911c935712247c549a9998e14245c849a78a0a2e7a4d2c48f091a45924d1c58f079126864d08fab1c8e0f4c7d849a193420f5c1e88e3e934338f41ea8fa0933f3ebc7d483d31c891a9e35386a30a5d176e2ed820e933b500c4344999a1724d8a4cac48f091a45ba4c8ce59207e0f5c80f498f8baa14ba4c6cc3f067a31d2259c06f0965262e05880f2931352c42674985a1da44f435a9140930309340fe497f8d6a44b24bececf22a63ab41e88eb4874339b44be83a11cdd25f61e883d31ce51f3e3e790f292f756545c049778cca1b424b9c0c316e525be0d181a903bd25560128955224125ae35a855d2a1125a60568443054124f649e8f2492cf253c2fc4965832e3f124b1c1971f2d1f3e3e7914892c31d9c38f495f844a0874100495d8e821cdc36841f983f207cc0ef495bac222dca4acc74306421c824abc18f03bd255689983d71d2d254e126884a92a343d418a8f82929f1994119494d809256b49f985310e89252638b8528928f157c7074945a02a0f5c7284943aade181a4a0c1a5035a077a49fc313203124f635a8f2892772f04573834b17a124e62de876d24e6055449bc2350511))) (q (ReplayFast.packedGroup 6 0x40527acc30f06223e7a753cea724d1019603282889eaf0a34a584f53a37a3d264c287ec879b0f340db4f4785060cd27a2ce7306962b827a1cb5b06962b2a79fcc0906962bfa79dc13705f13ce6300860315d136d66da92249e233f048d584872331341e68391c700e53b1e8c28ec6922304d448847858f0a449276ec48d1e2113ae00c931689533b7415b90270aba408a253c4a9094e13aa79bd12719e2404a66cc37905f1192e03383e519b107f632581fc9e674a8425e4ebb891233c273ec3d11cf91a8635093d88fbf51743ef926280d701ac07945c98e261c5c2e44eb59d8e120c75d46a78d4e0bd4a66929097eb306c5ae96f917e9353639793009353377c6a68cda934f26a428389a69a0f00a475a8d068d731d7c35c49e7a43e136c4f38168895f150425742a9840649fc1544c9f993e3292798c0ef05113cb677b874e9e571c5c792c5db0d153c8e999920d295d3c5694994fb0a8e1b72788c4891f1d3c2e7cf848b22593c16112821d03f93c065a688289dfb1d7c3ac8761199d247648e820e8faf03ac3eb4efb8ba2589410743a98e760ea23c0c7390f012e661e08b989df340d424190429def07dc0f881de91bb005c46e491d846a186a257d2a109ce12bc77643bd877a1134222891c9deb1fb4684cafb0252300a5f4caf7174e305c5ff8d0917d13bc632f94189dc71bc4b784edd856e15ac2b091749d5b3b747568ee29ddb15049494ee1a34a3b82698cd312ba13b8e80e90269dc3458423f91749dbb411481b90209d5f46d48b6848323411f0e3e191469d4f5874753847f1d5d3a4661684fb184d34c669884891d2134c6698916a9db713e42828c36993f13ec64f4eb3849a3aca1b2d4ef027e0d941b1865d29793b66b568f989d9f07342774ec98842117a760d2b118053ad610181c90bd53ace102927f2a713ab6244847d20753aa61ba968899674034b108fe08e9b1d043a4874d13912e465c882fc8b5b321c66185ad19653a4623f915c9d1b163c2974e8ba0263d6c0f08ee89d134c546dc4e878bd64a52741c7ed15f20d2c6004e75a0260c3c7cc4e73974a2f2c1a48ae49ce34c8439a4c9babbe4b347de84831f551dd6a15918f22aa0f548ba464f8bba0d7c3ba864e955b32945c08aad27f2326a736ce3d2529315e7368e63068e0ce462b4e6f8076016409349b5ab7632624d8c9b5136139b67318c43067a321a4dac9b51f9e3cd24add32112b521ee124887a9cd7478ca944e69a9e213d2733cab1150e0d1c54f4e638fda300c1a08bea9cbf02c44b74e4d808a00ec71d4e4b8a721c7a723c6a7267939062989294931b263472048b1816222c2720c7ed17d20d045ff4e3f80324ab271ec0cf019214c259bc1a3072f154c9e2402b966e2c6c1a38afa803b00740158396805b1224383802c935b3a344d690fa934713244d184bc9c630084079813692fb25f41d082ad0e51374634d8dd0960f519c5838b17067630fa717c201086207f21ddc3bb078213224b9c973153d38b603d824925be4d8a714c75b2cfd37de34d8df69c473e3c3818f9a956f2adc7514e1bad7210ea70cc24926192caea5884c891373864ac88b2b0fd900b6016889a935b0f4c88349ab935a3e144d58f8c9473523c51c885a949f2ac41a58a4e9c33544c63a401da1fe00747434e138c860a4a708cb25069232620eec3a503ba251a707c249047e290a704cedd15ba2d147048a58805b48740164e0da1fa332c8014e0b9ff6332c8724e09a7f22cba703cff1060e409a702ce0506220c1c7264e059d060c0c73048fba17e3ff418591028ec723ec89240bb817618443b14e01a5560d4493e4dd78b6a375a6fdc05109b5363e6c790ec879b0f34200477184aa1dc41c54df984ce368210fc21f045a06da6fbc7410d32288214cc267009e02b4a478531053137d610e92f69be71d9ca834df18b16000a6f5d32118e9379e821903d08fe40d26f2c0d925bd13ae27581de9bc713542974ddb8d4e0cd26ebd4b1078a33dc2c983349ba7501cb0f4dc58c3237126e8c69d0795373e808913f055a425a6e5d1ad1c223b126e3ce5907aa40a26e2c0f105a1115e22b84009b834f4443d46ab841e163c3554dbd8d4e0cc26dbd219054d212677988491fd536d6315813e9b6717642ee822e8263556c3578131025e24ac9e2467f826e0c0233cc0512ca114ae33f852b0cf136c6a1b924110c936be4468d9c9b575a7c3444da99a560baa6d2c2c72b01368636386c1046614a4406452d8a5a22126cec5e90c4914b6397852c9b33180c4144d93818618126c8c13b06d1363eb6d901092a325447fd4d8b826e0bfa6c2cf0f1afb3fec15890f284af095c3b7838a9af723e448348ff86ca0d9c14d88fe9603141c2828b009af3048c09290dc850f1a7c1434d6f9f4e3ee423e8fc09ad7579c8a442878aae0a1a695c54d1a5535a607b8c6e9acf44fc6b2c87f1e41358e24091229abf3d24b054d5b8ad646e25a6c6030c022d32143c2870465356609b854893b31c5c38989d89a4b088c6924cdbad36132a4e6c2ff2ade18320c3c18709720fa425e4137826e336a4e5c22102cd234e4e588d3091a273239fc74d0e7e1b426aac5750ba21c4c2fc4287850e08526a8d2b117fd106e38a86f1083610ea669ccfb1bbd13ae2758cd29a9b18ac9124d49ab4a195c5c8c13b026e2e4417d4d298ece) (q (ReplayFast.packedGroup 6 0x388c3818d2e9f5b0a4c7d683a08d4b1bc448a423988ba3f8c35282390b621b34362856f05c210bc7f58bf7140d3fae01485391a751cfe170950708aa0f1211cc6a509860a4c999873f12ba3f8c11c82d5021a094c170921f09b628040288767085e34ac4aa8421122a3fb2352cfe30472050416e82e1098e3fac146965d2d6652c4352858b2a0e5824210842f026a4a8498381d703760c048de87ed1846315c99092cb14213fb64808c149fd708e40d1810d04a60a4c1378ce303be3f8c263842b05aa0b74170921f1f5a0e846698493131a2e4c6a84cd399a6486a7f4d32116e508e612981af02fe57ac50f92a72c720b541708fe300523fa42b785b10d8a1b342e8896708aa10bc11c4fe9852637ce5008df30a353f964bd8d689e571a24170857508aa3caa7efc0b506ba529c6c54fdd8e9a12f27edc6571ee13f6699e873907153f46b4a8fd122ea158c8b94fd18ab615748bb4fcf86ba3cea62cc339068e3162490c92117d93f2eb6483c49f8b1f0450d4fbf9f6e3eee876961f131a17543e088a11d853ede24991d299ef115467b4fb5931a354278ec3b31bda0f4c48143cd879a3c7414943a18e520e8415589d09f63007439483110ee93eb6038859708ba11541e44fa5a6660b446e2959292b7256c8a14d558e821cdc6aa49ed93da0a4a7a7ca3507660f5448144938a8e14fc2e084929cff37c46e3d33305252af67638dc7157a40fa6e3cdc7061639fc1ea90d8957b0c2c8704a359e9e28d455e8f4e9ab709b4afd8d5a8e8f1d1c38f49c1849627027d1c2ad1e0d35eea7c8d7b24493dee3ac85269eef0ab48474127807615b409349cf939e3d727b0c4a511a5336611b81ff2b3d270612489c0921b33644864e8d8ba23a327a5c0a901e53d0e37192f496132c2458c4f3f890243e248ec5d112393c36881830b217d3bbe7a58f0d06163bba799c33b18953c762cb840088af115c7094ee19e861fb2166c2cd13153abe7708eae9e1f10bc21084ee9db7404c865830321dd24d631c89349d672e645c991bd06f2119a748c5bf0da9327676d8e90973f191c23949a992a254e48de49199352246246bc75711ad2e66a0989509717032499746158c2a2e62580c3771939277e11289de8dd703c43754a2587de19e2496c2691259263e133898e938728944e1494d805225323e3c7670f8d27ae4f58dd692b31cec4ac449b8ae2126a4f3c767171526f61bb89bc927b10cc49e497f960253d249ec42b085e3c3c0fb8255251634ac1c58737013613041e7845107f2108448a8255251634aca8382d3052624f45c982890fda007ca43897e927b09549458d2b07161ce41bb96bf26963acc4f38017290e3ccc7bb8c231ec20c445cf893c9e1f10bc0fb809b079e0fe478e8f0f1e7d3dbe2fe85ff0f953c3e171878124ba0b8c14991bd058648ac7b78ead18460c447874f6f98ae308a78ecf1d1e7f0b8c14982c31e6725fc3f64f1d9a563dbc5c94f0f973e3ca2706cda51f0938269bf88c7143537062b783a6999b423c1558f1c973f427c1559018972f33345cf84fb172d08e6ac68e0c83ef10cc228842f03ee178c6e082d32c3e17549bf88c72722202c4c282389b8311440fb85e31b823c3cacf816512a23822787c43308a210bc0fb85e3040a23740ba927f046e363c704cf3f21d9370621981f72c3d34261f1807298832544a1691bc972725448e991bc93530d2c62042399e1e38246848239135236646e08ac2935332d4b798cce92ff26a4665897f172538361d495669c17488c74f4d0997be29f45778bd504825bca634cbdb18d2331c9818cc293533d8470547eb8d6e080a1dfc2e3077309fc16841f788560efc0b28433077e07dc28a969f239a1e044d483b9099623740ba87eb280204fcab449dd87f657ca4d4c1f70a2a5a7c4d483cf077227724d4c1f7077e14548e68781237a04cc171928728263e3414d83f91a32521c14941f7877e0594219842f239a07dc69583bf079e0fec1f083f908420a4c26588dd290e26a44ee881d0b9a1ce479949dd8fda2bcc6848e0d172612244ee49a9899626a490d41f7877e07dc0b24f779e1e3054666c50909fa3332787cb9b14da3ae45aa4d918ba6202a0fbc3bf237a34ac8e994d303ee54e40998d910ee6132c6ab86a914323dba6c8c2d31cca502c9c843b987f63dea0fbc13302ca132c0b381f103ee14447ac818d03be0ee4ac243bf88560efa628c2fd1b220bea1dfcfa3085e132c16989510fda10cc01483bf0932178c7bb83fb07c20fe47d292b51e1e314449e81971c9a030c7c882091f350efe102969f019e18dc128881d1a56080439c81c7039a1adc23c83be9f4f5bcc5d44fa595fe291c75c8ae09eef2d847bb8b469f47132c21782e31eb22bcc4a887ed13563422787cf8321de07847874f3f8fda3cfcb798e82935326a42654f8d82663e327d0d1c522053e368e98ef105f125fe4bf91289ec33d8480c4f878e4e0b8a3e0c5d50f824dfa7c2c64f041d3e069588c869ef70fe47b74f778c06383c41448bd917a084475e4e0f848a383a7b8c2fd05f604ec9404f6f85263b0613d82e29cc7398c7604f6daa72474c0c087449eb309eca584f459e8a1fb24a8c951127f3d6449f8f5a99b7024c04680308e9b1ce43a643b989960ee466d4f6b84922a127b3c3e3089d3d4ea9c8f5294c709245314f618d6a) (ReplayFast.packedGroup 6 0x48941c04cf78c7e15bc2ba857708420b8c36a8dfb05260b2c13e82c904f639fc2a18e6b19ed39fe149827b04fa1b542a1853b230239ae47895989bf718fc171842f08660a2c10285431cd6022c6fd4e6b809615d42b786d5285a059c9f495989cbf022c2f54dfb834216a26eccf891f8e3f0c36a94c89ba71da42b887130bde18b44a48de29b87362c17f802701e535061378ce304ca35020c7c519031d368e41e93128c7b1d646d1863c9b7f21bc10993109b47084c9af470581b2180c3824d7f84de52c26a8ce6b0969350e6e98d669a6b559419886570a5d2ede76a8edf055a3b4a1c1cd35176d032e06583829a4b0e0c982940499bb1d9c45f85f119b931060408c40923f1a7448f47e38ae21f8a629c73b18a533de230844f19db51c46e34161809e0204066816099af56347924c2fa3c603fa4a7c56f129e59725fac48b19e12fa604587ac947b057c0ae826700621adc72f4a25880e3cd24f6c7d708c10c368518cf11fcd0bc618682f08f4b145410240f380c203ca39fce2b185e3942311d27d087517b626895690995176e28a87248b2b02041708be88ad33834b6544bd8102059224bc2a50542177431142a98bba0a9213cd1cd24fe19ea129cf971e42078489d42318e665122116cccb1ca1087e29d853f13c90826122824b15e902ee692867b1a4a0ffa04cc08109a1025e4818a3504120eca044c58304f1020625e8081012e022411682e1043e026425440818102033425e808906f60de404b80bb2ab2094c04082270406087c671826f13ba10a46df82a927ba11540ea8ce31b5a367c6ec8ced092e370a05dc09701120204113821f19c609bc4ee8231055205740af82e1147a02ec7f144bd812e35fc04444a98d9658d205dd6970b8e162c05d42a9811208b46d140898102033404440e58bd606ca044c4bd01120aa414695590052117404084a902be094c04b87eb239a039422a81d4897b12a408680811dee068c2178d66855311742548089144a043404082dd051a094c04b82d505c25acc7b692bd097a02041709691005205740af82530fd64734154801f0f4a171c7f144bd9dee07c40c181a31be23eec6b344b386223aea254c09717e9022604b8119095202045fa845d0112472c3d682d513d912a65fa808108ba0224b3e853f02be05742a185ed1eda14f4214896713fe068c4b78745039207348de8725193a0a9c60a408988ba094c25484bd0ad202240db9245079612cc78782388ad302045fa815f02ba12f4086896f039233da25ec4a9097a1eb404091cb04a60b54149851b0a76151c11c85951e3d12f60408bf502be05740d18cd70952117416a810d12de0a4c0e694610ad21a2479584c7273a12f22b4c081039a0b8436186c908aa176c2b4843b0bae5b7a2b4c00d110512a6254957305aa15a4a5782928ad32fd416e82d5095255cc22e82e101121b547db8ec3131a40046a844a981022fd4129845d08aa04340d184a90e8a1c3c26182d505ba19ec5cc8fad1f6912a60408bf502be05740d18cd708ba094c263895d021a25bc0e481cd1a7618cc01480811d0e1d1422a819101ea12a47e5873f087512a6029802309522e642b48c9d1e6d335e66b8ef697eb1f84040416f9df2407a040c08102de3732040c11d023205bc0da8dfb144a094c92287ad01020f8c73f40819bf6115404080290ae205bc16a8d671e56220c4a185b10d82350a040c45508ba37ec0b782dd04a60b540db81810f5a06d46fa808905c2136c00b801b010246f47f485e3280e3efc16783630be21d8c5fa40819e76474c32f854d01013fa6b658fe293db094c4f6967c9bf705bc12981b703021eb40da8df51bf60a4c16a82dd0a3614ec2a385951e3e0a4ca5784011d863e2e4c690ec9e3f1b54b69868c9e1f5b4c97f4e238b1e0f2a705c0591d091af695c86bc9be7180c6f9416f812e05ba6f9c23f2651358eb4d921a82df04640b746ab8e261c5c35545699d4e01f475641b98ad206e2697c48b1ac533de149826500e200c2632d1312286382c80949678af259f239acb5d17fe4b446084361931a551c87a42cf8ade0b8416a85b11286259a0b7c10d02de0b3c1fc8735147a094c16a836106f20a8460cc01723e90d860d1896f0cf602d41b08da50db128f6170969105aa0a8c1528379016a25ba39ac2cf07f2094caf586cb05ba115412981af030658e44a8932105aa1cd24b0d0fd06d63e2a167c16f0526536c16a810d04a60b8422e82cf290e007c05a88f31096146c26385472a0e00346f942cf85c20a4c22a82cf08ba536c129896118320e6c51e83610de623cc97f851a9833536caf581a312de19ec1ae8361276237fa4b0c29329b6094c6328cf712ba258460c8517034625bc0eb867a99ef536caf584c7034625bc33d835d11c60d846ff921f29753196a6d96b9087637ecaf5895d183358e40d792a7295a30641b34a3784de338cb1c92a70a35287e1d98ded07ae28d24add4b1214e131a470cbcf18ca32849818ca482df11740b742398a7623820b7c23905aa0b7408682e11fc600a44ad816e8177108405d495b8aea36a490f87170e26256c3658293046a1b0c13786e519c617424adc4c727fa1a2c90d849282df0b84014857504a606bc9538a1f2bd6060c67b816f0d5a1b2436186cb0ba2281c21586e50e363c3c2be83a1146e256c7f48f1f256a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2643cac7951435026616a8098879320a4b6640998baa0a9400f80992a0e5ae450d8577085e117422a83c926fe18ac00b880b09aa047407a89551882566c6324ed5a37e14bc14182fc813310bc04c937f09aa1bcc69d409988ba0262769c74d0cca133a767d48d1292195c16387c089ab15d42ea82671d9e2284a4687130e2e1354297865705aa1f02767c2d50aea286c76793fd1f893b3e13387670baa1c4c3728235023a0a4a75dc5f70a722722749c5cf0c353a1e3af876518e939fe2828c6e9cef517c25a4e73950e030c5ae46ab93b21aaa381d2732bf21782310c0590076159429b83d70b062064b629255080e1c0c8f486210482480c6f742298a7208a220fc41f0e4d39ae02d94b32901397e9998dc52c823e92725c26329a90cbe0c4832e94031db4500448389063e8488e44839c96444c24190fc9c97471423f90f88a1b43bc87590e5217a14348744e43920244ea6e9c1fb0e49342eaa088f499b74e746298232946f1ce43a087491729286608c94951432116c6854a1999c609bc0278dcd052606ac08884eb02cd251e87a90ef0e0e43ca47ec4eb282123d63f68bf1068230323a8c52f0506391a2e4c5751ba617221c1c56f2a0e0e0c2e0462d8ea21cec3a4862d14311afe12680291302509466d926e859b0a440da416d849a05b416681b3053e27d21b1d1192d261afa14fc0291c790a3e9638aa282db0de40e5828f09b205b412682cd02ba057c0fe80a9238d0a3e14782cd23960d8a147c24d06f2072c166815d02be07f40b680ad053e50820fec02906a6184a0b6c15d059a072c0149681051e05b41b1875303f6057c0ae81cb06f2093401480e9053607f4309475381020b8a1b1c1cb1f1a0d8a147c15f02ba0b340e58379049a020401490a7239623cc47280e90fae262c1479273283105b63b6816d06ce1f7447e416d82da49ca3a2c2e30b7b0b0c14943838d9a1b1450c43738cf20a4a166c1cb06f200a41668e43049a072c71742cd898a072c1bc824d01020e0c0d581a302ba057c4b780e908c2384c23085bd0eda072c1bc88e5059a28043a98b6306e63f8a1c1c4c5010211843b681cb06f209343a2842f085210c428a83831282384c47a82d7146d23d697f92d8870723d40e5824d098a020423084c306f253dc17782d7131616f430e8e4b146a240c6f685810706251a725ca3512060f446f64745898a020423081cb049a00a40ff80c91c7a1d1447a82d701e5390e0ae815f0799382e17292d29bf70b1cb164de39c16416a6ecce93061639da507d5f9141d35e649f94c71f39304e3a18c1324e503e632480f89ad31b7c4ae4d3f842e04c267bc21d045606ca677c027002e0a6c475423984720f2264fc57129cd2b560da8ad4966f0f842da46f58aee51a2250c58b026a51d425284750a7e1bd40ea844b0451085e0d48b368143216410b80a1094130e6040815d1c7d2cde0408b36816f02dc5054bd59392388a2d6c5710d9616b49774b95841e0e6c9d88206934f0f84268434b9e8a39cc1a3834515dd00ae015834b19d633ba1a5c7ed0696300a3a3c7251dee47243a348ad80521d9c2d885b71c951fe630192ea8e971a0436f471d8e721fe233bcbf31ed6301c3ce8c048b5b1c6438a85291bc5150e26590ec896f1bcc3914473950a4efc52644718fda321c0a58b22888309f4171440584a60b8a164c71d05920c321e6c7d712dd0a8615382a10a8a17641be8232861b257438e42c98dde1bb436f425385920a4a06ec56b062219dc1364065824a00dc2c08777108e3dbc3e58e2108e2101406e844080ab18fc3ca85750ade015412987950c7e0f34230842100aa0b8c39385750ade14fc29d828b294252c436a806484a70b8c36a853f052609ec032c9850b5901561e68795085e15d42b78065086615dc1698055061a363c0b2825311590c368ee8d4283a312ec25b87390e8213cc3a5405585a618fc3ca94770ade14ec12a8055052648cc239405584aa0b4c31f879528ee0f342ba856f0daa10cc29f828b0122022c4d380551fb216b202ac2551fb218fc1e68795084217dc230842f0aea15bc03284330aee150c5ea94070a6200c451f81b300aa04cc69881d1172a0c34468897f01863bba5eac1910a7e156401380e305fa113c3a493d9296a23840b490ed2daa24146ec8d7928f9269e12a84610a8614eca50844d109628fc05a961e861b43b4b6a830d19e20aac79745ad97261fb21e6c5f7187218fc2288421085e15d42b786d500ca15dc29f85e317aa026c1e68eff04aa269c2d68d31254218ac7a94c398aea15bc4c24bd58c7e15d42b786d50f2a07da5c5c6010c062f524f5c32d051123869448d30915b565c5ae4795810201940b285750ade1b544a88f4880cb15dc2ba856f00ca02043ca845508ba1b5408e82930b6a3b0c44d90ec8f2b0b7403246bf993e35a2239c7ad0a35019631f8cf7086610bc210806505a64e4429e82a304a20ddc2a1847308a22e2c35f84eb0f2a0814112804b013a20740338d3e8d7f397c0ad447384a211840478c3881df09248ed40658c7e33dcb4f8433085e4e44210825106ee15d42b785770a7a14ec14982d3115a03bc230840113d60192077c53f08a22e2c6fd83a101de11cc0e684f31d9e07fc39b87431dd911ce2398d3111c103be2a1853b1aa60a2400a80ef1c861afa6fdd3331e46) (ReplayFast.packedGroup 6 0x429c0408ec083371a7c853808103363b021e6c197007d0e96492853107f64a521c7c0a502ba057c0f883cc863f0b1c7e24231a652168c11841e38186078a174c0a5116228fa12ec0a5049a24ba007c181001d08e612686ba82f702942b786c70d8216c42e886e5140d00fe7ad80a11f1e00fc7ce842d0911028612e8e3b05163da401f8f9d1eb60c7c0508f91084e3e6c02fc58500be011c12f8565071e32fc5718d5d199620642f282ad0eee47a43e58881076e3f344989393067a0ba40bd87f71a35028612e8e3b0ac20c7c7ad80471ed200fc7ce85651f060e9405280a104ba38ec1f28067007e3e741588ed72b5a160c023882310361f543bd83231b7649e47cf82ad06061ab47cb8f7304723de40d69675089a04da213c25d084d0c7e12e8e3b063e15861488f9a863f3d6c01f8f9d063e0ab47b9431f814a0f447c88f9704ba38ec03383cf014200fc7ce8029063e11341588ed7009202b4ad68d0312810c7e052825d1c76019c050803f1f3a00a470b94f70a8a0ac476b92dd015a56b468893f284bb3d6c7cb85611f360f5c665803f1f3a0ab47b982b11dae02b46d2825d1ed20b0c43382a9014a153429e895107361a2a12ec53710361dec40c83d704ba15941c78ae30b06188418f85e50ccd15862b08f968adb029465d4561807e3e742b2839f0c860fe47c185611f3215b42b886cb051a17047b4858b00b23e441e98cbf1996101c40c833b1195158601f8f9d086212261588ed687cf12247cf40a182323b5c01f8f9d05623d6a01fc0a507ce3e6c7ad856108663b5c01f8639079e02847c7863f074a332c7c188190556254418191e91ee615d46aa8f791436195c38b898f001a192a050c0a11a3e38ea31cc0a11c76589c31f8f83014a3e3c7ad84331dae00fc1f38f9b0ac200a431c83a519962064155893f23d23dcc2ba8d550baa286c767852f001a1c5c325c57d1ed2163c6ae8f91067a24c231cc0a51f1e10cc76b80a11c763d6c1f38f9b0bc600a41e88f971f2210bc033864b1f3215b42ba8d55073618e467882ab1ee635e42ea871717a918e60528d55073615d4014847d298e3e542f88949094a1aaa2b6cf8f1eb63e7c4a88edd19e1028621583e71f363e3c1eb807501410f9e2158291051a0f9c7c74427852238ea1f3ce3b1ed23d6c1f383cf07a618e47c88f970b1659743658f9f12a233c421784891f310f9e0528f5b0ada38ec02c85e3005232fc6658407103247a431c8f8312a2258c19d86cb126235e47c883e70b9102867ad842701423da2213ce3b1eb632fc41187d52bca00a42198ed705563dcca4382c30baa007c013937f1f06254418185751daa3de2050ce3b0a6e208c726825d10361dec3cb8819104a47a41eb855f0bc634dc02c8f231bde4d9418f943b11b61d7434a8171056603640508db10f263b5c213940b1f2658847b9479385561f7a050c2410eba20643bb94811c42302ca1b80a1112114ae22a8d7487fb3ca480c82b122990eb605287ea86fb022c0d7436f86de0dd45e2437b8c0e53b21bcc87f227d0dde045809103a5089e1fe8d0882af0ad43e88887061e1ad424687070a550296113837d06f236b4052815719c609bc14983ad0a7a0a8c02695b31fc503e63e8888701f1089e21680a482af02940ab842b17ee37520abcdcd1a72525404080a50ae636b4113837702ae3474a4c8b2f23e6107400c891719b258541bd41579a72055c5978d0082af34e46e68d231612337ca4a80f519c600dc68684811a1e365c0cb87930f56055c1878d0486f72cbc2cd89511b3e190c1bd4d0d8246049468694991a39373621480a4965f36b433c80a496130fdc052491992322c245974dad814a0fb46e64d9f99c636b418d8d9e9e5f1a5435c4d138356344a795c08b012200c26aec55f2811344ea6294ce97432bcc04093fe814b029405e8ba117ef0ac46ae416389d6058a052c0a51a252fb6091815097432fdc6ea437b86f60df41bb8ba117ce032c5f64a198caa51d2052ca1901493c9e2ba89350aa20e6a792c4a529e13bb6776912a9e433c847ce4ecb83c23b2a791c3d72d893c8679381e122893c3e21d84532a313c1621d84512a313be6788848d0902467a4d2ccff134a122c8d54eef80b20f5c92a40bb9e0a02ea776cf7720113b7e12292ea9c9706ec9404dfb8a5e14e42e887229bf316f415245138a2604fa1cac3951c9517662ec8dfa842f286410b464f8e6e193a14cc08105310e6650c8398821f286408743f594320fd26d0c5d525b9026617080989af7013c06888d983ea286446c4a638496567c0408a6293474e944d14d07849a341a6acc37d1ab107762ad81dc8d4f15c46d0428786f60a1a2aac5550d4d106e389841a8f8f1bc43e3470b8eb21c2a1cbca19072d193e3a1864e8263286409848ff805223fa66ec5711bf127662ba89d898cb1b94b2a4c419bae354a3f5c8b105491f066df941e8f2b00a412687ea8d5f01448f343a78b720e9a26ac75d0eae32b204cc11d0131031e996890081330b5404c87950baa0a94013801f26fe031c04c82670f820bf48df85470526337422e96b2818f310403f8267188217dc63282230436031c217820309aa31042fb8c65085e10ac0c6809901020b542ea82a526fe1f046bd86af0de634c44a88d3b1de931962ea826705aa0a949bf87c1003e009c76a8dda9883)) (q (ReplayFast.packedGroup 6 0x2b9c46281f528c207bc3a9891f0bd65b82462d2a312fa2c1a39ad2730de218fc3b682e112c638fc22d88c505be25f439a8edb007e34bc4bd48cd8d061a043b680290aa2083c34d863f119a108c51048cd8c7e1db40568431096e23324e4c7131391335e0e68e688a5f15c4294852e8d9715c42c586cb1a650f961f280672b5902a605480ab131d33061fd879309a1163e2ba87170be2163c2974cbb8986059261ac77f02be1f5a607c7df2ace0e6ca6349538aea1c5c2f8871312a5302e08e8d1297d7018c03088d8816f02cc05b42ed86360c0c17647a180f60bac3d0819897bb177433d484b87fe212a5edc08105c24bacb664bd9a692409a5ebc95f15d52f3e0e58200978b2bac95349819a16315a35fc98103921afa5d5c2910f092d3e0148015003e05fc441892481d700a40af81a104b9039612680290456018407580e495d700a4048808b04b9207e014844d00ce09722d0c53103bd078e5ed8aeb03c6207c2d08bc4903f2f6c5758bab103e5a7c5a78a79828e23260b2803e903f0b7c6078b4f17ba2f64032935114f1078e9908bc500ca29e45ed8aeb03c62f3c0ce965717d5067603d824110da21bc3d987a3033a084c17541e383c64c845e2876f17b62bac6058c35169e2eac0a385bf1192207c5eb4c3583c64c84b508bc498171d846054c0fad42078a605c45b17b12fde0248a1697b7078c5ed968117892f6e0328de914f1138604d84e097ab10b420041e397aa078c03282e283c72f645fb8aeb00ca29e4b2b886f111a21ac44a87bb10da1ecc5ed8bab0692302c5ee81e32d3e2d3a5fbcbd900ca29e412a965710de2234435889517ee2d3cb4f8bdd181754fc2964bf780ca29e49a8928b17b92fae16f8bd897ab0b7c5ed8bc525620d1c5d54b95972a2c2c19c8afa972b0d1419f8bea80cb4c8403245a1868a2eaa251c5e92601019616e82d5178900de12281730d261d74a2684a326d621b4434805b113e20f40b98693048a128c2d2875d28524a64464936b0c92168401b806527b52cce01485c88b334e742cc89ca965f0b2c1714b0986060c448684ae3976e0abc1588f54947f21cc6ad4a3d8c2e0b8a51bce73150e2ffc60b9459181d283e7248ecb1c69185e30b83b8941748c41ac81bd171927ce14589f2940f3be47888f9f08fe3ee24f9d33d013927365458c291806516460e40a5814a3aea4e5c0a51bf527260528f268cff029433f49b3814a28da4d1c0a5139507f605281fc931f0294505497f814a283a1c1c0a5070525be0528cda8453029411445c9814a1722250c0a50941258e0528d3e816f029405b48b1814a22c24abc0a51729254e0528bd48217029408541d1814a07422d6c0a50b59253e0528dc284f3029413c40bb814a02ea4a4c0a5129d15a6052856892830294711493f814a335a48ec0a5123924e60528a3c859f02941674937814a3f3a497c0a51fbd24ae0528b32922f029479d4909814a3a32472c0a51c19236e0528f84894f029425348cb814a3cb2257c0a5095d220e0528ef69103029477d41f9814a07e243fc0a51345193e052864e8d4f02943534867814a27ca425c0a51b15206e0528df0901b029466e47f7814a36ca09bc0a5026d1fae0528a068fbf02946aa45d7814a175a3e7c0a513911f2e05289568f8f029451f4003814a000a3d5c0a512dd1e4e05289408eff02944a9477b814a24e23a9c0a511c91d46052892a8db30294441449b814a126a006c0a500191aae05287c68b1f02942c74631814a18c224ec0a509390e6e052839a8d2b02943bf45d1814a174233dc0a50db1199e052867a8c670294319460d814a18322a9c0a50aa514a605285288a3b029428e451b814a146a26dc0a509b5192e052884a89b3029426c446b814a11aa233c0a508cd0ed605283b486a702941a942ef814a0bba119c0a5046508be052822e84430294110420f814a083a0efc0a503bd18e616295848c5b02944d9462388221c9a273c4e7087517062e085bd2d52338208ac0a50512146c08a80de8c43036c73b45e59ade5a4c0cb928e8b83029413386891b661b1c36f8529058e33822ddc97f09fa141c2848cc08b23016c20343e789160f9a2a0c0a52ade15022c2d4851c35158605289cd004e38c2244c85b0c45109e0a7803e881b030c5c242f5885a3d3a175c241186909ae69480a50d061d9c04080292da61314261826b05d6083c11986f30dde0854b4082e31cbe0a9c50e91d514160a4a175c2eb2da509aeb6984c5010200a41358d412d0209fc3a942eb898a0204014826b8c5e11820cdc0a505f656943798021041e155c49b413bad02109c052813b0d3e1584694868325a6195c014826b0ea104ee969819b0cae2034052819b25a60bd4a8a80190276008401395170cae5bb40c090a70d3e0204014840d0b76535c99982eb2d520a9c244894104ba1f3c71f90b4881b5a0421342f585ea066eb40819a85eb4b4c17a868d081a02942c885710af214f429d85852d0205b485392d30d3e02040148ec10eda16eca6b8519245a130c1af8d47266625545738fe30e6a240469f8e748b235a0485380810c6a3b022c2d2d305ea429c01485850b220dec2e785750a5d161696982f50b0a1794b4090a70102170428c45e585d625722e0c76d1d811616b4090a70d3e0204014862d12123b022b0c28d214d122610e8800884f) (q (ReplayFast.packedGroup 6 0x19c4a98d3d01321754133887f19820ddc50e441f858e02642ea82671142252421087272a190fae379863f0132175413383eb05c60b1c107842f0e4215d410343eb8de613fc1c5821b0baa099c2ba8657001a376c1699407004e56921ccc149029e2bda1b1c14902962d72104d0b71e9a0aac82240618356018403188ca82c3107c230415597ba1b7a08bd4bf2d9904260b0811702120882079c0f302320b8422a85d92c3d03ce08c82dd0b0e0b842fd859b010211542ec828d01e60b547498a2d16562f6a08ac455059d03ce16e808105c20c84146959f041225448de88dd1b4a2cac7c64085983617a460b406d985e54a200ac11505be00541f5842d0862114c22d864300da18d407983990c7e02140aa83631756165a1b1c029019238f4239415588b61e92042c42d05ae0fac218845b0c8601b431a876d0a520e6421182e10d1647749f9863702f211ac275808524e6335c23d836317562c1a079c76d0c7e0b84056850d05ae03cc2c2840b129a072c28c80212b4a5b2a036c06d022b0054709406d8c7e10b4321843108a6108c22d857b05ae18d43b682e10da21b5434f8df70152161428680f3129a072c010890d2d950056321864508b60b84014828b00da1b5446287c5002a007c06f85531c8101b621682df051618fc16b864307d6116c17080290732170408a8ec302aa1dec00a801f00da01a406f8d7b1c822c1c57341158c860e6414582d705c200a436187b7108e154c9538e6d25fe0452423c64308b61b0c3db839905ae0b8423580df25fe0a223dbc2df0c6a0b5c22d845307d619141708cd502763d2c264846b1bbe096425347a585c2384c05481a505c24fcc229847385c20b5c0798aea88d7191431a86430192033c219842d05c202f426884c9274a1f1423583eb0732102c3d28e130c7601d416f868b007e2b9c4e0932108e603fc3d1886f1ef633923d2c40b0052247c14596a106ca2b9cae08955160d0fae22d84530b6a0b8470983eb07ca53dc26194d72dba384a39ac061089d1a2e8ee8a0127d601846bd4641807257f22f0c24d2bd5140e0218502813f027c28484fd1581140e0ca87d30c821f34423831511323df4281920e84fb09f42d44553834606a42a98029042e35ec03485ea8baf09246f295288aa33614573850d815a4fca18fc13f0f6d0bee375927d0e4d0a6e30580f2843f3714295418795ba2b3c1a38aca8217041c32b831f0216489417f82fb030e145429e8027030a0a9c9ce85ed1b9d061e32b810b05fe071ca8b824d0a2a08020b3c6f30a2a3322085c1cb0de62d8c18f85790ae214f4083865704d25a7c2868167043e0a2c2a8829b0bae0bf49158af3003213ac2a1810b030d175e29d82f32962346426587352b4e1e1444d455196c633843d2421fad3e16f414982e3043e1da41968635041d059e099816711ba012c6fc450d849a4b744798d48866f036473b431f820e4ff2113c71b0e2e1c4c2ba812f041e18c42198205044e195ca8b828527224a0c1714227820e04bc113871b086608148e6850d0aa20cdc18f4551805215d438987170e3619542689293121259b44e54337820e1c4c38b812f05aa083c3188455127d0c7e3898717025e18c418f83368a1b1c4c38b812f041e18c42ba845d066e0a1432a8657063d0cde40e82e2863f35b43898717025e083c2ba8631063e1c6c2198205238e473411381070e02076c1658619066e237467382d315e610ac286422788661c4c38b812f041e18c425b861905961c6c01491c7239a08144d280812a1a02341138292896f02043d8449d974e2a1c75c8c16825f19442ba868b020f1a0c0838713005204bc2f786650c6104be3b381070e2604bc014827f917e083a097c10700521c4c38d86810d061d9c142862f0f620a14040824f019a1e9442b91cd04fe53140e6845d025e350a1dfc0290aa10ee600a801f004207f4a624285856613742ab427f802e33420fdc2c72af1041e3b381070a2a12da083c1070f4a041c01486810d061d9c08581fb0102057c13f8715041e155c2a887b084ff00a44b78795011616c4142829283f7042c083969f0ece00a434188dd05421454629872312de471c0fd896708ba116c1df41fb88360ee4295410b8a2a4e72083c0290d061d9c24e81fb273a1c8c4b786ef03de1a0434181070e960a2c1cc8f1f182609ac085410783ea013c3a58399052609ac13f89a3020e1ec224ec49d02325a7c0148683051a0e64171827f1559127642d969f0052257c08c86810d061d9c14986c1093a0b8c3a585570dde175c2f0495f90b604440148683178a1454629895f05a21ec43a58398978b00a45e2485b80521a0c42d8bc58a8a2ab628a896e94734a8c31b8bd6944324b419941ff849a07fc679822517890b263b382c89403018c9f549a582be09724a4c5f10bea162c4a4487f83ee13422a0c18104b904be04082e110fe1504950410ba98a012c6ab809d025e042a4bdced91dba3c2a466ccff134a0f9c7e048c585ae280239acd192941165e17084531fc602f471f842d086238e4776803f22a2122c5564399919a1c5417080290d0614e493986810aa2165c1cc83fb01524fcc31b895f15d60a2c1f282148b2f1a0c01488cd0a72384c14186830eda18fc01486810aa2233438a842d0de61d0451c85391c26165c7b887352d3e1bc422d80cf0192) (ReplayFast.packedGroup 6 0x37d40da80811d860144230861302fb1054227410584aa0e2c39b87712d02079404082d3020a06d46fa87ad036e48cc0bf90ed092640440be83690cfe4324181961f009e03440578ccb224a10dc2798e4282fb4aa40be82930d0e202c6b3417d89b2146a082c2d3020a43b412a838b0e6e1ce43b881e506fe02040c8809105220a2c04590110ba244f482f8367039e06cc01f817d061e0ad446a87d1130a1fec1a6831b2192195c180845f06d20f2c28684d9aa0e359a1b3c081005206841cb961f0cce074c41c8366820b09541c58739005249c40c192450366022c08288b1021e587a22fc771010208ac12a838b0e760b4c39b822306d25ae422f43778b9209541c587370e724ccc99e8377044605f41b3951d00050dde169825507161cdc01481b3036e0ddca5084d906d21514aa545c984aa0e2c39b8739005249c40c1924509760a2c1bb96e7270116ceb4081e50d12551c8a0452f941242a2184c5f700521c5c2288421061214bc305844f043a0e2a297c4330d02194432a8ecf2c12587a184c4211f0d07de18485c903ca1dac01482d30b7e16cc4a181f70be214ba184c5c90ade166c945821d04360794b4f876b00520a342df85b303ee198c38c87490b9e181c69a86550cae0594ade84cb21da0c2454c94632ca61fb238ccf670ba614ba2e4d28b043a00a4217871902f6172238cc02907522524764400d8a52003226ec71309b91746919828b26790e1e0c08e1c82eb174496e88b102ea0b1c1c381de85ff009c67782fe87935b3416a83c90c02180c0328b4d25a22f0a368ca91007d0d8e1b18b268aaf05945488f82853700a42ab829a86d725841b58f3e8c47188c23046c59bb2393a350c04500864b9a343c5452d6919f6a8d88c88cdf092461d8c17175e2bfc7bd80d923c60baa2c4c66f0cfa524c33e86cd0d8a190c21583ef085a15cc1c5828d0432086c7f18589243215a233ec42b085a3f8c2b983ef00520b1c33d84590bba36da337c2d507de03cc33d842b085a15cc8f9801705523f8a31bccf3252917e65718bb71eca0aac7ba45f59162239209ec13d2aa117ce17c8ef105f917be77e85268bb31f7c38b85290b1d165e04d87ac8a070b8c146849e88b31bdc33d43159c7e4804475427388b20e8a11cc0eb047101762ec805d085a3b9a02ec429085a01747c185d91e2e3c4c2408503293a165a02ecf830bb20fc414583f71a3e51fc2cb85ef062a1f44443842d1e2e123438382731e1204fc23b94b100b90c5618a8043147d17be68f842d1e31176668f8d7c8b2f401c2168f1b08560ac488f435f86be0a9a2c3c3d12d89161632184a889bb1c5c107447b8c86327a239c251179d0cce469833311990e66020803b008e389a1b1c36307322b42199d473094a008443386cd098d09a61a48c7c84cb1d9467e4117887e301a08ac33308e617c408385f7022a00a469e969f0b7e1d9c45f86d3051a178c2fa89c10b3616c411985fb1656045a08ac4730bee17c4199810704ca045469e426588e617d42f183332d3e099413484dd0cde243c6cc96cc88e71454199841f820e0b2601482c886675a7c20f851508e6033c06480cd08f64e74b4f80cf0192033423d80290a66145431d83331e8e0a34760810b0ed25304493447b805217d44fb8ec10c7511ce20f85152d3e04bc8e68205066a4a1c46e8d4309a2117422d8ec0825f4e74097878088d71c5438c820e865f0a04197441fad3e2bca1f5c1bd052e22221f1c6870bde17cc2a389c91a790dee2cd811d00390bde3978e3285e749846ca41cf843227c202ac477296248aa00fc01f280e02d404c863f05c6175415181cf1a5617e4405857500aa0bcc17b8dff0716257412a887e85ef1cdc1b342f3a80e02d4013809905c6368461582f30ede0e2449e887f0c96131a179c09904ce0e2c12a887f05fa0dec28c41cfa80e02d404c863f05c61754151876b07d64a4200fc63f0baa026413382c308d601542fc801f0526107c2df8dc11d9e07dc23582c3003e0a4c02a841f07c6099c2ea86a11c8e3bfc3d6863f0bf2370476785bf084210bc169842b1e2a34c462b90ec803f11ac02a84210c7e17542fc82c3085e0b1c169842b1b420264133829112fe007c3798cef039e0bcc723808b01221f1c01881a72a1a1c9c47f895305ee23345c98e6285e7073c31f85d508d601542fc82d3058e10bc21082910856175402a826712fe0264a86872700ce254c9f588cd12a23bd20e7c2c3058e18fc6d082d3085e11ac02a84210baa17e4133829112fe007c67780991a32026c04a808f039e0bcc0fb86f31b4202641138ecf252209646ac401f8baa01542fc842b0132099c0ba8a1d004e007c04d81f70fbe1c5c11389d90f9e09643e5401f82ea007c2ea8a1d00aa026413391dd09b2391ca86872712a625444668e6288d70b0c6d080990baa277420f85bd08d605d450e898e88d718fc23584212a0e0b0c4ee841f0b7a026423994a10e4e1182239c2c3085e18fc23584210baa17e42ba950713ba107c2de809905a610ac6d085e308e61e4c315846113821c9c03394a32cf2234c9908c831b4e3222239cf59058610bc31f846b084218ac2ea85f90aea277420f85bd05a610ac6d08099043224dc0e591bd141a25ec79b93210cf911ae16189dd083e16f42fb841f0c7e0b1c6d084210baa0264133950d0e4e)))) (q (q (ReplayFast.packedGroup 6 0x17ac22485a9049a22c4171863f1e0502be0ae815f049a020401480af00ea06ac04d808b089217ac07585a9116202cc06987d716c654b409790ed27fe315c2e883250492040c3d1886f2a52148427c8c92825f022c145809b010227cc95e86a3129d02be01480af030207c4140812f134907c60398292825f02040ae815f01d202bc8e5816102ba057c014895b098e0a0435b8939186a2d8c38740af80e602bc1508293098e068c13e94af05f208940f881cd025e5824a30832f0e490be6a5781a3049a00a43d587530a3617ac29d85450a8e02cc7ee952d25410a86057807302ba057c12687ad07724914876898d18ae33b4761967d2b6610b44b385150a7e372c4e292890562379a057c073010202bc0d1829302c209f6014827c82c3116c17140af88b609340db8df50f5a0ee4af7807302be020401482e30b7a185c71e80291e06184421288c080e705740af824d0102166c3218073013616fc0b091cb051a1eb40fe80af2d3e524c87693ff0b664e7cb2b85fb10de19044468d650c4902be039824d013605840db815d02be1eb40fe85b90c860a8417c80af1b223c0a17cc15f005238f430842a1849a1eb40ae815f03fa02b450d8d6682c30fe403940ed805203b42d4407380e6190c0ae824d010200a41508461186a0e3c40d816101ca0b8a150c07302be190c0ae824d010200a41508e3d13da077a150c2a100e6057cb28864302ba0934040802905f210ec23087d7082a168217cc643005215bc1c1880b1436174c30896a4854301cc0af864302ba09341468291096e03a43d5864b077212dca38815f01020584014867f0f8d01ce321815f049a00a4111822503e21adc57582a1051a06dc03984a912b2252439242a1844a088c575802902be1adc0e681cb03e25944321815d049a0a340db895b00e612a417c82a106c346f464e87c31e6d0cbe12680810052057c1118aeb0392184c35b81cd13fe057467d813d08ea0cbc2a3865d0cb2130c25285c70c623b241d4895506c1155669889ff140d003638b800c8aa702042a9437d82fe0df209cc54d0aa9021e09c80868c83005c390410b844e042a1f2c0470c81044e08983e48f6f08943db47b1844a1ec23e3d1cd1a0d02962f880a489430e4473542a187c21282133c2670541063e0c7820e8f8b2c24786430d8ece0c32253c4a70c59155629f85548f6f086449b47b1843224ba258c4b11f923eac23e8fbc896358dc2459186810f12c44ea8086891b21dc584848d1de507a643d93ed042207a443547a5a5fa4e8a3cac2c7054e1bbc10747818eb248f23bdc23f0a1217a4251872f2dc517e61d98a2d032e17e23b8c2d305111da61538f4e8e7738ac728873585623a8a390c027015a23aa38ccd45168a0d1c58140a1861e0282353c9510d3f5a043f6467f8192249412681ef187207f2337c0490a1a2fac0184651989a31bc19c8c108577180c15d463b875e219459841ed81b25404b2b859b10d249340f682928bbb513c6a28aff068e2d022e4d2bd0d4654e22d9c5b30b9117462e895af296e1fb22e8cbb5174a0cf45e545c9988e302419e8c948b67316449045ab8cde2a3a2acc677180514c627784ed04464842279cadd068a2df225ed3331d8512361838ee487330e646c08e53006a3baa13fc76704fd11260d08a0087ef05a40d08aea87c700a41f187b087e30a44a7643eb8a76151c34d8f1e86cf16c4353435f8102059412789a2869b16046ae42efa49a1ffc1f542b58d861b243f54239841e49cc40686d2833b1a7c31d41958aea303a0b1c19d2479055e2ee835e81f306f49f040898d6624042d18b96806300a495480ad03de07d4496803112d20b14110404387e2058c02695b328fe010c214842d0329010e2148163007e51fc4a883f70472257402691f30a7a14ecad989e7056a02248a190ef0086404a044c707091a30b2021c163007e010ca3f804d2b6647cc2ac82390d5a0ad44a8887302ae03e43e691390516418402a808921950ad68a69019085a0ac47944239885a0fdca3f804d2b66058c4a887ed07fa361435a8d6a82c70134a3f83f7047212f40b181ab130a1b540b4813325b508e6014823903ea07bc06680c905de17ac3454239823a013447e808b08521e520cad145229a00fc10296eb1e4212345af40f981f20652115c1ab07f6012c030946481131fa48f4831b0b56002c0444105807e56e418783051fdd039612a80e5039e38bc08240e58ee20204230825507161cec1b3822b036e012c15a84d9020a039411c42b584aa08ac0db804b0ee2020423080290892105404587c684571dc4040846100520ad4298841504550ad61b3834d020908ae0c1822b0ee20204230825507161cec2278223103606842d9802905690d9e3b8808108c209541c5873b0052108c1b38e3d02090d9e12a8367010206dc08784d906ee38fc01844d980ce1cd21bbc0c90bd50d9e00b8bf6869b057c4fa4105820a0244040834d240210cc6e7434d8ee2020423081050116024412a802906ce1f1c20a838b0e760d341bb8611137a06ca1bbc2d304aa22c405a8183000615141bb82a28927359c22fc01f2c3d0d9e3b8808105a609541158cf701c60e5c6a1434d810205f43e34105820a09541c5873b0ee202040148df5036e491c169817f056a51c40be8a171a8505f60be8460856b0954923873b1b8e) (q (ReplayFast.packedGroup 6 0x17ac07189a4815f068c0d5808100e600040b080af02da093409d866717320a4c36c85531fc502be000816d00e6020405980af01da1314261812f02c3041c69483e30e3904be0ae815f005230b46068bfd1766306c61887650496366c3ce8c25186e1f5c0e687aa81db02bc059800102da01cc12686d507d6545c08392d317e25aa40388bb317fa0a8c14b904f20fa0c6c84240af81660004039808101d61b549398107015e30346c18a9281d701cc0d581a301d902ce03980b30356068c07580ed84fa0a4a075c08101d64c845428ba51d723022075c0eb000202cc26181ab0e0205b4039815d049a0204014876d0c1a4b4c076853b0a8a4bfc4bb40ed9c26146c99081cd0ab103ae00080b3098613140d1870102da01cc0ae94ed2d52545c97f94f125a603b4075860f1ce103b6b2380ec81d71d0c04080290c364c841c78c0309e219da059c701000205b403980810daa49cc33180af01661b8c9638bf281671d6438688b510e202cc7b5852281670e1445b40af82ba057c12684f7193a073420c81fc80e3146c5f48288800302bc03881f1000206dc0d180ed02c202cc075826f010204bc6018a851ed62e94aa0850529be03644fc88690db61cbc37086e3249a301c5f982c1039a4ea2097d2b104961d7c137815d02be02040148341025e08943eb8069131607241de95410a0a252c4fc93af150507260e481e3072230720e4c24b2a8214144a594df13f221a436d872f249a50644548ba2825f068c0af824d00521eac12e83ff039a0a045f28c9d06e103ae05980af02c21d7c03881b7034603b40f8826f02ba057c0408029181a10543eb92b104ba0a0415040b3815e05843af8071036e068c07681f1000209bc09780eb02ba057c126808100520984af780b3039232245558bcd191e19c441695bb050215043eb839118fd07267a0816081670584336824d01d60204057812f03e209bc00081b700e2068c07682612bde1d7c0e483250a0a0d94552869301662a549ff83270e6102ce0408a7506ea05740af80290502150435b85eb12721f5c0598aa10c120be4384889510f90be636d86e10dc62a9c17c8a9a86cb09340758081015e04bc0f8826f000206dc03881a301da058413095ef03920c94282866d04921c42192c1610ebe01c40db81a301da07c409780eb02ba057c126808100520c941b781e319022a8c62b869304920a042a086b70bd624e43eb80b318f254a4304886910f21c2ca2d86db1906318417cd549237e1bf2130d54705f209840e48c6e85f33d0463b42618a0a072454f8bc11c32092443489f9249a1cbc45441c98496203a0b0c12f015e05846518c7525d232b20b0c071036e068c076808102c106de03880eb00e6057c1268081005206dc92281c9080219fc20e845b0e8a1842000c261000204bc07580af0d12093417c92b1064b02045518c03190e31bc124866d2bde479464042f9aa8243d2130c001025e03ac057824d0102098417c8c771912303455595ef0ce209248f28c8e85f300049584261800202bc9588c98800307c41378071025e03ac057868900e605740af80810052064417c91cb04f60a042a985410fae0004192826506ca10541308ac7193236245f14261868e19c41308c7686cb0004040802902ba057c17c81f1050215043eb827b04de02bc1328365196a2b1c1c88be286cb020405781f104de0be413d80eb239600a40ae815f050215043eb800104ca105419289390aa61a243388364882b3094549839117650c966168cc7068e3222000c02903e20be4140815f0a8205743eb80eb239624e42a9827b04de01c409780af0d12000419283652a821c1c197d2c7190d0c96014815d02be0a042a087d704f60c9420a9541065d105614089390aa60d921c8ce8924790d962f182b110910c961a3832525d23072192c24b068e09bc0408bb1077a29c4a6f8869249a0abc3aa42619e7a3d4471b805b0ab60fb451240018d1201cc0a08081032209941b283bd2a820c9479e8f511c6e3c1c1259457072216042ad800104c22aa453a878f0d62187c5f743bd95162aec1a38aa286cb1a240a08249064a3ca4383852310ea2054b1e8c87065f19b46014325aa82141479e8f511c6e213402d855b080d0be60f88071025e03ac0578073028202044c693ff18ae092413282a12a821414a6f884d10d221bc1cf924d0f4610040d180ed0ba2036425a808127fe036413782af05710a8647a89b506720d1c62d41f181d607c2038c0eb00e6093415095ef00e10a8615081c901d60be40d190ec85f309341f081b6854307241f081c901d6472c62b83db039203ac039845701d60724039824d0f5a0ee493a802902be06dc6fa91cb025e02bc344815d03221dcc31689fd1a6252242178fd105424b54a5782c307790a864b58eb5080e016482f41c9825e03ac26391cb1f1504be0758073079e04bc038c2932666060c038412f879e03ac057868900e604bcb3e853f0392131c8e58ec721da474c55e898083930f3c097967d0a7a14ec0af95b301d601cc149824d0306491413e85530542146c0e481cb0ed10a860c1815d00520a046b185eb2422144420c412f81d601cc14983cf015e1a24126812f003a1dd47d884c713020a04ae08ddf12720d92038c15d02be00a403885b50fae2692097c3cf248a12f2075c1ab01360204014808b06ee) (ReplayFast.packedGroup 6 0x48609096a1198504861d28cc50eb2090c65083f7157248f4435886f112a1e8c0ff8121166907fe1d28cc503fe13dc2888cbd0dc249ec61443a586e20e94b4f8c84874b330c95883471851090e1218b35074a11d466243a587ee2ae41218b35049207fc27b80010eb2148c434886b10de1ffc44a87a3090a321428883a5197a225c633945526820abc9d183de890b0fdc55c8243166a092423dc1ff09ee1d642918875102a4ce2121c24308a232c41fb8ab904820b4c0f196a119864dbc434886f249a1e8c9c995e127460a541578c6716c653bc6628da71979090e642819104864ac220ac0010d7d0e9623a8cc50eb207fc27b83f7157200a405e8e3d03f2034c75e41ff88ea33143ac800103fe0e9420a8ca088eb14542124457828258e2212c0011471105e3b383f715720924014872b0bf6148c43184f7197a1bc4107827f0d361a6434e8c65082e1a9220cc24926c636fc4cc43a58192033c01483a4882b032406780bd07ee2ae40148ddd166a390403a8c2f24790ffe0b289ef1f050fde16e83eba64232121f1c5bf13f50f7e2288cb085f7000494a4243966a0d14614402f80ca02040f686430b3600bc6928b34805f01940f686430b36090c17d8ca10c0600bc1a28c1085f707b432182fb1962090c03280810eca4ac46cd89af1eae32e217dc1ed048601942cd87f883db190c2cd8c8503da2a8c04080651636180c76f41ed8c8632142cd824903da11443c58c7883db0f7c58d864301ea1184642859b052207b45bb824d000206d495395eb0986206c0b6950105f6078a0f6c2910c8603d42308c8503b607b40f186eb003e07a4644924908c2186427b96290c464cb435583770d0e12221efc64318de32143b083df1bba030c5bb43df8322190c642859b0ec2058c08a8c891b3a22444388780878f14a434643c5800220e21dec6ff00021aba0e4c4a50391074e0e9836887734ac45e04089811258aa1dbc5d507590e460338940871f2334032438585a62e9a1bbc57307be20221b8c1070052145469d83658dde1bb46b44321800209341be87e101221aea15bc767115a217a130c1070c8618fc28a830c82a30d247c1412185d603640af40b9828202f41024083816202e42274045869243b2002c0450f5e05440058005091e2fb43ea8141073e36ec1308365010643446af848f08ee126425282b720920c8481840838faa36ec04187af000a1214807408386ca09843ea8dbb008a1ebc0a8812100162fb4a788f250932020c7fb8ff30abe0c861e883208107020c145805486df06b44588f2a86cb020c14587af000a01145f684850faa36ec81a80551fe90c96088850c810709843ea8dbb008a1ebc0a8800b0f2e0c941b280831cb10d961cf8990864b09843ea8dbb008a1ebc0a88121001600142428bed0f2e0e7c19283650e523c9472b83d720710d9602280831cba395c2af94f11e4a12641908e54864f0c9c73e8e80864f0f4c1eb90da864b12142478045028243441928f5f1a9e3afa192c045073e11dc24c84a50eea020c7688eb70abe0c862c083b70eee2064b6342618faa36ec02287af02a204840058005090a123c1928bed0f2e190c1468291064e098481a8ff5208653c4a5895a484c30e7c19090d120763984330826117b2020a190c6cb08f60c842a285470a9616b481594e51cb50c9e14883cf0b7216fc0418e611cb6395ca4d850f2c290c96245800482f700040da41278c8615c4093817b0fc61b0436387ea82f7190c599802902f5049e21586430b7e1174a6381f705220a341138029079e15c42cd8325064e17ec30385cf0cae36f40b2819106ca3fec7428de3024e43921b2d3ff273e16ca193c6430b7e531c38b856c864b190c2df94c70e2e15b432185bf08ba531c0fb82e3051a00a42b8859b0bf6181c2e786190caa195c6de803f020a0c9462b93ff0b6634bca814325a1d64394242950485f3108c22741e98a1207a2030c0612cf10b0601481a5035a0244045866703a6262c3c942a18c021d849f3427dacf206ac3a74261894a59cca39422590920ac47d142038ede4282100d46321d9027604e84d908c107f696392f518fe5bcc64b41f381020b845908b7b028e30220f8c5b5052507261e283c70a8e59ca0dbc08105ba2bca0bec07500d905864918a991d72518a0afc2d303c50576000824d0401056e08387670a2a1b3c45f9072827b1a24868412f800203b61268a3903e638ba075c00103fd03a6000815a81c72b2c2848b02800f160c0038d5c8167009c488407382161a22038cb09091a2124183885280030004169815f005201c433f8071000201cc12680e50136165c8e58293040652bc214840080e306ac039829301660004126838b0e72068cb4f80710d120b7c0408553295e038c8e991c10cce3f8ca83893d0a3604f4b0440e38002154c0d1969f05be09342a68d2b075a3f8a059c24d00020e2c39c969f05be4cf466a934b0aa624e473295391a563f8a057c5c9066901c6b40800182ba0004039807101d60934040815f2bf203a41fb92450f5a0ee42de80290c260fac16b80af102e10045ea8429040502be72f817c80e302cc1268073000202bc1f5816d0daa545c969807101020584b54802905460a4c04583771fc502ce1268073000202bc1f5816d0daa545c969807101020584b548029052624d404d808b0892))) (q (ReplayFast.packedGroup 6 0x5460ea815101020eac086811f1346038a0eac3350852107422a845d0102045426481b71bae57043158d62836f020416e959f05c20f220a8c45d2cfa038e0a880e282df3664b798bc282a310b4214820481c7115407182dd0102567c17082d51e022e7470a8b7a81c710a4216842b1e41029e8c68a0f02de07847d9407d85ba166c19a842d0856115422e811d010203d40db81d500ca0a340538201081215f48d891831d8a4104ad190790ad647ac188807d2c0e372446f40a7836e019419a8429085a10ac22e811d0102594433c84c9003625940a880a7040a117404084c90cf201942cd8429083a0b840f684ed120e140407141ed80ca047c08685bb06ce4b1c0f641b78ae61174079859b066a10a4216808105c20b547ab81b72d9a16c434e86250ec2224443893632ca219e400d8233040a123219ac42d085636120b7d1b307aa4622096d601025a0ac40b74273874609cc20742e980021342151c07b08310a6e000811482bf0b740af4269822219ba12bc5730b1a34ca100c5731a6507de1e2942c8393412481383d1206106861348e8282d30f740e44161805203c41748dc482a31d9c0a840278002009c0d58081034e06841cb802902c1009e000804b02d2009c0d384db010200a43408683053607dc389827e83ef020400081a703420e5c0d58d6682c3359cb5489351b51027e322877280af027c02b816102ca531446e8051125a0b4c24b8d430872373a0b0c09f12a2015c16981610872108c21b872522760fac3158c9c82c30b4c16f8d670aee10d4704961e813f0954072809f05a6026c0008df5137a24ac00b8d4280af4eec16e82df00ae0594a6288dd103a0b4c39c81611442013c6a1416191ba05940b081352456352c24b961e82c3058488d409f9dfe039202bc6d500430b4c19a82572d0216fc03286430b6e12144a881f7056e16c43b7838b043a086411b96a10052166c23080210a9a015c100809f05463384b5c8459087617ec27b926d0b55027e0148fe3084610c417c91510dba17ec04f939f0d65080619a82570b7e190c03284850b6e1dbc010854d03ee0e2c10c962506a20a8c1004021866a095c2df864308c216dc032848503ee1dbc1c5821d00521b7c3058413089e00840aa82019fc610c410040218ede218424f928900420fda0fbc5bf0ede0e2c10e8257090a019419a802903ee1fac69583830d3a127c944802107ee118224fc8e902bd1216b4096a102c90fde37d86d300ae37441d3c413089d0d9e3198a06867f0b1c46d43358b120cce216842b1acd038e57f80e3073a5762166c5df093d0806199815e830f061c5ad8acb067e2d620c3c185159e0ce45664185868a0cec5b341279dc2061c1a484f280cb049c1f18065027310c46b3406587c643b41fb812704020b340328643051a0d9c9ce8185022a567c014859b15e6177409c833525d60e9c1118603270e0a741a54185824e0d9c9ce83e321da0804032828d059a2bcc1988335030a54521fbc0650c8658d211cc6850a9a194c11c436780ca1a2211cc6571bfd080616680650c860b7416983e321da08e41008a991d72248a11cc57100ca0a3401493fd276236f2032c64304720fdc2428064847316c436086c7059a0f8c1b3823911ba36921b3c12707c6373a065c0cb03d90196014836700ca0a3414885bf024e15c4230860b043e19540af84a9086217e2254c3e30bca10b42fc448580521fdc36f86550e960a442e083e30b621b1c3608239058e01942df8127059a0b8c6d2815f002e2374b288803233a26ea1fbc0650b620a442df8127023203cc40685f880cb16c436082cd0ae2166c26c82dd05aa0fdc254959f091a01944858acf163612f4283848480cb01946928ac880cb4b1c2838d2500c91236acf84f11a4a143424644f1964a1dec56744a9859a16fc26c82dd0b360b541fb810709522c944858ae526062c4c37b80f3045d12a6083824b09521fe457844a98496115425443f796420fdc56d81071c2a2d0a1fbd2c70a0e0fda26cc0290b6216fc36082cd0ae2118425e84f109b22d0c52b852b03d25a8456d44d98b7e118436382cd09b2146c11b838b1381146e2cd82cd09e21fe452244d98b7e118427884d88a1b1dec56444f18b621b0436383e30dd6186411c44d98ae21b042d88029097a0b34a498eb915e21decb508ac8897b18bc11944a98eb6475c408888d019647bc3008ae8891b2d0c0658af0890b3ce493642cd87c60b341f181271ace11ee0008475987238e220bcdcf19c2359a1f5cdcf290a359a1f1c3f90b090dae1b58f82874b18041d243df8d423d721d2c75d0c51090e4708d31026a23320dec0290d2e08ba0afd6a1037a5a0470781210ec248f49c7815e83ff114460e41bdad425a040b28929007d054637d86d3014e09fc839412187d60b4c0ff8cc503ca2cd4121815102422e3c1fb8ab9018608ec0f181bd01b22fec1f1879f0f463284926886f0f42105c0b888a91afe31520dec1e5166a32e40b98121171e0fdc55c80c30476078c75481bd037e319c65e88f92d05090e0ff8cc50486079459a42438242546a0a8c15103ff04845c783f703d22ae20a8ccc51986048461481ff03ca05420ffccc31e8232120a8cb3502ca27bc0a8412183fe2cd41fb8ab90242321412383a508f633120ffcc2907ee04846428ab9074a33143ad96612839) (q (ReplayFast.packedGroup 6 0x226c04092bd05ca040c6f5811b1b8a0a549908a9f18e62dcc4b9924906ae4c2c27b8c5d265a31c208dca37068e2a7c63989730f1231b2081c98d11364974351827b257a0604126884b01a64c840408103153d043608682d702332f045e88347174d043608c898d021a060417080d90206091c08d807523b61e8c43783168237046474380d905c204344c6818102061fcc17d8b87068e2d72081ce870492149c43787a30206040403a82fb12e504661708e66821b18fc08c80bd021a133c6b3411985c2046454f8e870c42114c636411985c2293c743833705ae24ea086c98d1eb20b849908c751782114c54f94b104de31b46dc87e510e254a2084d3330796164c99e40fd800218da07aceab2b120f5c61e40f380021782073c3e9041e12ac1c840cd85962472065c9e9151d02666a689f880ff0d8c01f407d980e40b45f940378bda12e200dd321003500be26790ec803701fc16e801b023a0204170803716421d8422e8455162e2c64300802f163601f4acf8acf15224bac283825b0b36026203ec515019a0812017c081006e042416e82e11642115458c860108ba2c5c3b0807f005e006c08e81650a2a4a0c421843b24fa2244415859b143d00de16e808105c2091401b8c090ec201f45ad8c0302ca2a449b1886b0f76141c17082dd18121d8400d811d08ba11545ff8c010c0246bc2cd81e701332684108955280fb01fc08c8081022a00bc00d85152506032c21d403780fe01f428a802f00fa01fc20f803680fb0b7404081650da100de03e807f05ba020417080370bba32549b7886d10aa026464880e716f608f409040e785ba0b841278d6d039a043423181df28720634645409985ba0b8401b8c9526de21a4926807f05ba0b8464a875f0132115416e82e118f64a0c63195e105aa2f2204cc2dd05c22dec0f989e2806f01f4122807f05ba0204a26886d0f6600dc1e7809901ce04541a4812708aa051c0cc817309a2310464640e7806e0264122876105ba02041188471033d00de03e831905ba020407a845d08aa31d444d89db13ae31b40f882452de65134434883d249a21b43f89393055a36e49aa81c3006e1be204cc455079e091403e82dd0036047404080990342375c30092eb0b3613447614099848a5134434883d05ba08c463e860125d60f549aa82d5179501f6122807f05ba00bc00d808105c2026458780e70ec2513443687f508ba115403e86012de64bac2f3811b01fa4b0ca6c8c7516fa03cc1bd9283019a28ec16a8a26823731241188c3e81e7020407a83d71dde270a073cc9501fa311a04cc07f05ba020407390ed022a0cec0c2809902ca310c2878b2c81cf01fc16e801b023a020417080e7022a0cec0c296cd013205945488c430ec2141c12d81bb08ba05ac28784c9160e12944cf40e780fe1d9c16e802f0102155c12781071bfa046408689171846140408387671bfa07ec110874711ba531438e818f0f2a4e2204cc2dd01020b8408a833b030a5b34b878c4480ff026403f932108aa0b74170827101ce0b7404082e108ba033407996cd164231ccb748c7b26c60b544348bc9249a03843048d9b057e35fc64540f385ba00bc00d80810bd203cc58c8601110a210c44840f3848a0b7416a816e81cf0b74017801b023a02041708c0d192e2c9422e8455019a0cec1388c7718fe0b5462593630c022f346eb88691dbe49342cd9393052a28ba03fd32108ba0b7404082e100fe19f4590407f81ce0b7404c801b023a02043bd84f1181a31dc19d84551896375c03f89550b363b7a073c2dd05c22dec5bf85e9030d032e93e8c22813300bc08c8d8480ff0b8464b860303a900be08f811d05aa01fc16e8099005e1b6408682e11a56115422e80810daa132408d8b910bc6006c1498b93070225542ca4099805e0474aeb85f10bee115403f8767005e047c0868119013211742f1808112fe25dc2648227023606dc611402f80fe00bc22a85f100520b3a017c42f00ca1174079811f021a01fc16e801b0102039c0b2959f01961b3425388d308aa00ba065c0650b36006c170838f119a032c09040e785c2108408f810d03fa4cdc07383b51a5611e2073c45d01e6108410080e700fe07f433d806505ba15540174201823201fc040820508aa531445941fd8ade0b849a2407f85ba0b5403f845d0102134487685e305c21774015834b03fa3664122824b164a2c8c21788f683fb01fc22e808109a243b400d8115085e0594466407f88ba020426890ed0036047417086890aea58d43898717276200a403f820711360b544408ec283e30b541dc41ed84de0aea0eac2d51799061e040959f08aa061c3bd96f318fd061eb798b7482a320a439781fc800b0014520409789d2139a00dc01b00a204341af407d81020b8448c8c7b18fa08c4636401b866610b4215845508ba047404080f51c4a05441f184c90932006c0f880968037054400d833308ba020426886c926fa005c2bc8da5078d006e199845d0102134436493a526fa006c00b857900fa10b434090b504ce1bcc4ab82852b01054603e8429085a10ac08e808105c236144a887250e760f341ce411b9bae063466981de81c710b46b3407d80fa10b4215845d0102029e2688d6680fb01f419a8429085a10ac22a845d023a02040a886d505ba259c07195f924e604543b3811b13a6147458380a7030d) (ReplayFast.packedGroup 6 0xc446dd87d310420b9c74f842f0e75061e0328ea51ca210c474284b31d3d06160868080804b3a5c216802482df00fc1878bf5085a3a520b5c42d08561cd47154153836a37d40a9843302d3007c39f41538e760a6455b414f9092089446141358862116c3218453085a04d42da8033052504d631f8cc905ae102c08680330c8618fc4be412b864e435c86983d51cf5047e1ba924d10a236e437c8931102650e43ed878702561e0a088c7c126dd00be0c0802f05f50436088811f06fe0434958411f8222047c16f8c7718ea0b8454f810d0e5a31ba08fc2df05ae2f041708a9f01b2044463a863f0492114c636952910d221bc92687a32bc2040462e816712e501fe0b2807e82234c8408f82df18ee39fc17082df153e09242298c6d18ee4c340888869107a4e64201924d272603643ac8ebd026a2dcc1578da725ea31c436d953a826b0b8416f8a9f03d231da08fc2df04c2047c09a8c6f18e22de45b981bf02220b8416f8a9f01b209843de8b72826b098408f813517022e0c27c92c6826b047caca92c6823f18fc378850f1991044630e82df05ae2f04963808105ae04445e982611696047628381e28223020416b850503c50206088811d023e04441ff96a10101047e08f81350cfa2ca209ac0812d422ca46398345182d047e088811dad020202088d32118e502060908111170a02049688c728103047c6548081023a2ca2040cc1701022abc0908ca902222e14690886b0f76141c0a7840d03d5047e08f8cab21da04960f284d0823f32a40888b852a9a305a088cca90242047c0408aaf049204d4088969f024a32ac8e18c4e826b054c655969f026a26320a9c121023e0204557824929be21bc3d18001049a57ac03a8135131a03940d2832115d602f499f4135823e04961268001030206cc400895a823f32a459495a7023b0d2460b4111a56231ca076d40102161c92062c63f1d9101a6032829280b326e42684035972a2c6c621833b1805004e040863f03ca0b8c008c2b30205002e08880a927e500168088005085a3ba2002c00500a602f40218e51003610ac20e83ed0852405c80690130ab6171400595232a4a14fc80c87250e0e0044652801308fe403c09a84790b9a28ca008c3d5201651d48078cf508fe192441b8011110e167c33a40138e0e2e240618ab2801710ac80b841d201a171405183930852404c1f680431ca200d405e803f040a3a2c02c800b201e1e643d4812519ea12040628153107601ec03b8933002500168fd80bd008639440348435000901a620e83e32032405c2b191fb007e15cc1f980431ca200d405e900d00b20e4c05185c5201e01a4699825706ee15f47ea8fd704be1e6a034c3e320321ab44578ffa80b3405c8068ee900b24814034843d00a60fcc00d923680b30164774900d014600d44198835104e03b40918fef08ee1264252900b2902014c146805480b3016402d8fd511da402a076d00d07261df412f82631faa3fbc476847720161264a40828d00a501a62e280a30726156c01a92052ce210f42698169027e402c7f7805b0b02098c091878309421f2424c8b9e801717140518393006a209467a92052ce2403c21e84d302d204fc8058fef00b6098cad040059d16081401f901300ea3fec0cb800b085640240028ad4801700fc245842b2011001601f8ffb032e002c1f1901912a20012005cffb032e01d402989450abe002c0e04053a1e2014caf380ec80a710c48a18039007e014c034912881db452401c803f00a644a4217914300d3122c034405380a610ac8a44053885a579a01cc053086600e459c91488017002c20340698a6a4052029cd6b003e58aa01cd01504d23a8401c801b003e4aa4018914903ea07bc029875320c640542b390f100d209b407687cd219a47a43f4831b04ea0bb41598355290903b6af3801b015a013c49692a903ea07bc3a9811e80d3579c056901501da013c8788303062243348a5892d0f621f740c48751255235ec08592dd00d2067469340eda02a00fc18790f08063013c01840e78052012490081d2805f00bc04d8032805f116c01740a7834a2baa04bc3fb21d900ce019802f0c7e0b5c7f182e108a60b046b34033885a025c145802f0c860b7c019818102f20434b73895b0f09025e04b82e10c7e029c9f980a91b9d029e017824d05be025c170810f017a00cc03a80a7020a00549ff806d0fd9029e2f981c71c5d025e02482e1240202b42298096806700bc01982e1021e18fc0768550806700cc16b8453005e0b8416090ec812f00bc00082e10052249416b82c0806718fc516402f85c200bc08780330c7e029a017c03305c20b5c14584eb23ba18fc04b80e712a25694a5884cf005e359c20b804901a2045469340e785c200cc03a91dd09d60a2c04b82d705be18fc3f680e7005e52c457382fd0a9a5bd2073c2e101cd025e01982e105ae0b7c03a81050fda025c073c34b0bae56c204bc2e105ae477431f8551092e2b9a019c01505c21db416b91dd092600ccb1780e7055218fc7f1403389920b84321876d05ae0a2c27591dd00521a7485094b1023a025c48f97150066088c2b48643051618fc0b58a34812f18fcb0a80970c6a0e6a0b5c63f0c3a37b4481858704e5043e34580010892043c9f9411f84d20a4a08ec76d0dad046e16194ac8233006c54f4103821a2634743811904f6))))) (q (q (q (ReplayFast.packedGroup 6 0x18fc3b983f31d6503d6051842b0c7e10bc04880f512a208247b084c681eb028c0068059085618fc217843301220e0c0628775003a274407a89a1062607845b082271d722d1a051c059085e10cc0518090819b3ae41c240a381fa1342020c23f178d0036020800d014618fc695809100e6007c1dc83f907f625741498c5111560722006c0910c7e01cc2fb85f107f2277400683c90771028e31f87df0aea0244ab3839b0afd01060d680910c7e178c1e782b5001a10ac1fc83fb07c210cc21784210146131425f94ed12ba09fca838d2b13c224548de8c9d008203341f983c502a25b32066c63f02be22ac46994c50ee1028e15a800d012218fc1dc404189063c5c8879109218a3a3c87e911300820e34051805b072a2062006c63f0fbe15d404883e907ee1c5c066800c856b02441fd82b4872318fc2f183932e0227ba15ad5f30121004e009889a855701642e3829284c310bc463421f8dd611020e4c63f07e506b631f807281d718fc10e80f125160b8a02cc059012310cc22f40598522024402c895d07e218fc07582030ede0e441c5821d087103ae14580ea80b3024402c863f0aea0ad2048c09109a105d62d195d881d718fc039801f043d024602c83e9035a069402c828b0c7e541c04882d30832528470b84ab098637143b9817481a32f4c1309351169502460d589510c7e1174048842f086603aa048c63f00b2541c04881ab05221bd406881c92942528c26187ed041226c464d85a301950826616812116be4d4417641c98122034431f81a5035a0edc17181ab05221bd421786a72c56308c15586b5041233c40e44059851618fc039801f043e079402c4209996e0f9c35a8208855714bc4db82ab0196168c8114059803e18fc039828b043e1dac6e285f10bee0a4420280590e262204184447f89f64c9a1f4c63f032902d605a83e8883f18fc0628f310871105e31f86810e26105c18444198c7e0314039440d85462bf2062c61901e203121c7c94708623612002c00520110dae3568faf1f5239143738fc8850f13140b284c5007e4c84548419b8dde0e3c2be87670dda1d0c341841f0de61ab424483df0336057c1b5928d08fe0284776419b87be1bbc1c7857d020e02f435682590336041423f841883371a0c37686f30e821d9c0cd8287081911fe946938d09610b56a1382d488fb11f4809830f21dd11f67d48f6301423e0a1f2cc53083d0f7e72683e507bd03b61e087268037006c07640c580360312018c01b0061039e00d80e688f3006c4684471803628f2065c01b019500a601484bc86df00a41b7406b803601aa230c01b2cf5018600d806088bb006c24e436580520d92059c0290165056e014815a84fb006c13e409d8036027213fc02904fd0c5600d831488b3006c281445580521762184c01b0611112600d86228883006ca49410f8036043a085c01b0215055601481548873006c76444378036112221ac01b165d107e01485988833006c4e640a9803602a220bc0290b1d066e014819a881f006c31c425d80520972007c029001d103600d8560881300a472040a580520292202c0291da50ffe00d8d7a87ef00a44d943f380363b02147c01b051d0fa600d898e87bb006c9f54229805208a205bc01b016d0f3600d86768797006c20243c9805234f21e3c01b08810f1600d89c08773006c49e43b580363daa1d5c0290e990e9e00d8e3e8747006c70740df8036037a143c029050d0e760148d46872f00a44784393803624a21c7c0290dc90dee00d967686cf00a4332435f805218ba1abc01b2b610d5600d95aa86a700a430543518036515a19bc02906a508ce0148232866b00a429c4327805214ca171c01b05c5096600d82588647006c528431b8036295a18cc01b14e50bb600d8a8a85d3006c54142e780362a4a170c01b15090b7600d8a8685ab006c54042cf80362a32165c01b148d0b0600d8a9c857f006c52542bb80362972156c01b14e10aa600d8a7e84f7006c53a427580362ad2139c01b154109b600d8a5a84c7006c5594261803629da12fc01b14cd096e00d8aba84af006c551424f80362a22123c01b151d08f600d8ab0845b006c53e42278036297a112c01b14a5081e00d8a488403006c52c41fd80362b1a0fdc01b152907ce00d8a6a83e3006c52141d5803629820e9c01b14d9071e00d8a648387006c56141c180362a5a0dfc01b158906ee00d8a7a836f006c52641b380362a920d0c01b1551067e00d8a6e832f006c555418f803629520c4c01b157d05be8e0881c81a3006c05480d082d715141e583a682d300a433296dd074d054e26b832e804b009471582b11ca101ce00d8460805b00940b4873a804b00b4012896300e500962168e951ca206240124073805a054c098402d9d3a10b401640478bd20612016ce95004a39440c4807302de0ba2012c16f02d6014c21680251d2a520c116402582d610cc7518e510862108c2168e9f1d323a545fa85c5008e08b4678803f005a0094acb847d1d4a286474d4073879e39442168e95045a01cc0c4c0a11d0901ce1e7842d1d2a08b47288cbf10461f54023843302d6014c0b7801b009e3a1419183031d4a2adc73c8073240105be7288e85002a006c2198ab703125a8421892a902dd06260b5818780361d120b7c16f1d3d05ae728818702d63a520c3ce5100ca3a940c38e2b1d0a) (ReplayFast.packedGroup 6 0x21540448c0309823014170845b1812029c03a8093011a069412e80e981a645c2053c001049a58e407e8be70a22045a044c00f17fe13143f682e1017a0324067817d0145003e007807502d5003e0838c09011200041da82e10a4e45c4436886f01a6036442a87a3174a03fc05e80a701d2073c5a7800f0a221dfc5f38c07180610fc60240a7820e0b84604917101a6029c0b5c089079e000412683b5035e060c14f85270bc203f4434816d09ee14449624107816e114c60040f98f4a219206ecb5b075e30243b082e1076a037400b87ed0b46149cb29886d105e0f6407c8507180503e63b082e1076a149c43787a310d61eec8e8848f180503765ad80dd181903b65ad82e126a2303206ecc0926a20b8205bc0891bc20b82044c75f0eb21fb400b8c0c81070034186895d29da09fa03fc00d0da900a6039841d0e4d009e00684f70591005e0068767056e0d9427f400d80ca009c014800d012249cc932400d8052022434186c3001a08ccb4080ed043a005c1dd844f083a255405b800d0d8600a458096810d0608cc00b83bb00fe5b846b1802701da086cb8a922b020a0874227841d0112041c1b18b5d2b2a0daa03fc451002f00a4361800d09ba009cb40839b160202dc00b808900fe0f3c25f8ee307c20fb40cd8f051fc501fe00b8072801b1a0c3408353004e0034629402980fe00a400b8107050e01ca014c0130112009c34086830ece0d7c06e839b0de600a407c83e501060b0c9c440f9922601a2014c0dd0112005c3618029079611c206ec35f0026005c04486830ece49cc1078367030e104c38140b7820e059400b80b70e8209aa05bc02700261d9c3914017804e1a0434187670c7e0efc0de801724e61c8a00bc6810d060efc361846d020e0b7c14381350c7e02dc8f9801704ce3f8a05bc6810d060efc1cd86f1026a18fc01380dd1fc50226013810702d61b0ca35825f0736137404482df026a114c143841b016e10ea044c68302d61b0c12f823307c60fec11780f901120a2c30a40f982d6041c9d9825f07361bc437980f90ece0984261828b214e1a54082932107990986117816b04be1a0c361823309ba0f8c01386810ece0eec14583e4845f08bc0b5425f82d61a043418353077e08be1fd807282d7019403fc02701221a04341939d1e3d009e34086830e361c540138135077e0e6c6b340278e2a03e43408683020e009c03f839b098a0a140b2803f02d30e4cb6c8eb9142901fe38d8138804f1c5434181070ece10a4039835f041e0e6c117869d04be01fc0b5802719ee05a20b5c39b045e10a4107869d04be01fc1b381b51bea487c0b5425f84c21e14033959684af030c3b088bc81f3097c07c876704ae083c0af839b045e1464083869b0d3a43b401a8429051e487c130865101364602130c3cf04c10a3e01a81b52d56022c328826192821e1212fc0f90ece095c1cd80910e45095e341868106a6003407c876704ae13dc391425782be1a0434183bf0242095c924828e84af057c083825f1b062dda07cc15f01f2300c0838b5f0de2309c17684fd1b0503e60af810701f220143df86f104c2095c6418d9316ed098646780f981f2057e16f815e81f3041c1308683066a1bc437986db0e82059401f82b5141603e41558b6916150ad658a814716e10aae17282830661098637886f30db6041c9908c61190603e49188e0b188503e607c93e31719017e1e8805e8453251400240298d0600a210bc1a506dd083600087e084070984b6740b3803202ca0fcc0131ba5078600082168393004c2ed401b8026006a0d6c06708c106560c883a282cf18fc0b34151807611ba092c1910cf903d6321845881db1d9c1c540eb9c0a1b1206ec63f1e1d029603d863c814700042044059876a08c200fc29f03f1004e051863f001a007c009876b014a0c24051800d003e004c2fb80eb06a6191c2fd863f01025a7c2158059085e1c0404880ed0d5a130c65d815f072226ac7cf83df01ba59944e740eb8146003400f80130ed60294040863f01d610e2052c3c108960292076c01f002602040928090802710cc21584210146020402c801f0be217dc1d5842f001a024431f852b0e4e18647ac80ed094a1154119822901ea004c62b8ea71d5e0f5c2de8ccd1d5903d6051801f001a14ac07884210e4e0f0c04885f701da17c41d58619046612b425285ed072e298c217948b0c7e1154215808109063e047f282310241028e051801e818b457c25a40a3801a03140518090818b03ac2fb85f1085e18fc20b83c91fd60ea42c585af0871028e04084c681131324b4084c6803f007c040c4510019007e048863f032a18fc048838300b20a4c217842b0c7e007c0488383001a541c04080c52666080c1f9846905860244261820312ba18fc6958433084213b404491d306c1022646980351845020602c94ed0c7e0b8c455820305264ccc20f401f8112003400f80a308660204078861905a650544c68c22810318fc04084d52a0e178c06882ab0c0609bc313963b1122083443885ee8113007c02c842b0c7e10cc0488383074218fca83808926660aaa044c63f1a5603d40489475003e028c210842f08660e0ca838151055652bc1c081330a62022460a4151801a1134225801f05a218fc69580f5012251d4051842b085e0e0c0a887ed04123abc24185a305a650542d9415185a6)) (q (ReplayFast.packedGroup 6 0x307a138c60104e622441388885186d09ce3b0824910e2327429142718c021d844028891110a50dc5fe9341055e0902019c0cb03761814019426f813605ea135d3631605099e169800e84cb53141ee4263812e00b2130c3991e3a240c51a834d1bd9097e01f8eed0916454201ec03d0e51097605980c302b5091e211824700263f8a123c515003649f2120c2410221090e4b181f5134509061738789184908e62f481bc808f011c0434233a21a0c2c8604209856606fa043c26304920614a26876114664e3c043414b814e052c0904015802a0822001c015000505a600a81688053005401440cb802a032a090c015024108be00a845c813b005404e421d802a1772092c0150249021600a80848427005425b420f802a10d2106c01507e507ee00a83ca83e700541e341d1802a5aca0e7c01518d1072600a8efc83870054b6641c1802a09c20dfc01505c501ce00a8072837b005418d41bb802a2d820d9c01517f106c600a8c6a835f00545d741a5802a2bb20d0c0151841066e00a8b40832f00541234193802a07ca0c3c01515fd05f600a8c9482db005459d416b802a2c320b3c01515b5058e00a8bde82b700540e14143802a070209ac015037d04ae00a81ba822f00545dd4111802a30ea086c01516a5041e00a8b6a81fb005459e40ef802a265a076c0151335037600a8b2081b700545ce40b3802a2e6a053c0151685022600a8be0810700546674033802a30ca017c1cd02b9005600a802f10ea2054a02402f862e005622d82df002a00bc0db83c505ae09ec05380330c86384c1378db90fca21c49b78f7b0a4206840cb84f7010500be16f801505ae09ec053845b006604340448a6305f600bc0c181fb107e06ca044c63f0c86116c0868033014e0b5c16f801504f603f443480dd075e0ec40d985270b961d7c0d04015814e036c22d8033021a0b5c16f80890c7e092405980ed01de3deca94923d020e0994592801500f61cea083c0db0c7e04d400b8b2300f60bac1d98caf0f3d03b65728e2d0ebe1d645e58017179902ce05380db08b600cc08682d705be02cc0768b4903d2030c5e68d51002e2f2a076c2fb005e060c42040b38492029c06d845b0066043416f80890c8618fc07680ef2a52148427b80b301fa1e7c08080c316fe005c5be40fda49a20f49c99355052a0ebc17a897c81df21a4437883d0f464d541ea80ee81db029c304824901b6116c019810d05be02240f4875901da34541ea8de081db13dc2828b7701670bec14f80fc814f114c16f80a718fe02cc2828c78814f114c16f845b021a0b5c5e1827301b203b45ba83510066029c00b8115163231f403d811081670b7c22982d71786116c086803304e603640768b75020e317c14b835118fe4c34434924d01660ae2083c35104e6059c63f930d10de1e8c1758b19000205b42f040ed84e607a40618c7f1aa2005c63e40dda6aa21143f38db9016709bc70940a7826a0832049c23907f902263218052810f0b4c5e9407d8b6a560c168405d836a165c0c1805d0802116c3b9800100fa12bc93885170e8213d203ec1b50002004c23a843a80bb0f6c214841d0166074202cd0e5005a017460590ec807b0c0c095400398ae263401e8ec30006021c5348d30807b5acc24d8242801f0b840078b5b018600f417080891812003c5ad8c0301b61d842838ebc801f300c170800f15ea09040448c09007a1804150840301ba003c57a80a717fe00f417080891812016460282410c02301c27c807d0b7e12fc0ad809280fb301c27c803d0112003c57a82e118120904300807d0a2a024a03ec7ed180e13e401e82e1011230240078af50ec24d8c434883d10ca0ebc42e886d113e016460280ed0cc61a2408a801b1e5e01f4a9e8be681db03b40e48c0c81db301c27c803d0112003c57a82e11812090430084a2814f029c01e405980b2301c0078af505c209040448c09007a1804150840301bb54b46068505094501660078af505c209040448c09007a180402c87ed09f2005c049c4a318190166232800f0b4a2bd201ecc0100b211440448c09002e00f400780ec807b2ffc0448c090126167457a8017181a1ab460182e117fe022403d8c0922e203643ab923d10da1fd406a80d70546377401e8163032609044c189870a0a050c13b87830fde1ff41a785e909463d0c04c873305e20ca2049c0891812005c6068daf05c202246048017181a1d5c16d40599802022460482e10fda1d7402c809317fe168c08380dd15ea2bcc120807b1eb230140b98117287205ac3da88a30332142c2438c0282d7022460482e10f46223407f8d9d0186303408a8b5a822f0b8442882d881bb2ffc3f68107022e1cbc0078b5b01e218640448c0917fe1d7406e8449089e301c20184e4822f2ffc170800f16b608ec04493291811041e3f6808918120b845d286030e0a2bd40078b5b04764ca202ccc0108a2016205bd39f289a1ccc35e408d8b461d740468893114e597caee408d8f4e1ee4175821327dd01663f68bff01120164604408988a63004046808915ea029e170807b016d02260448c0d05c2003c0f48b5a8113003c0448b5a811b116c5ff408985c2005c3f6952910de1e8c2298c0101864e8a007c00f17fe0224046809b0002093414f81b081271144600408d8112003c20a8bfe8113003c5ff84c50fda1d7c1da852710da) (q (ReplayFast.packedGroup 6 0x2e443a88151d6206dc9e982bf019711cc2188896817309b42829704805f1ab43af8671005e015c19e8f2f114a21c4042826d0a0a147a042c2492cae537c0534057840e05ac9eb8b10806719c40428057078a22ec436886910ea213c44f883d102a125400f8463006602e475881b681731ab47588b0501ba1aa40c68ddf241a0ebc26888652b7a2c62051c079164900ce3568033099619c4344914080af00cc02b826d010a19c43af81bd0a3e01ae435886f112a223429640578ce2021412488bb10da227c00f80b902d600cc427849508c61ab43448f9f11ba0594051805705a601aa02bc6ad00661a2402b406ba41a1aa40c68ddf09a2220cade806a817302149938671010a092445d886d109e1254231889f003e21a441e86ad00661a2458880b900af132c02b40b9a41a1aa40c68ddf09a256f431d40a3a35600bc26540858066141413680a700f22c9475c82d315e101e61a3835a80670094356803309f201dc0f8816700f22b3c093835a80f3059c0f88eb905a62b2203bd69f022a4ac40db80dd163e54a4a96937110d2100c6d18b1880671ab433880250ebe147c436884f092a118c44f801f0066045407b80772d3e2c1203bc1150d5a00bc2a1403388c60594566802f09962b5c7e084650a1e2b62017d20d134e377a012c1db02ca109a00fc33d1e5d00561bf81be801f005400f800f004a04a43f6801702224ba40904025803e003c00a802503760a1c9634025802a061c00f800f1456109200fc2d3002a065c124801f030e079412a8111004a537c0904025832e06bc06c824910de1e8c0128321017a032406780fb00ea028a012c86f0f4621ac3dd8869032e06bc06c81bb01961424177868f006607ac0d9807508ae227200fc01f0fda1d7c1698015032e06bc06c824901de03b40098e2d26de0614434886f249a20f43d191db020201e403b80bf08a206849aa9393023e0abc1a190f2803f0054b40876f030e20740924015802a005c3f6801f004a0b2c094800f050a005400b87ed003e0094165936f10de2234434883d249a04a4007824506ea180caee80cd049e4d549c98db901c2578414a88130f0e392c1744025803e3ae40178015002e3ae401287ed00f604a40078085019a034a042c015002e007c042965710de1e8c00993a309960de2042c025003e005400b87ed0172179c24c96571d7221a4437883d0f462234042807b0252003c06680d310ca4e8c1d282b129021ddc0a8800481a70b4c5d440cd85a6114411740859d7200be570932104cd009600f8015002e1fb4009802f059604a49b782d5001e21a49268025010a033414a8dce810b00bc00a80170fda007c165936f10da1ecc12282cf02e64cec0cc81150725009600a80170fda007c16582d50172021401240cd85a60ab40f694b0810b0fec1458988805f005400b87ed0172004c03680bd06f24c84012800f07f60a440668d6a803f005499081e5001d005605c802f0ec20b9c00a8175010a07340bb824d03fe0b9c06280d3084a007c19041ff85ce02f4157820525c213dc2888bfd0a4a267461b417785ce09243b0817704d50736173814100020a8c5814175805e0b9c124876102ea14940bbd38f176621d440a940504cd05d601782e7002a004c64e8451184a090415080bd080609da05cc02f02ea0b9c12480b92de607fa0bac17509ee004c3928663273a314c00b87ed02ee073400781bf02524ac4165925d1741073616981e5055a34b41654177802e1fb427b82492a523ae4414886d10ea1ccc44f88150d7205dc169969f16022d1c27e8bac82ef005c3f6800f037e0d049958177022a049a0bbd25d084a2d6205cc17509ee004c05c80170e4a1fb4331817705ba0924a948eb9105221b45d38733113e0b4c08186b882ef005c3f685a30c4a2244438944d062e08dc945800e817305d40bb802f010e13dc3b080b882ef00bc00a82e681730b9c2128b031bba02e41514175805e1d840e682490a4a4e3c0ba801717660b4c6c1800e82eb089c0e682490ec214949c787ed02ea2e9c169810302ed089e0e6852504921d849c797110c0211445d482d3258e003a0ffc4511849073601782e7002e1fb40ba82dd0c9a1804228824e82bb091ca96402f839a1dec380815d044e0b7413882cb005e09c416585e903fe576412585a30d3e003a017c4f7005e11e20ffc5e903fe5132138c5e90ec209149b181ff90ea366440a82ad24be099a0e6c451039a093c1478601048a09fc25141cd88a21c0400a81ff049a000471781cb039a09c2147c77b0e02093c11382cb0c02093400088851c5e222c0e581cd112a0ba423c84de83ff05742f4828f001e4f5c2a781fe851f057400a84510bd24c9c14b828f2d421fb2147c2d3051d0a5e27b824915f22bf446b80bd0b990a3e3b0824926de4e3c7d340cd8fda168c066415d82ba13dc993415d82ba00543b0828f040a05040009327081a566a147c15d00e610f400a8761002602f42168423051e566c6ee842515f90a3e2f487610492128c92d91971d7a1e448b785fd01aa20c429b415d80e600543b08013039a1444208815d04ee02f49eb8afb1bba304213bc511039a09dc1024015851e2d9414b850500290a5e9938b64851f4d44924850718590a1e2838120850b0b4c156427f8a0a0bb213bc4ef077a10ea139c505024109c61388c2508fe) (ReplayFast.packedGroup 6 0x16c1b8805d0026011c80b405d80ca0dc404380470026003c1c783112299016e049803b2d4200241498371008e004c007805b202e43cc01fc30f007d016e0098009086e043c0008179160e361201dc0930192003404380470cc6061402d82d301a200ec039405b830a298c02e403b810e061402d88b900760bca02ec05d05ee38a202ec05d03090326064809305221b5400b8013008e0336007827d2dd501c60388a2c8193031c04985b700ca004c00b80a7008e59f48799017229a44ac1888cca818f002414940a19b8a01ca049cca30142024c11e8249030a1d84292938f17a20b4c11e8249030a1d84292938f18ea040c07b40a1847a09245028a03030a011c043850524b6128c04c85ff0bfa157433493c2812713e42838ca7170e1bc46b8807280bb1dec5b9405b830a4c0c3bd8b6e807713dc063400980760b0c0df80090236277c02e805b006a193c5c889e5071208d202ec5470a9a380a02dd1d302de487c60c8a290511002600480131ace0174161805b006a029c32b832d06560a2c0df96bf0026002406693a108761a242f6850f027d0176161805b051606fcb5f96a102be05a401f405b858606fc02e96a100b5017600980091ace01741618281037e1344265809304a20592049c6a9031a22c43338a2111c61144207405d85860a0400480131b0a0a2c14681bf03ca060412a88b10cce0eb41c5853d1a4e1ce40078093237a2884188873d081e08a480b8451008d016e09d81648077004c7f18009819200240558035006e54541d396a11b5500d6082800e801310b40648065037e0a2c161843300122adc77683d700a50026064842d051606fc1618433006a064455b8ae700ca4094776820d041e02f40669253080e223c004805b1032208c41287d501a600ec050900b19663f84806843d00ba527a050cdbb060602843ee87d880772adc03290251dda223c41187d5103220940c8840700b60024929803b0e02039c06d80dd1b75039e03290171ac203761818fdb0fb1036e59c900d03ba03e470f405d89a62cdc96a81b500ba5184b6040d3817a26340c28249002e011c04388d7226e4c6c84e4035837e0b0c06480650516094c106842d15ce373c21880d304be00d2069c04f0485032605380ab037e0b0c145828d03f607cc0648963019f02446e740c9814e07d411080cf0192345a066c28b001e10844738423051a28b420e80cd088a2cdc78140cd9bda28d41d9853710461e5c1cc890304c20d2467440b9ad3e02acb5080b88157003c23d81312d425a7c05581330d1246f2055c47b1a95028e30c80f105f1002e1fd800a80ef2cfc051403780ee0b4c0e5881d0e6e0da467087392d4200dc0558cd5001e349c0188950815701dc0e5881d0e6e0da41698ce10a9a05bc8e9807705a6072c40e873706d23384b5080371a4e029a03bc07721be0c7405583690e6e0e2c12a813080ef0b4c1d380a700ca01dc3b7838b0432086c221800f2b4a5a740bc8283085a0334ab1840b0735033600b80a729de4e1c1ce85bb08f902e634480a680ef01dc053c951001d028e9248024810b2d5c03cceb901b501de34480378ed61bcc00992650e3e00dc02bc10b280100de379820301be019407382d32516086422192812ac6338423582930a8a27aa019c037014e00cc0b381e9004900ce02b8033258e0372019d6a10066048202bc03704e6029a01bc121002e00ce0cd801b001d0096007801f03e20094191402f8726232200fc02f2d4200cc0ae826d003e06da019c02f0066005c13640338472063c00780330ce60c8a019c4fb0dc206f43b096fd0e1100be007820100360c8a00fd2e90645006e33886ad0066006c00f802f08ee150c1828115027900be00f875f005e00dc12480852cae148c6b684f901f900de00d8671044a00dc7bf81b6806f006c112802f003e1ab4265803302821d7c33880372852229442c820b031e5a7c3448511140d00de3568056805f007c356801b006619c4436889f00ee00bc11285c3006e0d5a03bc01f0d5a006c26580330ce205b42e18057822a1a2448d402f803e1ab400d84cb0066050403c8077163a1a4c02b8689005e23a203bc01f003600cc356803789960504b4f8689132600be2148a06803f00cc01281f102ce01e454882d302d1006e01286710d5a006c01781f102ce595c4368869113e20f400f8acd0d5206346ef920d075e134443295bd15a500be3568033028200bc00d80570d2200dc111821b1c5d015e08a875f0ce21ae4452887100ee13e428f401b805e015c051801b0a265002051c02f00ae118c33892252d3e02e406680a309a601da066c0792cae21b444f801f24362c1205cc11501ba03dc27c807681471d7c15f818f038a13e437484e310ba23ba02bc02f0066009433881f102ce595c03c886d1522227c00f8acd2d86004cb5196cf0a1e0c7a017c0250ce202e4042886b10de2254446802f15be14b40b3402f805e034c09f92250066050402b851108e5015e356867100661a2401780b9010a21b444f801f00ae0334069813f109e118c07684910a0a028c0a540ed8282004c1cf83e70a2226542b280ed07c246aa076c3e7079e354c1fd918b0b223b32069c67101720214436889f003e486c02b40cd831a1aa40a084d1097601cc22280cd0a2204fc48240cd828236d448240b980660504012826d03e2)))) (q (q (ReplayFast.packedGroup 6 0x74415291d300e10066004803d00a200840d5800f009a006400e806501d6007c1e9804f161208ca00cc02100aa013400881ab00320a4c0e8895b23a5006601e80510032004401081e1035606a40d18001001e004c09d87dd05fa4f747d8865f0cb61b3433d80730bea111c10f843b269e079428b404d8042000460c801103c206ac0d480130006002c02380c70d5a01a434382a52516551c0a7403d8022013402d401d807a007202dc0210022002400081a909b607dc0f081ab001e0a4c032868725ba004c038404f97b23ffc1838ff280430044010404d8d5a002a024c3f9008f000c0df403b84aa0f3caf583cf00e607941e780e50d12003c12a838b0e7200ec2639609077a46f44aa8f57245500ee1e780e5098e079434480ab001e004c12a844d0c9646f43d88fe2806302140cf402b8676003a014c1671d720092011c01100161ab4015800f0172094401180131fc602ec13c80010d1201841fe873b2a8e550c03d835480470044015837104261342008c00913b9000e0158493085a00ac001802309260124014946500ce1e140084029804600ac249805b00920172011c00300560044acb802b0665000e01580131ace002c008802b05a60a4406782c500ca029c35680ad063a00c4014837b07fe07d40f781f90316008c2168002805700ec007802b00ca00b402781f7237900b603280a68057020c01d806500161ab40e882d3058a003c35680131b0a26a48de80a707fa0d7433887ab00550046169802d00161ab400890ec805b01cc00586ad002200b4958800b0b36061408c8249016d00b6004802c80770024039802d9b8a031c016810f03560b4c00586ad002636146b5889b0b460872016c2c5005a00d41ae8793004100b602682c500161ab4004927d054e14f42a6803b006a00b43c98d7313120c0201dc013021e59f4030843a805b0864162800b0d5a002401a87b7026e52c410b84cc80435294005401f91f61f14703400b803e004c010800b1fc600b40268da5008e012c01d4047806a029c0ab839a80770084009800b1fc600b40268009003e00ec023819d00c609f401a406380263f8c6d282910012193c3db839b014e15ec0d581ad045604cc19b8215087609643b78e00809b02c405a4047804200b4009800b1fc6007c00496a1037e0c84b5d9465033a019c03180470d921b0c19f8c0b0069011e00f80090026002c7f18021005a5a840df82c70522085416283210076029c2bd80a5045610ec16695572e2900ee026946b014e07dc052402d8026359c005c0210522007c0248423001600b4b4095f9013900b62118049052206fc02d95f900ba0272005c0210092043c00f8009001602a42188035014e067432b84251ae60bf2010c009004201a405380a5009e07da010c013003e00b47f180c700ca008436681bf014a0b1c2338154805b004c071801f00760024acb876300ca00842c586fb014e06fc24980291b8a01f2014c2c500de0c7200fc0130012007c0df8047005a024c04182c500d21c7405280a7267a1edc14c87ab0012007c023829303a200b40da809f037e024c014817b0f5a004c0398d7702a64a84096409f801201a2049c0470012027c049829300d247ec0534093813e028c049802d003e06fc05080650d0e004c053896303523f8c16288b103be0a9c0eb81d9014b46f400740a1808e007c01d801314624c84050409f808e007c0df803b0052565c00f81bf008e00ec014876300ca007c0df8047005a06d4014809f1bea004c0048073088a18646e28299087613dc257812d065d00a6004829306ee00a2051c02d008e007c01d80a3014a06d40c1817f0302086c1118ced0166000e00189ac816700241b940a5805a011c051818302fe00ec67684290ec5028e01681a3008e57a2049c02d008e03ca016d5a7007600b400f809306ad00b6023802c814305f42f48c9880df07d446c806f07e9024e03d8a2281070024050405d80e6186407882f9053e207a02dc10f006a029c32b80490012361c1d380df062a5aec3a48743267a1522023c0470026016c09783250016373a02dc01f037e011cb458067014601ca023c00f0026007c6c2804706422c3c6b380091311011e00f81bf00263f8c16280471ace09f402d8427190d016e0098fe31b0a09f401a84270f621e4c6754047803e010c0df80131fc60b146c28291007600240938b7d06722db4a58836d257a1e143d88792803f0b4c01d8047003e016c11681d30ef607f402e821101c209d4945877b03fa08fc3b0821904aa35dc012818926c613f443587bb03ce052412d405d8ef607f4301876100ba086412a802526c621a492682ef057a4eac160405d8ef64a2c0fe405b8076007c02d8eb9008d016e0238b550ec21dec0618ddd17c60794577401f8076011cb4f805b003e020c02e8be315de1d5c6ee4083808e5a7c00f80010196020c5f193d7039d020e06c80c4803f08b40fe801f2606000406582c080b702f4b4f81db0076011c02d801f018202fc02e8be312da25c457787570bd209243c082a3014a38b443488290282084406b87ff0e5e225c5de835927ae048c182815880bb3ae400fc22d03fa007c2f48d2c808f056c0b180d9008e5a7c0e48e2d006639dc02dc0bd0641011e0ad80d90492004c12e80b3096a07a43cf87a301060bbc43781b10f1a5a8a01dc0930076) (q (ReplayFast.packedGroup 5 0x69c04580e5037e058403940278026003c01f8d84802f00b4004829303b6009c00b801100260194053831d1b9d00b60168017001b0b4c006402d80ea00ac061823b03824d82015c02b002e004400981390e4900ae0ed802700ca005c008800900260a4c1928dce804f004c00b80111acd006e1698000802f030c001800101b23544005400d801a004c0088015806e359a006c01300220faa000c00d000200540df876f0716086c0048178802b005c00687010036000400780152d4222740138a7900ee0692013c10d16a213ec99382ba802b00340078017002a2b945da833b02e254ac0f14017801a0004b4081be801b06fc013800d002e5a84b40876105522d5c57880c303c6141c0a488bc804f0104013401b803606fa013c03b0099006e00d802b004e010400486ad00a1009eb4f8013004a0694564802d004e492200dc02b007a013c011805504de006c0054055804a069457882490bd2078c37189be809f00ac0278025034a2bc49a88ac8809f002400d800b09c2013200dc6ad003500363568089001a002c0088e908057064401686ad0056002a016c01b005a0132015c5bf0056004403f402b8b7e013c008969d21da00ac5dc404f807a0004356800b00223a443318d8d03c500f6027803d1779013e0278017177d0146270800a809f0c6408b93d703c501360008be2808306fc0f2802d805a003c02081150696006c0b18aef16aa051c08e8256808300f400a8bcb00825a7c5aa404195de0104007403d803606fa01dc01b00024c845e6402f801e051c1a4803c8037006c00081e3005e2d5c011803b15e20114007403b8002006c044802d009e43b45dc833d001d00be016800100360224b2b886f0f4621ac3dd897512f2030c28391d1018a01b40a68149028a035406b807515e200ec3bc401b801e00b400d83492d3e00bc020c147007b43b400c8f82805f0d24086808d16960044876401b83ca006a016c22d00020aa40f1800f005a3d0413d402d801e004c01696cf00ae0794017402d863252e4b4f82ba8003000411681bf025617a43808013001e19b40168041057500b60118806800300040b18249001617a40b1882908a22e2a000c1bf005a092401e80010196014408b86e300990146000965710de1e8c19080bd01fe01d401181b4809f00040c096bf00ea03a4575403d807a003c336801b00d64dba00dc01b03c50136ae281e2807b069400783490e5a078a016c1e916aa043412481e30cd614142f4809880435afc00c9232803f003c6c78019014d00761f786790059006600480190042000490f8c19002207840d5800f0026000c00580c70d5a01a467694b10d0e) (ReplayFast.packedGroup 4 0x38b40c2401d804a005c01440078026003c00381910412007c015801d00ca0a44146817b037206d46fa80470b7216fc0188027030233e4057803d01e900ae02380070136031a003c00f000e012402385bf21da02441ab821d005a17a40154007801e007c0488007008e0024149809706ae087401a802b806e04540158126806f1c647084007801e007c04886d500fe57e40238039000e070c01b80358bd200d201cc209041a243c0bc80690cae00fc04a8326806f00dc1a28f32806f2c9419c8b10800b001402983d1006d00c61e7826321ca39bc01c4003856600c2000c0030001010615983ea807f0bfc000403d853a0002003c0071ff500ee00390048073001c7e94037800e402a01ac007202d00160038004805b001c82040279742005c5098a10803f00440234007800e019400f4007818e009c04d800f004e01d4131803f00860c441fd808105160a448128039006a04c4055829b037e0acc0038689001e009c03a8263007e00d4134828b0606020401687d8800f0f3c4c29067000e44b201ac02707f602046b3402d85220fec36a95f9011e012c2d3892d0cae5a8417f81be804f009c087828b0026003c03a8291007e00d4053805921e6195c029905b00be439c08996e700e611341c395a515d60e9a013c02700960a2c21b801904ca))) (q (ReplayFast.packedGroup 3 0x43b40038001001600440078349000703940124001800e004400980010006001c01180110026000400a800b032a00bc11881c6802b001c0058011001e0d24001c1e5004900060038023001600040438df30005004e00985e90076001c2f487010046002c008800f06920cf4012801500421dec0ea4015800e002c01186ad00261a240664011800e006c00b80110026005200bc007002e039401380170016003c0228032802f001c0118001002e007c00e802903ca01e2014c0070046000400f801d002e002c00780270492175c4e380750042041a013ceb9000100360068006802b001c00a8040803f03640058eb90ebe) (q (ReplayFast.packedGroup 1 0x2c0008011001e008c0c9802f004a0014aa681e5026900160038255001e00641be8001002206140058009067a050ca58802102120a4400240018002) (ReplayFast.packedGroup 0 0xd000e002c008800f000201140014001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35223 : (runProg 6 (evenMask 217) (s35223,get4 s35223 0) p35223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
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
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [40, 43] [30] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h48 h82 h84 h86 h88 h90 h92 h94 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35223 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R (R (R Z7233 u44 44) u82 82) u92 92),(R u1 Z3 1)⟩,⟨(R Z720 u94 94),Z4580,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1868,(R Z5534 u90 90),Z1868,Z1868⟩,⟨(R u63 Z2814 63),Z6600,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z164 u20 20),Z3794,Z7414,(R Z164 u20 20)⟩,⟨(R u84 Z951 84),(R Z4813 u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2143,(R Z5732 u106 106),Z2143,Z2143⟩,⟨Z2992,Z6815,Z2992,Z2992⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4062,(R Z7650 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨Z1287,(R Z4977 u90 90),Z1287,Z1287⟩,⟨Z2355,Z6030,Z2355,Z2355⟩,⟨Z3177,Z6937,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z544 79),(R Z4376 u90 90),(R Z7788 u44 44),(R u79 Z544 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5150 u106 106),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),(R (R Z6252 u30 30) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,Z7106,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7253 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R Z4664 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5563 u90 90),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2870,Z6710,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z199 1),Z3861,Z7444,(R u1 Z199 1)⟩,⟨(R Z1070 u86 86),Z4851,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5771 u106 106),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3056 127),(R (R Z6836 u30 30) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4130,(R (R Z7688 u30 30) u94 94),Z406⟩,⟨Z1355,Z5009,Z1355,Z1355⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R Z6084 u44 44),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R Z3226 u94 94),(R (R (R Z6987 u30 30) u44 44) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z593,(R Z4420 u90 90),Z7837,Z593⟩,⟨(R Z1733 u38 38),(R Z5418 u90 90),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2658,(R (R Z6408 u30 30) u94 94),Z2658,Z2658⟩,⟨Z3394,Z7128,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R (R Z7285 u44 44) u82 82),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),Z4732,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5600,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u88 Z2903 88),Z6742,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u22 Z259 22),Z3886,(R Z7569 u92 92),(R u22 Z259 22)⟩,⟨Z1155,Z4897,Z1155,Z1155⟩,⟨Z2277,(R Z5846 u106 106),Z2277,Z2277⟩,⟨Z3099,(R Z6874 u44 44),Z3099,Z3099⟩⟩,⟨⟨Z459,Z4172,(R (R (R Z7726 u30 30) u44 44) u94 94),Z459⟩,⟨Z1401,Z5054,Z1401,Z1401⟩,⟨(R u113 Z2528 113),Z6136,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R Z7022 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4482,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1808,Z5454,Z1808,Z1808⟩,⟨Z2694,(R (R Z6496 u30 30) u94 94),Z2694,Z2694⟩,⟨Z3458,(R Z7163 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R (R Z7349 u30 30) u94 94),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4755,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5656 u106 106),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u113 Z2958 113),(R Z6763 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4000,(R Z7624 u44 44),(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4952 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2317 u47 47),Z5960,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3127 63),Z6900,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4344 u106 106),Z7756,(R Z506 u90 90)⟩,⟨Z1493,(R Z5112 u90 90),Z1493,Z1493⟩,⟨(R u49 Z2545 49),(R Z6194 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7048 u44 44) u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z689,Z4524,Z689,Z689⟩,⟨(R u104 Z1849 104),Z5507,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2750,Z6540,Z2750,Z2750⟩,⟨Z3538,(R (R (R Z7191 u30 30) u82 82) u94 94),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R (R (R Z7238 u30 30) u82 82) u94 94),(R u1 Z8 1)⟩,⟨(R u15 Z726 15),Z4588,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1893 u38 38),(R Z5539 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R Z6653 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z172,Z3826,(R (R Z7429 u44 44) u92 92),Z172⟩,⟨Z969,(R Z4818 u90 90),Z969,Z969⟩,⟨Z2153,(R Z5737 u106 106),Z2153,Z2153⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6820 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u104 Z383 104),Z4076,(R Z7656 u92 92),(R u104 Z383 104)⟩,⟨Z1296,Z4983,Z1296,Z1296⟩,⟨(R u48 Z2364 48),Z6040,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3198,(R Z6959 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),(R Z4380 u90 90),Z7792,(R u79 Z555 79)⟩,⟨(R u88 Z1652 88),Z5156,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2622 113),Z6272,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3328,(R (R Z7113 u44 44) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R (R Z7260 u44 44) u82 82),(R u65 Z29 65)⟩,⟨(R u79 Z750 79),Z4684,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5569 u90 90) u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6716,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,Z7452,(R u65 Z221 65)⟩,⟨Z1075,Z4857,Z1075,Z1075⟩,⟨Z2219,Z5786,Z2219,Z2219⟩,⟨(R u127 Z3063 127),(R Z6843 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4140,(R (R Z7694 u30 30) u94 94),(R u1 Z423 1)⟩,⟨Z1367,Z5018,Z1367,Z1367⟩,⟨(R u49 Z2509 49),Z6098,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),(R (R Z6991 u30 30) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z604,Z4432,(R Z7844 u44 44),Z604⟩,⟨(R Z1737 u38 38),(R Z5423 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2671 u20 20),(R Z6432 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3412,Z7133,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,(R Z7291 u82 82),(R u65 Z62 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4738,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 Z2007 104),Z5606,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),Z6746,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3926,(R (R (R Z7583 u30 30) u44 44) u94 94),(R u102 Z282 102)⟩,⟨(R u88 Z1161 88),Z4906,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2290 u106 106) u112 112),Z5856,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3109,Z6878,Z3109,Z3109⟩⟩,⟨⟨Z472,Z4186,(R (R Z7730 u30 30) u94 94),Z472⟩,⟨Z1410,Z5091,Z1410,Z1410⟩,⟨(R u113 Z2532 113),(R Z6152 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z7029 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4492,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1814,Z5461,Z1814,Z1814⟩,⟨(R u49 Z2712 49),(R (R Z6510 u30 30) u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,Z7167,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,Z7356,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4763,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2087,(R Z5691 u106 106),Z2087,Z2087⟩,⟨Z2971,Z6780,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z340 79),Z4008,(R (R (R Z7635 u30 30) u92 92) u94 94),(R u79 Z340 79)⟩,⟨Z1239,Z4958,Z1239,Z1239⟩,⟨Z2338,Z5970,Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R (R (R Z6906 u30 30) u82 82) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4358,(R Z7761 u44 44),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1497 u94 94),(R Z5120 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6204 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R (R Z7057 u30 30) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4536,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1853,(R Z5511 u90 90),Z1853,Z1853⟩,⟨(R u22 Z2768 22),Z6553,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3553,(R Z7199 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R (R (R (R Z7243 u30 30) u44 44) u82 82) u94 94),(R u1 Z15 1)⟩,⟨(R u15 Z732 15),Z4638,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1899 102),(R (R Z5544 u90 90) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),Z6670,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3831,(R (R Z7435 u30 30) u94 94),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4824 u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2157 u44 44),Z5744,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,(R Z6826 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z391 88),(R Z4096 u106 106),(R (R Z7673 u44 44) u92 92),(R u88 Z391 88)⟩,⟨Z1303,Z4990,Z1303,Z1303⟩,⟨(R u102 Z2383 102),(R Z6056 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3203 u30 30),(R Z6972 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z565,(R Z4400 u90 90),Z7804,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z6306 u30 30) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3353,(R (R Z7119 u30 30) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R Z7264 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),Z4700,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5576 u90 90),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u88 Z2889 88),(R Z6726 u44 44),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,Z7475,(R u65 Z232 65)⟩,⟨(R u22 Z1095 22),Z4866,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2230,(R Z5820 u106 106),Z2230,Z2230⟩,⟨Z3080,(R Z6851 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z437 65),Z4148,(R (R Z7701 u30 30) u94 94),(R u65 Z437 65)⟩,⟨(R Z1389 u92 92),Z5035,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2516 49),Z6120,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3240 63),Z6998,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z613,Z4452,(R Z7848 u44 44),Z613⟩,⟨Z1770,(R Z5429 u90 90),Z1770,Z1770⟩,⟨(R u84 Z2682 84),(R Z6456 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3433,Z7142,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7297,(R u65 Z70 65)⟩,⟨(R u79 Z787 79),(R Z4744 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5615,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2940 113),(R (R (R Z6753 u30 30) u82 82) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3976,(R (R Z7587 u30 30) u94 94),(R Z294 u86 86)⟩,⟨Z1181,Z4911,Z1181,Z1181⟩,⟨(R (R Z2294 u106 106) u112 112),Z5874,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3119 u92 92),Z6882,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z480,Z4318,Z7737,Z480⟩,⟨(R Z1418 u20 20),Z5097,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2536 113),Z6168,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),Z7035,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4508,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,Z5471,Z1821,Z1821⟩,⟨(R u113 Z2731 113),(R (R Z6520 u30 30) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3493,(R Z7173 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7383 u44 44),(R u65 Z130 65)⟩,⟨Z934,(R Z4799 u90 90),Z934,Z934⟩,⟨Z2108,Z5712,Z2108,Z2108⟩,⟨Z2981,(R Z6788 u44 44),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z346 79),(R Z4024 u106 106),(R (R (R Z7640 u30 30) u92 92) u94 94),(R u79 Z346 79)⟩,⟨Z1260,Z4965,Z1260,Z1260⟩,⟨Z2344,Z5990,Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R Z6914 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4363,Z7765,(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5131 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6220 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3299 127),(R Z7070 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z704,Z4548,Z704,Z704⟩,⟨(R u104 Z1857 104),(R Z5520 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 Z2787 102),Z6564,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3566,(R Z7217 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R (R Z7247 u30 30) u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R Z4652 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1906 102),(R Z5549 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2852 127),(R Z6684 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z185,Z3849,(R (R Z7440 u30 30) u94 94),Z185⟩,⟨Z1038,Z4836,Z1038,Z1038⟩,⟨Z2189,Z5752,Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R (R Z6831 u30 30) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4112,(R (R Z7679 u44 44) u92 92),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1341,Z5004,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6064,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R Z6980 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R Z587 u44 44),(R Z4410 u90 90),(R Z7833 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5186,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,Z6342,Z2645,Z2645⟩,⟨Z3372,(R (R Z7124 u30 30) u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R Z7280 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z759 15),Z4724,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1969 102),(R Z5584 u90 90),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u88 Z2898 88),(R Z6731 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,Z7486,(R u65 Z239 65)⟩,⟨(R Z1150 u24 24),(R Z4886 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2238,(R Z5840 u106 106),Z2238,Z2238⟩,⟨(R Z3094 u44 44),(R Z6858 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4162 u106 106),(R (R Z7719 u30 30) u94 94),(R u65 Z447 65)⟩,⟨Z1395,(R Z5041 u106 106),Z1395,Z1395⟩,⟨(R u49 Z2524 49),(R (R Z6126 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),Z7006,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z617 u92 92),Z4468,Z7852,(R Z617 u92 92)⟩,⟨Z1796,Z5442,Z1796,Z1796⟩,⟨(R u84 Z2689 84),(R (R Z6476 u44 44) u92 92),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3439,(R Z7158 u44 44),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R Z7327 u44 44),(R u1 Z91 1)⟩,⟨(R Z810 u112 112),Z4749,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u104 Z2066 104),Z5650,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2952 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3992,(R Z7600 u44 44),(R u15 Z308 15)⟩,⟨(R u88 Z1217 88),Z4916,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2303,Z5922,Z2303,Z2303⟩,⟨(R Z3123 u92 92),Z6891,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z484,Z4326,Z7744,Z484⟩,⟨(R Z1470 u30 30),(R Z5102 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2541,(R Z6184 u82 82),Z2541,Z2541⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7041 u82 82) u92 92),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z669,Z4514,Z669,Z669⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z5491 u106 106),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2739 113),(R (R Z6530 u30 30) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3500,(R (R Z7183 u44 44) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3767,(R Z7390 u44 44),Z152⟩,⟨(R Z941 u20 20),(R Z4806 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2134 u106 106),(R Z5725 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2988,(R (R Z6807 u30 30) u94 94),Z2988,Z2988⟩⟩,⟨⟨Z364,Z4040,(R Z7646 u92 92),Z364⟩,⟨(R Z1282 u90 90),(R Z4971 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2349 48),Z6000,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3164 127),Z6930,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4367,(R Z7771 u44 44),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5143,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),(R Z6232 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,(R (R Z7096 u30 30) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z712,Z4560,Z712,Z712⟩,⟨(R u104 Z1861 104),(R Z5529 u90 90),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2801 u86 86),Z6580,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3578,(R Z7225 u82 82),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R (R Z7234 u82 82) u92 92),(R u1 Z4 1)⟩,⟨(R Z721 u94 94),Z4581,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1871,(R (R Z5535 u90 90) u106 106),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z6608,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z165 u20 20),Z3799,(R Z7418 u44 44),(R Z165 u20 20)⟩,⟨(R u84 Z952 84),(R Z4814 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2144,(R Z5733 u106 106),Z2144,Z2144⟩,⟨Z3002,Z6817,Z3002,Z3002⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4064,(R Z7651 u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨Z1290,(R Z4978 u90 90),Z1290,Z1290⟩,⟨Z2358,Z6032,Z2358,Z2358⟩,⟨Z3189,(R Z6941 u44 44),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z545 79),(R Z4377 u90 90),(R Z7789 u44 44),(R u79 Z545 79)⟩,⟨(R Z1629 u30 30),Z5152,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2598 49),Z6256,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R (R (R Z7107 u30 30) u92 92) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7254 u82 82),(R u65 Z26 65)⟩,⟨(R u79 Z747 79),(R Z4668 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5564 u90 90),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2880 u40 40),Z6712,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z201 1),Z3862,(R Z7448 u44 44),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R Z4852 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z5772 u106 106),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3057 127),(R (R Z6837 u30 30) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4132,(R (R Z7691 u30 30) u94 94),(R u1 Z414 1)⟩,⟨Z1356,Z5010,Z1356,Z1356⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6086,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R Z3227 u94 94),(R (R Z6988 u30 30) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z595,Z4424,Z7839,Z595⟩,⟨(R Z1734 u38 38),(R Z5419 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2664,Z6410,Z2664,Z2664⟩,⟨Z3395,Z7129,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R (R Z7286 u44 44) u82 82),(R u1 Z43 1)⟩,⟨(R u15 Z764 15),Z4733,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5601 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6743 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u22 Z261 22),Z3902,(R (R Z7573 u44 44) u92 92),(R u22 Z261 22)⟩,⟨(R u88 Z1156 88),Z4901,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2278,(R Z5850 u106 106),Z2278,Z2278⟩,⟨Z3100,(R Z6875 u44 44),Z3100,Z3100⟩⟩,⟨⟨Z463,Z4178,(R (R Z7727 u30 30) u94 94),Z463⟩,⟨Z1404,Z5055,Z1404,Z1404⟩,⟨(R u113 Z2529 113),Z6140,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),Z7026,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4484,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1809,Z5456,Z1809,Z1809⟩,⟨Z2700,(R (R Z6498 u30 30) u94 94),Z2700,Z2700⟩,⟨Z3460,(R Z7164 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,(R (R Z7350 u30 30) u94 94),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4757,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2083,Z5660,Z2083,Z2083⟩,⟨Z2965,Z6764,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),Z4002,(R Z7626 u44 44),(R u79 Z328 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4953,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2318 u47 47),(R Z5962 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3128 63),(R Z6901 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4346,Z7758,(R Z507 u106 106)⟩,⟨(R Z1494 u94 94),(R Z5113 u90 90),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2546 49),(R Z6196 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z7049 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4528 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 Z1850 104),Z5508,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2753,Z6546,Z2753,Z2753⟩,⟨Z3540,(R Z7192 u82 82),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R (R Z7239 u30 30) u82 82) u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z727 15),(R Z4624 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R Z5540 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6656 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 Z175 84),Z3827,(R Z7432 u92 92),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4819 u90 90) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2154,Z5740,Z2154,Z2154⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6823 u92 92),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u104 Z386 104),Z4078,(R Z7657 u92 92),(R u104 Z386 104)⟩,⟨Z1297,(R Z4984 u106 106),Z1297,Z1297⟩,⟨Z2367,Z6042,Z2367,Z2367⟩,⟨(R Z3199 u30 30),(R (R Z6960 u30 30) u94 94),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4384 u90 90),Z7793,(R u79 Z556 79)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5166,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2623 113),(R Z6276 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3335,(R Z7114 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7261 u82 82),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),Z4688,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5570 u90 90) u106 106),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6720 u30 30) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R Z7456 u44 44),(R u65 Z225 65)⟩,⟨(R u22 Z1082 22),Z4858,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2223,Z5787,Z2223,Z2223⟩,⟨Z3068,Z6844,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z424 1),Z4142,(R (R Z7695 u30 30) u94 94),(R u1 Z424 1)⟩,⟨Z1381,Z5019,Z1381,Z1381⟩,⟨(R u49 Z2511 49),Z6100,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3234 63),Z6992,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z606,Z4440,(R Z7845 u44 44),Z606⟩,⟨(R u102 Z1757 102),(R (R Z5424 u90 90) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2673 u20 20),Z6448,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3417,Z7134,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R Z7292 u82 82),(R u65 Z63 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4739,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u104 Z2009 104),Z5607,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),(R Z6749 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3930,(R (R Z7584 u30 30) u94 94),(R u102 Z286 102)⟩,⟨(R u88 Z1162 88),(R Z4907 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2291 u106 106) u112 112),Z5867,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3111,Z6879,Z3111,Z3111⟩⟩,⟨⟨Z475,Z4188,(R (R Z7731 u30 30) u94 94),Z475⟩,⟨Z1413,Z5092,Z1413,Z1413⟩,⟨(R u113 Z2533 113),Z6156,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R Z7030 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4496,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1815,Z5462,Z1815,Z1815⟩,⟨(R u49 Z2717 49),(R (R Z6512 u30 30) u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3467,Z7169,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R Z7357 u44 44),(R u65 Z127 65)⟩,⟨(R u22 Z882 22),Z4765,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z2089,Z5705,Z2089,Z2089⟩,⟨Z2977,(R (R Z6782 u30 30) u94 94),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z4010,(R (R (R Z7637 u30 30) u92 92) u94 94),(R u79 Z341 79)⟩,⟨Z1248,(R Z4959 u106 106),Z1248,Z1248⟩,⟨Z2340,(R Z5984 u92 92),Z2340,Z2340⟩,⟨Z3149,(R Z6907 u82 82),Z3149,Z3149⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4360,(R Z7762 u44 44),(R (R Z511 u90 90) u106 106)⟩,⟨Z1499,Z5124,Z1499,Z1499⟩,⟨(R u49 Z2550 49),(R Z6212 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),Z7058,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4542,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1854,(R (R Z5514 u90 90) u106 106),Z1854,Z1854⟩,⟨(R u22 Z2771 22),Z6556,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3555,(R Z7201 u82 82),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R (R Z7244 u30 30) u82 82) u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z4640,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1900 102),(R Z5545 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),Z6672,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z182,Z3832,(R (R Z7436 u30 30) u94 94),Z182⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4825 u90 90),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z2158 u44 44),Z5745,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6828 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4098,(R Z7674 u92 92),(R u104 Z392 104)⟩,⟨Z1304,Z4991,Z1304,Z1304⟩,⟨Z2384,(R (R Z6058 u30 30) u94 94),Z2384,Z2384⟩,⟨Z3208,(R Z6976 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z568,(R Z4401 u90 90),(R Z7810 u44 44),Z568⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z6310,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3355,(R (R Z7120 u30 30) u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R (R Z7267 u44 44) u82 82),Z35⟩,⟨(R u79 Z755 79),Z4704,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5578 u90 90),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u88 Z2892 88),Z6728,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R Z7479 u44 44),(R u65 Z233 65)⟩,⟨Z1129,Z4867,Z1129,Z1129⟩,⟨Z2235,(R Z5821 u106 106),Z2235,Z2235⟩,⟨Z3082,Z6852,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),Z4149,(R (R Z7702 u30 30) u94 94),(R u65 Z440 65)⟩,⟨(R Z1390 u92 92),(R Z5037 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2517 49),(R Z6122 u92 92),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3241 63),Z6999,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4460,Z7849,(R Z614 u92 92)⟩,⟨Z1782,(R Z5430 u90 90),Z1782,Z1782⟩,⟨(R u84 Z2683 84),(R Z6460 u92 92),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3434,Z7143,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7298,Z88⟩,⟨(R u79 Z789 79),Z4745,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5630,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6754 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z3978,Z7588,Z300⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4913,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2295,Z5882,Z2295,Z2295⟩,⟨(R Z3120 u92 92),(R Z6884 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z481,Z4320,Z7739,Z481⟩,⟨(R Z1420 u20 20),Z5099,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2537 113),(R Z6172 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),Z7036,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,Z5472,Z1822,Z1822⟩,⟨(R u113 Z2732 113),(R (R Z6524 u30 30) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3495,(R (R Z7176 u82 82) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7387,Z139⟩,⟨Z935,Z4801,Z935,Z935⟩,⟨(R Z2130 u106 106),Z5714,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2984,Z6790,Z2984,Z2984⟩⟩,⟨⟨Z349,Z4028,(R (R (R Z7641 u30 30) u92 92) u94 94),Z349⟩,⟨Z1273,(R Z4966 u90 90),Z1273,Z1273⟩,⟨Z2345,Z5992,Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R Z6916 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4364,Z7766,(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5138,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6222 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R Z3316 u112 112),(R (R Z7071 u30 30) u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z706,Z4550,Z706,Z706⟩,⟨Z1858,(R Z5521 u90 90),Z1858,Z1858⟩,⟨Z2790,Z6566,Z2790,Z2790⟩,⟨Z3572,(R Z7218 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7248 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z743 79),(R Z4653 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,(R Z5550 u90 90),Z1923,Z1923⟩,⟨Z2855,(R Z6688 u44 44),Z2855,Z2855⟩⟩,⟨⟨(R u84 Z187 84),Z3854,(R (R Z7441 u30 30) u94 94),(R u84 Z187 84)⟩,⟨Z1063,Z4838,Z1063,Z1063⟩,⟨Z2203,(R Z5761 u106 106),Z2203,Z2203⟩,⟨(R u127 Z3049 127),(R (R Z6833 u30 30) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4116,(R (R Z7681 u44 44) u92 92),(R u104 Z397 104)⟩,⟨Z1343,(R Z5005 u106 106),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6068,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3220,(R Z6981 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R Z588 u44 44),(R Z4411 u90 90),(R Z7834 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5190,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6344,Z2647,Z2647⟩,⟨Z3375,(R (R Z7125 u30 30) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7282 u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z4726,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1975 102),(R Z5585 u90 90),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 Z2899 104),(R (R Z6737 u30 30) u94 94),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z244,Z3881,Z7488,Z244⟩,⟨(R Z1151 u24 24),(R Z4887 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2240,(R Z5842 u106 106),Z2240,Z2240⟩,⟨(R Z3095 u44 44),(R Z6869 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4164 u106 106),(R (R (R Z7723 u30 30) u44 44) u94 94),(R u65 Z449 65)⟩,⟨Z1397,Z5044,Z1397,Z1397⟩,⟨(R u113 Z2525 113),(R (R Z6128 u30 30) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),Z7007,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,Z4470,Z618,Z618⟩,⟨Z1797,Z5451,Z1797,Z1797⟩,⟨Z2690,(R Z6490 u92 92),Z2690,Z2690⟩,⟨Z3452,Z7159,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R (R (R Z7332 u30 30) u92 92) u94 94),(R u1 Z92 1)⟩,⟨Z811,Z4750,Z811,Z811⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5652,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6760 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3994 u90 90),Z7602,(R u15 Z309 15)⟩,⟨(R u88 Z1218 88),Z4918,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2304,Z5930,Z2304,Z2304⟩,⟨Z3124,Z6895,Z3124,Z3124⟩⟩,⟨⟨Z485,Z4328,Z7747,Z485⟩,⟨(R Z1471 u30 30),(R Z5104 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2542 49),(R (R Z6188 u82 82) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z7042 u30 30) u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,Z4515,Z671,Z671⟩,⟨(R u104 Z1845 104),(R Z5492 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2743 113),(R (R Z6532 u30 30) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3505,(R Z7186 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z159,Z3769,(R Z7411 u92 92),Z159⟩,⟨(R u84 Z948 84),Z4810,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2135,Z5729,Z2135,Z2135⟩,⟨Z2989,Z6808,Z2989,Z2989⟩⟩,⟨⟨(R Z374 u24 24),Z4044,(R (R Z7647 u44 44) u92 92),(R Z374 u24 24)⟩,⟨(R Z1283 u90 90),(R (R Z4972 u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u48 Z2351 48),Z6008,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3165 127),(R Z6934 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4368,(R Z7782 u44 44),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5145,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2593 u82 82),Z6244,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3320,Z7097,Z3320,Z3320⟩⟩,⟨⟨Z715,(R Z4564 u106 106),Z715,Z715⟩,⟨(R u104 Z1862 104),(R Z5530 u90 90),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2806,(R Z6584 u44 44),Z2806,Z2806⟩,⟨Z3585,(R (R (R (R Z7227 u30 30) u82 82) u92 92) u94 94),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R (R Z7236 u82 82) u92 92),(R u1 Z5 1)⟩,⟨(R Z722 u94 94),Z4583,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1885,(R Z5536 u90 90),Z1885,Z1885⟩,⟨(R u63 Z2820 63),(R Z6612 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z166 u20 20),Z3813,(R (R (R Z7423 u30 30) u92 92) u94 94),(R Z166 u20 20)⟩,⟨(R u84 Z953 84),(R Z4815 u90 90),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2145,(R Z5735 u106 106),Z2145,Z2145⟩,⟨(R Z3012 u106 106),(R (R (R Z6818 u30 30) u92 92) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4068 u90 90),(R Z7654 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,Z4980,Z1291,Z1291⟩,⟨(R u48 Z2360 48),(R Z6034 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3191,Z6943,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z550 79),(R Z4378 u90 90),(R Z7790 u44 44),(R u79 Z550 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5154,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),Z6260,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,(R Z7108 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7255 u82 82),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),(R Z4672 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1956 102),(R Z5565 u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6713,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z207 1),Z3863,Z7450,(R u1 Z207 1)⟩,⟨(R Z1072 u86 86),Z4853,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2217,(R Z5773 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3061 127),(R (R Z6838 u30 30) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4134 u90 90),(R (R (R Z7692 u30 30) u44 44) u94 94),(R u1 Z415 1)⟩,⟨Z1364,Z5011,Z1364,Z1364⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6090,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R Z3228 u94 94),(R (R Z6989 u30 30) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z600,Z4426,Z7841,Z600⟩,⟨(R Z1735 u38 38),(R Z5420 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2669 u20 20),Z6412,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3397,Z7131,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R Z7289 u82 82),(R u1 Z44 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4736,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 Z2004 104),Z5603,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6744,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z269 u38 38),Z3903,(R Z7574 u92 92),(R Z269 u38 38)⟩,⟨(R u88 Z1158 88),Z4902,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2288,(R Z5851 u106 106),Z2288,Z2288⟩,⟨Z3105,(R Z6876 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z466,Z4180,(R (R Z7728 u30 30) u94 94),Z466⟩,⟨Z1406,Z5056,Z1406,Z1406⟩,⟨(R u113 Z2530 113),Z6146,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R Z7027 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4486 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1812,(R Z5457 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2706 49),(R (R Z6500 u30 30) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,(R Z7165 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R (R Z7351 u30 30) u94 94),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4758,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2084,(R Z5665 u106 106),Z2084,Z2084⟩,⟨Z2968,Z6773,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z331 79),Z4004,(R (R (R Z7633 u30 30) u92 92) u94 94),(R u79 Z331 79)⟩,⟨Z1235,Z4955,Z1235,Z1235⟩,⟨(R Z2319 u47 47),(R Z5964 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3136 63),(R Z6904 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4348,(R Z7759 u44 44),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1495 u94 94),(R Z5114 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6198 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7051 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z693,Z4532,Z693,Z693⟩,⟨(R u104 Z1851 104),(R Z5509 u90 90),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u22 Z2757 22),Z6548,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3542,(R Z7193 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R (R (R Z7240 u30 30) u82 82) u94 94),(R u1 Z10 1)⟩,⟨(R u15 Z728 15),Z4628,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),(R Z5541 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6660,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z176,Z3829,(R Z7433 u92 92),Z176⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4820 u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2155,Z5741,Z2155,Z2155⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6824 u44 44) u92 92),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4080,(R Z7659 u92 92),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1298,Z4988,Z1298,Z1298⟩,⟨(R Z2373 u38 38),Z6050,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3200 u30 30),(R Z6966 u44 44),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4392 u90 90),Z7794,(R u79 Z557 79)⟩,⟨Z1659,(R Z5173 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2624 113),Z6288,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3351,(R Z7117 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7262 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z752 79),Z4692,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5571 u90 90) u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2886,Z6721,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z226 65),Z3869,Z7458,(R u65 Z226 65)⟩,⟨(R u22 Z1083 22),(R Z4861 u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2224,Z5788,Z2224,Z2224⟩,⟨Z3071,Z6846,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4144,(R (R Z7696 u30 30) u94 94),(R u1 Z426 1)⟩,⟨Z1382,(R Z5029 u106 106),Z1382,Z1382⟩,⟨(R u49 Z2514 49),(R Z6104 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3237 63),Z6995,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z609,(R Z4444 u106 106),(R Z7846 u44 44),Z609⟩,⟨(R Z1762 u106 106),(R Z5426 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2678,(R (R (R Z6450 u30 30) u92 92) u94 94),Z2678,Z2678⟩,⟨Z3418,Z7136,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R Z7295 u92 92),(R u65 Z65 65)⟩,⟨(R u79 Z785 79),Z4740,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2010 104),(R Z5610 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2929 49),(R Z6751 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z288 102),(R Z3946 u106 106),(R (R Z7585 u30 30) u94 94),(R u102 Z288 102)⟩,⟨Z1167,Z4908,Z1167,Z1167⟩,⟨(R Z2292 u106 106),Z5868,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3114,Z6880,Z3114,Z3114⟩⟩,⟨⟨Z477,(R Z4314 u90 90),(R (R Z7732 u30 30) u94 94),Z477⟩,⟨(R Z1415 u20 20),Z5094,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2534 113),Z6164,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z7033,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4502,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,Z5463,Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R (R (R Z6514 u30 30) u44 44) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,Z7170,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7361,(R u65 Z128 65)⟩,⟨(R Z888 u20 20),Z4766,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2104,Z5709,Z2104,Z2104⟩,⟨Z2978,Z6783,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),Z4012,(R (R (R (R Z7638 u30 30) u44 44) u92 92) u94 94),(R u79 Z343 79)⟩,⟨Z1257,Z4963,Z1257,Z1257⟩,⟨Z2342,(R (R Z5986 u30 30) u94 94),Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R Z6908 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4361,Z7763,Z512⟩,⟨Z1553,Z5125,Z1553,Z1553⟩,⟨(R u49 Z2551 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),Z7062,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4544,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 Z1855 104),(R Z5518 u90 90),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2774 u38 38),Z6558,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3559,(R (R Z7215 u82 82) u92 92),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R (R Z7245 u30 30) u82 82) u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z736 15),Z4644,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u102 Z1901 102),(R Z5546 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2849 127),(R Z6673 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z183 84),Z3847,(R (R Z7438 u30 30) u94 94),(R u84 Z183 84)⟩,⟨Z1023,Z4827,Z1023,Z1023⟩,⟨(R Z2159 u44 44),Z5750,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z6829 u30 30) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4100,(R Z7675 u92 92),(R u88 Z393 88)⟩,⟨Z1308,(R Z4995 u106 106),Z1308,Z1308⟩,⟨(R u102 Z2394 102),(R (R Z6060 u30 30) u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3209,(R (R Z6977 u44 44) u92 92),Z3209,Z3209⟩⟩,⟨⟨Z577,(R Z4404 u90 90),Z7812,Z577⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),Z6316,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3357,(R (R Z7122 u30 30) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R (R Z7278 u44 44) u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z757 79),Z4706,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1967 102),(R Z5579 u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6729,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,(R Z7481 u44 44),(R u65 Z237 65)⟩,⟨Z1141,Z4881,Z1141,Z1141⟩,⟨Z2236,Z5837,Z2236,Z2236⟩,⟨Z3086,Z6854,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),Z4158,(R (R Z7703 u30 30) u94 94),(R u65 Z441 65)⟩,⟨(R Z1392 u92 92),(R Z5039 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2518 49),(R Z6124 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7000,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z615 u92 92),Z4464,Z7850,(R Z615 u92 92)⟩,⟨Z1788,Z5432,Z1788,Z1788⟩,⟨Z2684,(R Z6472 u92 92),Z2684,Z2684⟩,⟨Z3436,Z7144,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R Z7302 u44 44),(R u1 Z89 1)⟩,⟨(R u79 Z790 79),Z4746,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5635 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6755 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3980,(R Z7592 u44 44),(R u15 Z302 15)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4914 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2300,Z5890,Z2300,Z2300⟩,⟨(R Z3121 u92 92),Z6886,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z482,Z4322,Z7740,Z482⟩,⟨Z1447,Z5100,Z1447,Z1447⟩,⟨(R u113 Z2538 113),(R Z6174 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),(R Z7038 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4512,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1828,Z5486,Z1828,Z1828⟩,⟨(R u113 Z2733 113),(R (R Z6526 u30 30) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3496,(R (R (R Z7177 u30 30) u82 82) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R Z7388 u44 44),Z141⟩,⟨(R Z938 u20 20),Z4802,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2131 u106 106),Z5715,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2986,Z6791,Z2986,Z2986⟩⟩,⟨⟨Z353,Z4032,(R (R (R Z7642 u30 30) u92 92) u94 94),Z353⟩,⟨Z1274,(R Z4968 u90 90),Z1274,Z1274⟩,⟨Z2347,Z5994,Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z6917,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4365,Z7767,(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5140,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6226 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,Z7080,Z3317,Z3317⟩⟩,⟨⟨Z708,Z4552,Z708,Z708⟩,⟨Z1859,(R Z5522 u90 90),Z1859,Z1859⟩,⟨(R u102 Z2793 102),Z6568,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3575,(R (R Z7222 u44 44) u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7251 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),(R Z4654 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5559 u90 90) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2859,Z6700,Z2859,Z2859⟩⟩,⟨⟨Z189,Z3858,(R (R Z7442 u30 30) u94 94),Z189⟩,⟨Z1064,Z4847,Z1064,Z1064⟩,⟨(R (R Z2210 u44 44) u47 47),Z5763,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3050 127),(R (R (R Z6834 u30 30) u44 44) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4118,(R Z7684 u92 92),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1344,Z5006,Z1344,Z1344⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6078,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3224,(R (R Z6982 u30 30) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R Z590 u44 44),(R Z4412 u90 90),(R Z7835 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5191,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2653,Z6346,Z2653,Z2653⟩,⟨Z3380,(R (R Z7126 u30 30) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R (R Z7283 u44 44) u82 82),(R u1 Z40 1)⟩,⟨(R u15 Z761 15),Z4728,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R Z5586 u90 90),Z1977,Z1977⟩,⟨(R u88 Z2900 88),Z6738,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z247,Z3882,(R (R (R Z7567 u30 30) u92 92) u94 94),Z247⟩,⟨(R Z1153 u24 24),(R Z4888 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R Z5844 u106 106),Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z6870,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R (R (R Z7724 u30 30) u44 44) u94 94),(R u65 Z450 65)⟩,⟨Z1398,Z5048,Z1398,Z1398⟩,⟨(R u113 Z2526 113),Z6130,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),Z7008,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4472,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1798,Z5452,Z1798,Z1798⟩,⟨(R u84 Z2691 84),(R Z6492 u92 92),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3455,Z7160,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R (R Z7338 u44 44) u92 92),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4753,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5653,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6761 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3996 u90 90),(R Z7618 u44 44),(R u15 Z315 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4919,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2312,(R Z5934 u44 44),Z2312,Z2312⟩,⟨(R u63 Z3125 63),(R Z6896 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z486,Z4332,(R Z7754 u44 44),Z486⟩,⟨Z1490,(R Z5105 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2543 49),(R (R (R Z6190 u30 30) u82 82) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R Z7043 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z680,Z4516,Z680,Z680⟩,⟨Z1846,(R Z5493 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2744 113),Z6536,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3506,(R Z7189 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3773,(R (R Z7412 u30 30) u94 94),(R Z162 u20 20)⟩,⟨(R u84 Z949 84),Z4811,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2141,Z5730,Z2141,Z2141⟩,⟨Z2990,Z6809,Z2990,Z2990⟩⟩,⟨⟨(R Z375 u40 40),Z4048,(R Z7648 u92 92),(R Z375 u40 40)⟩,⟨(R Z1285 u90 90),(R Z4974 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u48 Z2352 48),(R Z6012 u44 44),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3166 127),(R (R Z6935 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4372 u90 90),Z7783,(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5146,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,(R Z6248 u92 92),Z2594,Z2594⟩,⟨Z3321,Z7101,Z3321,Z3321⟩⟩,⟨⟨(R Z718 u94 94),Z4568,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 Z1863 104),(R Z5531 u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2808 63),Z6590,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3586,(R (R Z7228 u82 82) u92 92),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3596,(R (R Z7237 u82 82) u92 92),(R u1 Z6 1)⟩,⟨(R Z723 u94 94),Z4584,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1887,(R Z5537 u90 90),Z1887,Z1887⟩,⟨(R u63 Z2821 63),Z6628,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z167 u20 20),Z3823,(R Z7424 u92 92),(R Z167 u20 20)⟩,⟨Z961,(R Z4816 u90 90),Z961,Z961⟩,⟨Z2146,(R Z5736 u106 106),Z2146,Z2146⟩,⟨(R Z3013 u90 90),(R Z6819 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u88 Z382 88),Z4072,(R (R Z7655 u44 44) u92 92),(R u88 Z382 88)⟩,⟨Z1292,Z4981,Z1292,Z1292⟩,⟨(R u48 Z2361 48),(R Z6036 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3194,Z6945,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),(R Z4379 u90 90),Z7791,(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),Z5155,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2621 113),Z6264,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,(R Z7112 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7256 u82 82),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),Z4676,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1960 102),(R (R Z5567 u90 90) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6714 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3864,Z7451,(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),Z4854,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2218,Z5781,Z2218,Z2218⟩,⟨(R u127 Z3062 127),Z6842,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4136 u90 90),(R (R Z7693 u30 30) u94 94),(R u1 Z421 1)⟩,⟨Z1366,(R Z5014 u106 106),Z1366,Z1366⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6094,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R Z3229 u94 94),(R (R Z6990 u30 30) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z602,Z4428,(R Z7843 u44 44),Z602⟩,⟨Z1736,(R Z5421 u90 90),Z1736,Z1736⟩,⟨(R Z2670 u20 20),Z6416,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3399,(R Z7132 u44 44),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R Z7290 u82 82),(R u1 Z45 1)⟩,⟨(R u15 Z766 15),(R Z4737 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2006 104),Z5605,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,Z6745,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z277 102),(R Z3918 u90 90),(R Z7576 u92 92),(R u102 Z277 102)⟩,⟨(R u88 Z1159 88),Z4903,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5852 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3108,(R Z6877 u44 44),Z3108,Z3108⟩⟩,⟨⟨Z471,Z4184,(R (R Z7729 u30 30) u94 94),Z471⟩,⟨Z1407,(R Z5088 u90 90),Z1407,Z1407⟩,⟨(R u113 Z2531 113),Z6148,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R Z7028 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4488 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1813,Z5458,Z1813,Z1813⟩,⟨(R u49 Z2707 49),(R (R Z6504 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R Z7166 u44 44),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R (R Z7352 u30 30) u94 94),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4761 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2086,(R Z5690 u106 106),Z2086,Z2086⟩,⟨Z2969,(R Z6774 u44 44),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z335 79),Z4006,(R (R (R Z7634 u30 30) u92 92) u94 94),(R u79 Z335 79)⟩,⟨Z1236,Z4956,Z1236,Z1236⟩,⟨Z2327,Z5968,Z2327,Z2327⟩,⟨(R u63 Z3138 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4352,(R Z7760 u44 44),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1496 u94 94),Z5116,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6200 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),(R Z7052 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4534,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1852,(R Z5510 u90 90),Z1852,Z1852⟩,⟨(R u22 Z2766 22),(R Z6552 u44 44),(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3543,(R (R Z7197 u44 44) u82 82),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R (R (R Z7242 u30 30) u82 82) u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z731 15),Z4632,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1897,(R Z5543 u90 90),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6668,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z177 84),Z3830,(R (R Z7434 u30 30) u94 94),(R u84 Z177 84)⟩,⟨(R u84 Z1006 84),(R Z4823 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2156,Z5742,Z2156,Z2156⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6825 u92 92),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z390,Z4084,(R Z7663 u92 92),Z390⟩,⟨Z1302,Z4989,Z1302,Z1302⟩,⟨(R u102 Z2382 102),(R Z6054 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3201 u30 30),(R (R (R Z6971 u30 30) u92 92) u94 94),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z562,(R (R Z4396 u90 90) u106 106),Z7795,Z562⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6292,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3352,(R (R Z7118 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3654,(R Z7263 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z753 79),Z4698,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5572 u90 90),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 Z2888 104),Z6722,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,Z7459,(R u65 Z227 65)⟩,⟨(R u22 Z1086 22),Z4865,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2229,(R Z5818 u106 106),Z2229,Z2229⟩,⟨Z3073,Z6847,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z434 65),Z4146,(R (R (R Z7700 u30 30) u44 44) u94 94),(R u65 Z434 65)⟩,⟨(R Z1388 u92 92),Z5034,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2515 49),Z6108,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),(R Z6996 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4448,(R Z7847 u44 44),(R Z612 u92 92)⟩,⟨Z1765,(R Z5428 u90 90),Z1765,Z1765⟩,⟨Z2681,(R (R (R Z6452 u30 30) u92 92) u94 94),Z2681,Z2681⟩,⟨Z3420,Z7141,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R (R Z7296 u30 30) u94 94),(R u65 Z66 65)⟩,⟨(R u79 Z786 79),Z4741,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,Z5614,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3954,(R (R Z7586 u30 30) u94 94),(R u102 Z291 102)⟩,⟨Z1168,Z4910,Z1168,Z1168⟩,⟨(R Z2293 u112 112),Z5872,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3118,Z6881,Z3118,Z3118⟩⟩,⟨⟨Z478,(R Z4316 u90 90),(R Z7736 u44 44),Z478⟩,⟨(R Z1416 u20 20),(R Z5095 u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2535 113),Z6166,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),Z7034,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4504,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1818,(R Z5466 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2727 113),(R (R Z6518 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,Z7171,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z7365 u44 44),(R u65 Z129 65)⟩,⟨Z917,Z4767,Z917,Z917⟩,⟨Z2107,(R Z5710 u106 106),Z2107,Z2107⟩,⟨Z2979,Z6784,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z344 79),Z4020,(R (R (R Z7639 u30 30) u92 92) u94 94),(R u79 Z344 79)⟩,⟨Z1259,Z4964,Z1259,Z1259⟩,⟨Z2343,(R (R Z5988 u30 30) u94 94),Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4362,Z7764,(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5128,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2568 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3297 127),Z7067,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z702,Z4546,Z702,Z702⟩,⟨(R u104 Z1856 104),(R Z5519 u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2781,Z6562,Z2781,Z2781⟩,⟨Z3560,(R (R (R Z7216 u30 30) u82 82) u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R (R (R Z7246 u30 30) u82 82) u94 94),(R u65 Z20 65)⟩,⟨(R (R u15 Z741 15) u47 47),Z4648,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1905 102),(R Z5548 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2850 127),(R Z6676 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u84 Z184 84),Z3848,(R (R (R Z7439 u30 30) u44 44) u94 94),(R u84 Z184 84)⟩,⟨(R u22 Z1025 22),Z4835,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2162 u44 44),Z5751,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z6830 u30 30) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4104,(R Z7677 u92 92),(R u104 Z394 104)⟩,⟨(R Z1314 u30 30),Z5002,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6062,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3214,(R Z6978 u92 92),Z3214,Z3214⟩⟩,⟨⟨Z579,(R Z4409 u90 90),Z7813,Z579⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5185,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z6338,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3359,(R (R (R Z7123 u30 30) u44 44) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R Z7279 u82 82),(R u1 Z37 1)⟩,⟨Z758,Z4708,Z758,Z758⟩,⟨(R u102 Z1968 102),(R Z5580 u90 90),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u104 Z2897 104),Z6730,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,Z7485,(R u65 Z238 65)⟩,⟨Z1142,(R Z4884 u106 106),Z1142,Z1142⟩,⟨Z2237,(R Z5838 u106 106),Z2237,Z2237⟩,⟨(R Z3092 u44 44),Z6855,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4160,(R (R Z7710 u30 30) u94 94),(R u65 Z446 65)⟩,⟨Z1393,(R Z5040 u106 106),Z1393,Z1393⟩,⟨(R u49 Z2520 49),(R (R Z6125 u30 30) u94 94),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3248 127),(R Z7004 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z616 u92 92),Z4466,Z7851,(R Z616 u92 92)⟩,⟨Z1789,Z5441,Z1789,Z1789⟩,⟨(R u84 Z2688 84),(R (R Z6474 u44 44) u92 92),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3437,Z7151,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3721,Z7305,(R u1 Z90 1)⟩,⟨(R u79 Z792 79),Z4748,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2062 104),(R Z5636 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2947 113),(R Z6758 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3990,Z7594,(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4915,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2302,Z5918,Z2302,Z2302⟩,⟨(R Z3122 u92 92),(R (R Z6890 u30 30) u94 94),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z483,Z4324,(R Z7743 u44 44),Z483⟩,⟨(R Z1468 u30 30),Z5101,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2540 113),(R Z6176 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3266 63),(R Z7040 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4513,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1834,(R Z5488 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2738 113),(R (R Z6528 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3498,(R Z7179 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3765,(R Z7389 u44 44),Z146⟩,⟨(R Z940 u20 20),Z4803,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2133 u106 106),Z5716,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2987,(R Z6806 u92 92),Z2987,Z2987⟩⟩,⟨⟨Z354,Z4038,(R Z7643 u92 92),Z354⟩,⟨Z1280,(R Z4969 u90 90),Z1280,Z1280⟩,⟨Z2348,Z5996,Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R (R Z6921 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4366,Z7768,(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5141 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6228 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3318,(R Z7095 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z710,Z4558,Z710,Z710⟩,⟨Z1860,(R (R Z5525 u90 90) u106 106),Z1860,Z1860⟩,⟨(R u102 Z2796 102),Z6572,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3577,(R Z7224 u82 82),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R (R Z7252 u44 44) u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R Z4656 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5561 u90 90),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2860,Z6702,Z2860,Z2860⟩⟩,⟨⟨Z194,Z3860,(R (R Z7443 u30 30) u94 94),Z194⟩,⟨Z1069,Z4849,Z1069,Z1069⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5769 u106 106),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3051 127),(R (R Z6835 u30 30) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4120,(R Z7687 u92 92),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1350,Z5007,Z1350,Z1350⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z6080,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R Z3225 u94 94),(R (R Z6986 u30 30) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4418 u90 90),(R Z7836 u44 44),(R Z591 u44 44)⟩,⟨Z1712,Z5192,Z1712,Z1712⟩,⟨Z2655,(R (R Z6406 u30 30) u94 94),Z2655,Z2655⟩,⟨Z3392,(R (R Z7127 u30 30) u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R (R Z7284 u44 44) u82 82),(R u1 Z41 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4730,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1989,Z5598,Z1989,Z1989⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6739,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u22 Z250 22),Z3885,(R Z7568 u92 92),(R u22 Z250 22)⟩,⟨(R Z1154 u24 24),Z4896,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2276,(R Z5845 u106 106),Z2276,Z2276⟩,⟨(R Z3097 u44 44),Z6873,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4170,(R (R (R Z7725 u30 30) u44 44) u94 94),(R u65 Z452 65)⟩,⟨Z1400,Z5050,Z1400,Z1400⟩,⟨(R u113 Z2527 113),Z6132,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R Z7011 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4476,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1800,Z5453,Z1800,Z1800⟩,⟨(R u84 Z2693 84),(R (R Z6494 u30 30) u94 94),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3456,Z7162,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R (R (R Z7348 u30 30) u44 44) u94 94),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4754 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5655,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6762 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3998,Z7622,(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4920,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2313,Z5954,Z2313,Z2313⟩,⟨(R u63 Z3126 63),Z6899,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z496,Z4340,Z7755,Z496⟩,⟨Z1491,(R (R Z5108 u90 90) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2544 49),(R (R (R Z6192 u30 30) u82 82) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7047 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z686,Z4522,Z686,Z686⟩,⟨Z1847,Z5506,Z1847,Z1847⟩,⟨(R u113 Z2745 113),Z6538,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3536,(R (R Z7190 u82 82) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z163,Z3793,Z7413,Z163⟩,⟨(R u84 Z950 84),Z4812,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2142,Z5731,Z2142,Z2142⟩,⟨Z2991,(R Z6813 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4052,(R Z7649 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),(R Z4976 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2354,Z6028,Z2354,Z2354⟩,⟨Z3175,Z6936,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z543 79),(R Z4374 u90 90),(R Z7787 u44 44),(R u79 Z543 79)⟩,⟨Z1606,Z5147,Z1606,Z1606⟩,⟨(R u49 Z2596 49),(R (R Z6250 u30 30) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3323,(R Z7102 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z719,Z4572,Z719,Z719⟩,⟨Z1864,(R Z5532 u90 90),Z1864,Z1864⟩,⟨(R u63 Z2811 63),Z6596,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3589,(R (R Z7229 u82 82) u92 92),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35223 ok35223)
