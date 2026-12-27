import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s28709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 1044909887320358920) (lf 57349)) (node (lf 31338833174565) (lf 14227767331) (lf 882803388063301680) (lf 31338833174565)) (node (lf 11953940565911115702338) (lf 138548935098396) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315693605) (lf 1080980466318344268) (lf 7315693605) (lf 7315693605))) (node (node (lf 92368641532038) (lf 3391835) (lf 134148203610124) (lf 92368641532038)) (node (lf 131403384971407) (lf 1080943082922508304) (lf 1098979471933669432) (lf 131403384971407)) (node (lf 114912858300615) (lf 8855364989270316662824) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194347) (lf 1099000913752653832) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004497941) (lf 107212048007184) (lf 9002812830075578630164) (lf 29139004497941)) (node (lf 1499191) (lf 85765396856856) (lf 1499191) (lf 1499191)) (node (lf 64327672045589) (lf 954863182198259764) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 127558314950692) (lf 8121147479) (lf 8121147479))) (node (node (lf 990879889489084564) (lf 981891932425502760) (lf 1044936275599491108) (lf 990879889489084564)) (node (lf 7010609527555859234970) (lf 786456) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 12885524544) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104597278908) (lf 1044943978019749958) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1335431) (lf 3391797) (lf 9002857859474782650376) (lf 1335431)) (node (lf 57728186064937) (lf 131954482479180) (lf 882808885621522480) (lf 57728186064937)) (node (lf 12027736546106338197510) (lf 1116978477548699676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577798375) (lf 1080977167783559246) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000833945388945089052676) (lf 3309923) (lf 1098986069003108364) (lf 81000833945388945089052676)) (node (lf 3288670225) (lf 8855193839290336739344) (lf 8117477227315245695044) (lf 3288670225)) (node (lf 53331750412305) (lf 9298275998224501112872) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991998988336) (lf 122609103093772) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1237015) (lf 13086654488) (lf 990873289130475540) (lf 1237015)) (node (lf 9076653869361651925142) (lf 92364077334552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 16107044916) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131113) (lf 891817740988891178) (lf 8121131113) (lf 8121131113))) (node (node (lf 1564827) (lf 105564055535668) (lf 1044949469739221028) (lf 1564827)) (node (lf 68723839311925) (lf 963886874261880856) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718491165) (lf 9150539929242110165056) (lf 68725718491165) (lf 68725718491165)) (node (lf 1126035162746568894) (lf 127556167499880) (lf 1126035162746568894) (lf 1126035162746568894)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 97859890610188) (lf 4630683653)) (node (lf 129205167055019) (lf 1080981569252753494) (lf 1098989367538040880) (lf 129205167055019)) (node (lf 120410416439435) (lf 100066832859176) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789404841) (lf 1135043453861691488) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1187857) (lf 3309941) (lf 81367081975828) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 79171280076816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102157552558725185994768402) (lf 8855301942174068244526) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 882810540257738772) (lf 16443662547) (lf 16443662547))) (node (node (lf 84626873552489231146975240) (lf 119859854393368) (lf 846770192460890148) (lf 84626873552489231146975240)) (node (lf 66524816023605) (lf 105557411659800) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120885273) (lf 131948912312372) (lf 8120885273) (lf 8120885273)) (node (lf 8389615731) (lf 12818677808) (lf 8389615731) (lf 8389615731))) (node (node (lf 4362346513) (lf 963877534855512118) (lf 6936804525309719674918) (lf 4362346513)) (node (lf 138551150198940) (lf 1117024657037197336) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 786508) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 1098953083653816328) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 93461709930508) (lf 13355835527)) (node (lf 7315218445) (lf 1135043456478969976) (lf 7453331380370105925682) (lf 7315218445)) (node (lf 59928820162629) (lf 9150449844055423057960) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 105012487651336) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3441023) (lf 828743699055116308) (lf 1204243)) (node (lf 29140480991253) (lf 131951059927056) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 8855364992568851546158) (lf 1744981) (lf 1744981)) (node (lf 112434676543674628493180980) (lf 122607492284452) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1286173) (lf 927831143905607708) (lf 7248150564) (lf 1286173)) (node (lf 1116998273120780456) (lf 12482723864) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 104576584825608357357895706) (lf 954863183003811894) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 1098983324385181746) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 30239724216359) (lf 1080966176089964602) (lf 7674647268860702900266) (lf 30239724216359)) (node (lf 96718788228421268019740704) (lf 85768349843484) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990887) (lf 131955757547606) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 936823494652755976) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 7748434226463977652232) (lf 155655)) (node (lf 26940786663433) (lf 786467) (lf 990889780730806320) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 85768350040092) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 117654187327564) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033271307) (lf 3539291) (lf 1098976173398310924) (lf 5033271307)) (node (lf 1071961176664260750) (lf 702640710196887568) (lf 8117459208518689669180) (lf 1071961176664260750)) (node (lf 131405532717255) (lf 9298113868637915480104) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 122606686879756) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980732527781374738436) (lf 981891930814890000) (lf 846758101054357524) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 954848888546885656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330785941) (lf 954865381221548084) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130791) (lf 134155384815652) (lf 16712130791) (lf 16712130791))) (node (node (lf 270363) (lf 1080971124227833896) (lf 990895278289027108) (lf 270363)) (node (lf 9224227823600260169882) (lf 113254932774936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 131954281152576) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007727) (lf 1099000917913403462) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335443) (lf 3424567) (lf 1098953083654602760) (lf 1335443)) (node (lf 128105521160359) (lf 113260637192270) (lf 909834881834975280) (lf 128105521160359)) (node (lf 1035945575865442498) (lf 783718699239850024) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 963886874932985940) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301723147) (lf 3260777) (lf 990902974870536204) (lf 5301723147)) (node (lf 7583703057) (lf 7084333429808762830864) (lf 945863681135755332) (lf 7583703057)) (node (lf 62127843418129) (lf 1080959575597154350) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507124957392) (lf 12818677772) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282159251) (lf 102265520603160) (lf 1098959680724369428) (lf 12282159251)) (node (lf 35737953558581) (lf 1080956277062172696) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 117653516156980) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032761) (lf 93465736896554) (lf 8121032761) (lf 8121032761))) (node (node (lf 1826967) (lf 116561319460916) (lf 1098993765584617508) (lf 1826967)) (node (lf 4094074909) (lf 1117009263874179096) (lf 4094074909) (lf 4094074909)) (node (lf 139103053717661) (lf 9150548936441364922432) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067521) (lf 134155384815724) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 108856349065228) (lf 13221666949)) (node (lf 1053944579064422562) (lf 1117012567442522202) (lf 990907372917112880) (lf 1053944579064422562)) (node (lf 1053955576127045770) (lf 8855256902879259574312) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136904835899561) (lf 14965792816) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 44533509398541) (lf 3449251) (lf 891794094777729044) (lf 44533509398541)) (node (lf 837769598262853778) (lf 9150404794865009737744) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 133605092925651) (lf 116559910174766) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 1004413777510744084) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959644179) (lf 131954482479128) (lf 93465736462372) (lf 3959644179)) (node (lf 35737953443865) (lf 117653515960344) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120967193) (lf 864791189114060854) (lf 8120967193) (lf 8120967193)) (node (lf 8255332443) (lf 860288695843356722) (lf 8255332443) (lf 8255332443))) (node (node (lf 12953329821) (lf 1080963977066709046) (lf 8560136018197622521894) (lf 12953329821)) (node (lf 516151) (lf 756690505747988508) (lf 516151) (lf 516151)) (node (lf 106390194929471084095471648) (lf 116562057658446) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3350935) (lf 6789068426640514777096) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3457359) (lf 936842186350477324) (lf 1122313)) (node (lf 4094042125) (lf 783705503086870544) (lf 8117459203021131530290) (lf 4094042125)) (node (lf 59928820162573) (lf 117659019165736) (lf 59928820162573) (lf 59928820162573)) (node (lf 1126030764498567338) (lf 1004403881100640264) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5570453523) (lf 107212047581200) (lf 936830091722620948) (lf 5570453523)) (node (lf 33538930286613) (lf 927820694518611984) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995625029) (lf 963865984212058158) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 122608163455012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127537679366701088780) (lf 1116999920441557020) (lf 891810587452260388) (lf 85837127537679366701088780)) (node (lf 32439015923739) (lf 105558217064472) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 9150666024534118629430) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 1004418177973239864) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100617059377319) (lf 1135009371618508858) (lf 7305739408983605051434) (lf 100617059377319)) (node (lf 106115624304800) (lf 102265050841116) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925315) (lf 136354072559706) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 747672308155727880) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 6936804508817045258248) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 16643981347) (lf 846777889042399280) (lf 57727112241161)) (node (lf 125357547602052) (lf 954848889352650780) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 1135026961187029068) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3440993) (lf 882808885621522444) (lf 13624500363)) (node (lf 4362477615) (lf 8855139796094808195088) (lf 8560226102284798001212) (lf 4362477615)) (node (lf 8781650092566125297806) (lf 9298122875837170237480) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040714415) (lf 122607492284428) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980840616371656237060) (lf 1080971122617221136) (lf 8117450179329202356244) (lf 83418980840616371656237060)) (node (lf 101717107957911) (lf 1080949679992307736) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 105559559241780) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 1004411579695415334) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572614215221262) (lf 1135014319756378152) (lf 909834881834975268) (lf 86441664369572614215221262)) (node (lf 4094124085) (lf 6443073560) (lf 4094124085) (lf 4094124085)) (node (lf 68725987057749) (lf 954868679756578880) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056415) (lf 1004418179583852624) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3391803) (lf 891794094777597964) (lf 872488965)) (node (lf 127555698237606) (lf 1117005970372755534) (lf 107759387836464) (lf 127555698237606)) (node (lf 8486466157489704943750) (lf 819747494782468136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 1117009263874277460) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3375473) (lf 114356457701388) (lf 9731956871)) (node (lf 91882494649641645491159056) (lf 9150368766067990708240) (lf 936859780415881290) (lf 91882494649641645491159056)) (node (lf 16107839694) (lf 9150404811357684154414) (lf 16107839694) (lf 16107839694)) (node (lf 16175136976) (lf 122605478903828) (lf 16175136976) (lf 16175136976))) (node (node (lf 14429905047) (lf 1335320) (lf 846767993437601828) (lf 14429905047)) (node (lf 35737953558569) (lf 11677319192) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951382) (lf 138546787221556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775456441) (lf 105015708942384) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1318945) (lf 131952334995508) (lf 134148204101668) (lf 1318945)) (node (lf 106115557187741) (lf 1080981565829988376) (lf 106115557187741) (lf 106115557187741)) (node (lf 138553297944732) (lf 1116998268757999680) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969249) (lf 74770012012552) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 120952453365772) (lf 4764852231)) (node (lf 3288686629) (lf 131954482479200) (lf 1098999263142838320) (lf 3288686629)) (node (lf 44535388921869) (lf 837761896110571560) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080992019110461608) (lf 105012487356424) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 82209907429036952849072136) (lf 3391869) (lf 81371108507668) (lf 82209907429036952849072136)) (node (lf 8929061901273685835922) (lf 7896071233846752313360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410953375891) (lf 131953073193006) (lf 120410953375891) (lf 120410953375891)) (node (lf 2007157) (lf 122605479493652) (lf 2007157) (lf 2007157))) (node (node (lf 12550643867) (lf 878294296783290396) (lf 103358119936036) (lf 12550643867)) (node (lf 106115288719529) (lf 864791188308672536) (lf 106115288719529) (lf 106115288719529)) (node (lf 1549304248956256280) (lf 116560447045686) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980599019) (lf 891817741525762098) (lf 16980599019) (lf 16980599019))) (node (node (lf 352291) (lf 1135014320695902262) (lf 1044926380263669798) (lf 352291)) (node (lf 1564855) (lf 783712102170083356) (lf 1564855) (lf 1564855)) (node (lf 942115) (lf 117661971955796) (lf 942115) (lf 942115)) (node (lf 3293449) (lf 747672307484622856) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740061023700435124228) (lf 3162451) (lf 101158828245004) (lf 9740061023700435124228)) (node (lf 7315365925) (lf 864770297587499024) (lf 8117504239017405317170) (lf 7315365925)) (node (lf 59929625468941) (lf 138549740404776) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 891817738707189768) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 89619861766160) (lf 81371108605972) (lf 14161191059)) (node (lf 64325255864341) (lf 981863890047156240) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 1080959575597514798) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 122608834625572) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 85837127663781805736230924) (lf 107213658423336) (lf 990889780730806308) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665754) (lf 105559559241752) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 12483035194) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 1004411581171810364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 127005875364007) (lf 107215269396544) (lf 891806191956049962) (lf 127005875364007)) (node (lf 581699) (lf 8855301932278463594524) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 136355548954736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 8560036922513145774088) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 9002839845076273135624) (lf 1335429)) (node (lf 31338833158153) (lf 16913031292) (lf 990893079265738800) (lf 31338833158153)) (node (lf 47834057990151) (lf 963856088607408156) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449927751) (lf 1117024657037197388) (lf 7449927751) (lf 7449927751))) (node (node (lf 1946296333) (lf 3539297) (lf 909834881834975244) (lf 1946296333)) (node (lf 62125695688745) (lf 92368640737296) (lf 9003002003250161090620) (lf 62125695688745)) (node (lf 53331750412365) (lf 1116985074618466344) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695729) (lf 122608700391436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954848892909928580) (lf 107212852920344) (lf 8117477200926966628372) (lf 954848892909928580)) (node (lf 100617327796375) (lf 92362466721816) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 622644) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150697582724241866934) (lf 105014769352746) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564833) (lf 107214061436974) (lf 108858899480612) (lf 1564833)) (node (lf 8389107771) (lf 963883575726948376) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057693) (lf 1135012667535753280) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023615) (lf 1098993770618060882) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1098959680723648524) (lf 1409392645)) (node (lf 1400875) (lf 116561319559252) (lf 936859778536783920) (lf 1400875)) (node (lf 58829979639883) (lf 981877083783725096) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751488355205487820840) (lf 9150666042126304673878) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892706443) (lf 3506545) (lf 127550597431308) (lf 13892706443)) (node (lf 63225878470707) (lf 9664102416) (lf 63225878470707) (lf 63225878470707)) (node (lf 131955422773392) (lf 105564793733166) (lf 131955422773392) (lf 131955422773392)) (node (lf 8255332435) (lf 860285395295158292) (lf 8255332435) (lf 8255332435))) (node (node (lf 1677893641) (lf 113262784528408) (lf 91266713174052) (lf 1677893641)) (node (lf 66524279136297) (lf 95663954444312) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120885333) (lf 1080980466318344244) (lf 8120885333) (lf 8120885333)) (node (lf 136905708437688) (lf 122609640030256) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6509830173) (lf 864791194952532022) (lf 891803990382477350) (lf 6509830173)) (node (lf 105565801365660) (lf 1135026961187029016) (lf 105565801365660) (lf 105565801365660)) (node (lf 794719) (lf 13825065036) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 909801896485683208) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 91262686642188) (lf 10134560903)) (node (lf 2885984269) (lf 138551552344160) (lf 6936804531906789441586) (lf 2885984269)) (node (lf 59929625469003) (lf 864783492532666408) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 105012487553032) (lf 1925227) (lf 1925227))) (node (node (lf 114358941237384) (lf 3539325) (lf 7305676346494193844244) (lf 114358941237384)) (node (lf 64325255864371) (lf 9298023783451228373008) (lf 64325255864371) (lf 64325255864371)) (node (lf 8043744303020015894674) (lf 95663954690094) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329169461) (lf 105014769303588) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12550627467) (lf 837759151358033948) (lf 114354578391076) (lf 12550627467)) (node (lf 105565532897448) (lf 100062001020952) (lf 105565532897448) (lf 105565532897448)) (node (lf 51133398212635) (lf 963870381587398710) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 1004418177570586674) (lf 16846315707) (lf 16846315707))) (node (node (lf 1466531) (lf 927848738104918074) (lf 936842186350526506) (lf 1466531)) (node (lf 96716463925156082222497824) (lf 864776894657495068) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990885) (lf 136353669906516) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 828737101985251336) (lf 3490065) (lf 3490065)))) (node (node (node (lf 756683911430455428) (lf 3293523) (lf 114354578391052) (lf 756683911430455428)) (node (lf 25841409253391) (lf 954842291477086224) (lf 9003001997752602951730) (lf 25841409253391)) (node (lf 61028331806791) (lf 1080956277062467624) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 1044940126038065160) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 878304191582781456) (lf 7453286327881157722132) (lf 14161240211)) (node (lf 64324987297813) (lf 9150666003643397701648) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704818709) (lf 9298239972726016966702) (lf 5704818709) (lf 5704818709)) (node (lf 1117027414004498644) (lf 122609640030244) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 103914654638229) (lf 878304193193394216) (lf 846777889042399268) (lf 103914654638229)) (node (lf 103916399583387) (lf 13825064984) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 102261024456762) (lf 1810525) (lf 1810525)) (node (lf 139105000128732) (lf 1044942878508122180) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 8486322021408760414342) (lf 622627) (lf 9002956957358282653738) (lf 8486322021408760414342)) (node (lf 1630403) (lf 117658213859356) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1117005965339246668) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 765686710691774472) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 74774038839304) (lf 155653)) (node (lf 22542605918217) (lf 14228676692) (lf 909824986230177840) (lf 22542605918217)) (node (lf 11953868503918561476612) (lf 954848888547278876) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564549) (lf 1117009263874179148) (lf 7852564549) (lf 7852564549))) (node (node (lf 92368641532036) (lf 3440987) (lf 882803388063301644) (lf 92368641532036)) (node (lf 131403384938639) (lf 1116971880478343184) (lf 7453367414664683094076) (lf 131403384938639)) (node (lf 131405666967755) (lf 9150512894450206359592) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194343) (lf 105013292728332) (lf 16175194343) (lf 16175194343))) (node (node (lf 46731190542357) (lf 927831143100301328) (lf 6936804515414115024916) (lf 46731190542357)) (node (lf 31339772796967) (lf 864776894657298456) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 100062001020980) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 12818677796) (lf 8121147447) (lf 8121147447))) (node (node (lf 990895282853224602) (lf 92369916264488) (lf 101162317971492) (lf 990895282853224602)) (node (lf 9224227824150620029098) (lf 16107044888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294605) (lf 116561118134336) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056891) (lf 108864469827654) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597575) (lf 3424565) (lf 882780301003620360) (lf 1597575)) (node (lf 57727649128457) (lf 136352529055820) (lf 936852081955274800) (lf 57727649128457)) (node (lf 12027736550504384708614) (lf 783718697629237288) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 1117005965339394126) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3342691) (lf 108858899480588) (lf 1171471)) (node (lf 7583703081) (lf 9150341744470226436112) (lf 909834884116725828) (lf 7583703081)) (node (lf 62127843434513) (lf 11677368366) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991730552880) (lf 122609640030220) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3691192343) (lf 100066497314840) (lf 9003001981259928535060) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 954855485616750616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 16643981364) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 909832139498405930) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1826971) (lf 1597492) (lf 114356457701412) (lf 1826971)) (node (lf 4362575901) (lf 981901273039798296) (lf 4362575901) (lf 4362575901)) (node (lf 139103053766869) (lf 9298113881832055013440) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 127558314983528) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 101158828146700) (lf 4630814725)) (node (lf 129204361715851) (lf 1135024766928781398) (lf 1044949469739221040) (lf 129204361715851)) (node (lf 129206509461643) (lf 819747496258879528) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835915945) (lf 122604673818632) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 26939175854093) (lf 3342709) (lf 801722100888141844) (lf 26939175854093)) (node (lf 102816619585683) (lf 1080943082922737680) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438002440724053245970) (lf 9150449847353957941294) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1004410478975811604) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269787) (lf 10939531288) (lf 891806189405683748) (lf 1269787)) (node (lf 31339638497305) (lf 426008) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120967253) (lf 138546787385396) (lf 8120967253) (lf 8120967253)) (node (lf 8389615723) (lf 14966161456) (lf 8389615723) (lf 8389615723))) (node (node (lf 6509830161) (lf 981891933365026870) (lf 7674674288259443916838) (lf 6509830161)) (node (lf 138551351550108) (lf 1135039055815114776) (lf 138551351550108) (lf 138551351550108)) (node (lf 1827031) (lf 16107044940) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 666607514057605128) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 801734195516096524) (lf 11208417415)) (node (lf 4094042149) (lf 1135043458626453624) (lf 8117414167024857743410) (lf 4094042149)) (node (lf 44535388872717) (lf 11274911784) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250187) (lf 860285394489851912) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 3506559) (lf 846758097833033748) (lf 3422724115)) (node (lf 64324987412517) (lf 136349106503696) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704933445) (lf 9150512897748741242926) (lf 5704933445) (lf 5704933445)) (node (lf 112434676557187076642734132) (lf 105015708942372) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 33537050976269) (lf 963877533110681628) (lf 134148203610148) (lf 33537050976269)) (node (lf 136352328261800) (lf 102259682131992) (lf 136352328261800) (lf 136352328261800)) (node (lf 104576584825607806998102042) (lf 9150539923744552026166) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 1099000916571226162) (lf 2072701) (lf 2072701))) (node (node (lf 56628540137479) (lf 1080971125435793466) (lf 8117369126630537445418) (lf 56628540137479)) (node (lf 106115557171361) (lf 1080949679992504348) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892547) (lf 136353804124246) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 1044909887320260616) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 286727) (lf 3211559) (lf 8117369107938839773192) (lf 286727)) (node (lf 57727649128487) (lf 1335392) (lf 1044932977064558640) (lf 57727649128487)) (node (lf 125908377182341) (lf 1116978477548535836) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241477) (lf 1117010363385823308) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033517067) (lf 3318163) (lf 891813885987192844) (lf 5033517067)) (node (lf 1071961176664227982) (lf 7084252365015470014480) (lf 891816087560699964) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 8043744278822639026216) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 105014769303564) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840616371656237074) (lf 89619862126608) (lf 9002857866071852417044) (lf 83418980840616371656237074)) (node (lf 93696104730989123407757334) (lf 963856087935844376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319301) (lf 12885426228) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130775) (lf 105014500917286) (lf 16712130775) (lf 16712130775))) (node (node (lf 270351) (lf 1116985077504344104) (lf 1044938474622779428) (lf 270351)) (node (lf 1548349) (lf 116553870311448) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 136352327729216) (lf 51133398229021) (lf 51133398229021)) (node (lf 115457138689183988937637950) (lf 111063493083210) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597587) (lf 3506487) (lf 81366276538380) (lf 1597587)) (node (lf 128104447402121) (lf 113262784675918) (lf 936856480001851440) (lf 128104447402121)) (node (lf 963883583311200390) (lf 783718700582027304) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 8855401042256591503444) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723143) (lf 3309929) (lf 111057922768908) (lf 5301723143)) (node (lf 62126769446953) (lf 95667175669776) (lf 9002956971651933814852) (lf 62126769446953)) (node (lf 62128917192721) (lf 100067235512366) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175186152) (lf 14966161420) (lf 16175186152) (lf 16175186152))) (node (node (lf 14429642899) (lf 102259078152216) (lf 765703198936973348) (lf 14429642899)) (node (lf 31339772813353) (lf 1116985074618007576) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 119852807847988) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 1098983323848310826) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1564815) (lf 117660831105076) (lf 120953527566372) (lf 1564815)) (node (lf 8389107765) (lf 1135023662652096536) (lf 8389107765) (lf 8389107765)) (node (lf 138553297944788) (lf 981890278326222912) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658034801) (lf 666607512983797768) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3195205) (lf 111055640756236) (lf 1105927)) (node (lf 1053937981793255562) (lf 1135026963804553306) (lf 115455969345584) (lf 1053937981793255562)) (node (lf 1053962173196812426) (lf 9150404808059149271080) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905372803241) (lf 122607492390962) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44533509398537) (lf 3187075) (lf 909808493555646484) (lf 44533509398537)) (node (lf 1089973376620322978) (lf 837748700628860944) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211795902611) (lf 117659421818926) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 1004418175557320724) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107389979) (lf 136352529055768) (lf 1098971775351734308) (lf 6107389979)) (node (lf 66524816023593) (lf 6442876952) (lf 66524816023593) (lf 66524816023593)) (node (lf 1549304248956272724) (lf 7822284278442500816950) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8255332411) (lf 1004403883919212594) (lf 8255332411) (lf 8255332411))) (node (node (lf 12953329809) (lf 1116992774085738550) (lf 846767996659007526) (lf 12953329809)) (node (lf 516143) (lf 8855193845887406506012) (lf 516143) (lf 516143)) (node (lf 942181) (lf 13825212494) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 6936642379230459625480) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541666230281) (lf 3490127) (lf 93465736462348) (lf 22541666230281)) (node (lf 7315365937) (lf 79168327057424) (lf 9002902918560800620594) (lf 7315365937)) (node (lf 59929625468997) (lf 11275075624) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930667) (lf 1004406080123928584) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 878287698908119056) (lf 945837291111579668) (lf 10134659219)) (node (lf 64325524332597) (lf 954842292282884112) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045651) (lf 9150548926545760272430) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 107764957872164) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127663781805736280084) (lf 1134996726765027356) (lf 909824986230177828) (lf 85837127663781805736280084)) (node (lf 67623924949035) (lf 927847081589604376) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855819) (lf 105565599039546) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 105015709368376) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 96218610196615) (lf 12886237248) (lf 7748461266753439596586) (lf 96218610196615)) (node (lf 106115624272032) (lf 105563585773596) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990851) (lf 16107044960) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 6567788562548890320904) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 8117396129536604045320) (lf 1106053)) (node (lf 31339370061861) (lf 16644333688) (lf 882806686598234160) (lf 31339370061861)) (node (lf 1026937276495052932) (lf 8855392004271011168284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 131948912312396) (lf 7986815079) (lf 7986815079))) (node (node (lf 909820593553129611) (lf 3473761) (lf 909830483788398604) (lf 909820593553129611)) (node (lf 3288719377) (lf 6420223621556246741008) (lf 936852083834486844) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 981877084186689576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 122607894986764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670547) (lf 1116982327450206224) (lf 882786898073387028) (lf 117108525670547)) (node (lf 135802102669491) (lf 1116978477548142616) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 1080969471201902644) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 105014501408806) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319067) (lf 11678277678) (lf 936856480001851428) (lf 1319067)) (node (lf 33539064504349) (lf 131948912148504) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 105559559340096) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056383) (lf 1004423677276291154) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 945837291111350284) (lf 1409359877)) (node (lf 127554691580040) (lf 1135020366734786638) (lf 1098986069003108400) (lf 127554691580040)) (node (lf 1663051) (lf 837761893560385576) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 981902372954128470) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11745239183) (lf 3408241) (lf 1098993765584617484) (lf 11745239183)) (node (lf 1466419) (lf 9297942718657935556624) (lf 990902975944425546) (lf 1466419)) (node (lf 14027440272) (lf 102266258800686) (lf 14027440272) (lf 14027440272)) (node (lf 7852679251) (lf 1004393986301149204) (lf 7852679251) (lf 7852679251))) (node (node (lf 963870385950048390) (lf 1597464) (lf 882796790993436708) (lf 963870385950048390)) (node (lf 35737953558553) (lf 95662612267032) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 963886874261880884) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641238713) (lf 107764957872176) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2214830105) (lf 131954482479156) (lf 6936741474914936373286) (lf 2214830105)) (node (lf 139101174472891) (lf 1117010363385823256) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135028616763703452) (lf 1135012667535917120) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657969217) (lf 828737101985054728) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 127550328438796) (lf 4764917767)) (node (lf 3288686605) (lf 136350381572192) (lf 127550597431344) (lf 3288686605)) (node (lf 51132458688581) (lf 8855274917277769089064) (lf 51132458688581) (lf 51132458688581)) (node (lf 1117020816129425576) (lf 122604673400840) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 114908697059465) (lf 3416479) (lf 1098959680723779604) (lf 114908697059465)) (node (lf 33538930286643) (lf 864770299735310352) (lf 33538930286643) (lf 33538930286643)) (node (lf 133605092909203) (lf 136351119769646) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867093) (lf 1099000914557960212) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698127515) (lf 89620667072540) (lf 107756703318052) (lf 14698127515)) (node (lf 136902151184567) (lf 12214255640) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 12214599734) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 1004411580500721714) (lf 16980599003) (lf 16980599003))) (node (node (lf 417827) (lf 864793393975787578) (lf 1098969576329019430) (lf 417827)) (node (lf 1564847) (lf 783712103512260636) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 119860995244116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 765686706262540296) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061028098481635332) (lf 3195219) (lf 103358119936012) (lf 9740061028098481635332)) (node (lf 7315169293) (lf 9663873040) (lf 8117513246216660074546) (lf 7315169293)) (node (lf 100344827939109294114947084) (lf 927833887450169384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389533805) (lf 1004411577682149384) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 107212047810576) (lf 1098959680723877908) (lf 12013723795)) (node (lf 33538661720085) (lf 1080943082923098128) (lf 33538661720085) (lf 33538661720085)) (node (lf 7852499029) (lf 1116988373153349678) (lf 7852499029) (lf 7852499029)) (node (lf 9298276040563618513108) (lf 111063492804644) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 103914386186389) (lf 819747502097350696) (lf 1044932977064558628) (lf 103914386186389)) (node (lf 94905178124558541550600218) (lf 1080969471201902616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 136351925076026) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 1004418178241675324) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6715398561535624495238) (lf 1080969474624847936) (lf 9002902914162754109482) (lf 6715398561535624495238)) (node (lf 614467) (lf 9150449837458353291292) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 138554572243056) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 747672312182259720) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 8117414143935113560072) (lf 1597573)) (node (lf 57728185999397) (lf 116561319460940) (lf 1044936275599491120) (lf 57728185999397)) (node (lf 56630151012359) (lf 981870487116922908) (lf 56630151012359) (lf 56630151012359)) (node (lf 7986798663) (lf 1135043453861691468) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143965709) (lf 3162467) (lf 936856480001851404) (lf 42333143965709)) (node (lf 62126769446959) (lf 756683907336044560) (lf 1044938474891575356) (lf 62126769446959)) (node (lf 62127843434573) (lf 1134999473396383784) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722499121) (lf 108864469516300) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 116558702747794) (lf 107213658325016) (lf 909808495837659156) (lf 116558702747794)) (node (lf 135801968418983) (lf 819747494782369816) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 14227767348) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2039929) (lf 860285396771553322) (lf 2039929) (lf 2039929))) (node (node (lf 1826977) (lf 1116999921649516590) (lf 1098987168514752548) (lf 1826977)) (node (lf 68723570860061) (lf 113256140750872) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556749) (lf 927847082797678656) (lf 68725718556749) (lf 68725718556749)) (node (lf 1958111) (lf 1099000918718709842) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 91262015537164) (lf 2483134469)) (node (lf 3959808043) (lf 1117009268907638868) (lf 990902974870536240) (lf 3959808043)) (node (lf 50033081278475) (lf 92365419610152) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282160193960349040680) (lf 9298276025712291807322) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11745222791) (lf 3539313) (lf 134148204101644) (lf 11745222791)) (node (lf 63225610002451) (lf 79169937899536) (lf 63225610002451) (lf 63225610002451)) (node (lf 16107839632) (lf 864786791067549742) (lf 16107839632) (lf 16107839632)) (node (lf 7718199347) (lf 1004400583371014164) (lf 7718199347) (lf 7718199347))) (node (node (lf 3825410069) (lf 116561319460888) (lf 93461709930532) (lf 3825410069)) (node (lf 66524279136281) (lf 1080959575597105176) (lf 66524279136281) (lf 66524279136281)) (node (lf 5839167513) (lf 1135023662652096564) (lf 5839167513) (lf 5839167513)) (node (lf 136905708339384) (lf 122610311200816) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 2214797329) (lf 13087719478) (lf 936839987327270950) (lf 2214797329)) (node (lf 138551351550138) (lf 131948912312344) (lf 138551351550138) (lf 138551351550138)) (node (lf 778331) (lf 14227767372) (lf 778331) (lf 778331)) (node (lf 3195139) (lf 990866690986311688) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 828753594659684364) (lf 11208302727)) (node (lf 7315218469) (lf 1117024659922944112) (lf 7305739413381651562546) (lf 7315218469)) (node (lf 51132458688525) (lf 7822284270745919422504) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742795) (lf 122604673597448) (lf 7315742795) (lf 7315742795))) (node (node (lf 114359947894926) (lf 3359103) (lf 7748398204264028389396) (lf 114359947894926)) (node (lf 33538661834789) (lf 9664299024) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929188018558074372242) (lf 1080959575597350958) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389332) (lf 12818186276) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698111115) (lf 864780749122306076) (lf 115454224236580) (lf 14698111115)) (node (lf 1116998273120780456) (lf 1080963973643681816) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 67626072694859) (lf 100062001201206) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 1044940128856637490) (lf 16846250203) (lf 16846250203))) (node (node (lf 3557105701) (lf 954870335869190202) (lf 93465736511530) (lf 3557105701)) (node (lf 96718788228421268288241712) (lf 10469408796) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876163) (lf 138552693194836) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 846751500763168776) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79174032212100) (lf 3342675) (lf 120952453464076) (lf 79174032212100)) (node (lf 91277957943850287122169870) (lf 963849490866044944) (lf 1098976173398786098) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 1116985074618302504) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584211023) (lf 105012488142856) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161436819) (lf 864780748316999696) (lf 7674647256766074994708) (lf 14161436819)) (node (lf 93089501971846011145191444) (lf 9298239956233342550032) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852433429) (lf 9298276001523035996206) (lf 7852433429) (lf 7852433429)) (node (lf 1135041812513980628) (lf 120959097602084) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 121508719763613) (lf 11275624488) (lf 891813885987192868) (lf 121508719763613)) (node (lf 138001394393259) (lf 14227767320) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555817045) (lf 1116994970222952506) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105000128700) (lf 107764958199876) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 8486322024707295297670) (lf 1335372) (lf 1044928579286925354) (lf 8486322024707295297670)) (node (lf 1663171) (lf 10469769244) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 963886874261880908) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 801715503818473480) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3309861) (lf 7453286321284087955464) (lf 286725)) (node (lf 57727112241189) (lf 14362894422) (lf 936846584397054000) (lf 57727112241189)) (node (lf 11953940561512599404548) (lf 963856087936237596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 1135023662652096588) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3473755) (lf 909824986230177804) (lf 1138699)) (node (lf 855780147877691534) (lf 1134986279256260624) (lf 8117450201319434911804) (lf 855780147877691534)) (node (lf 131405666967751) (lf 7896161319033439420456) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 12818087948) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801155093) (lf 927848735286345744) (lf 828743702544842772) (lf 46732801155093)) (node (lf 30239992635415) (lf 10469212184) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 1080963973643681844) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 14966161444) (lf 7986667575) (lf 7986667575))) (node (node (lf 990895282651873428) (lf 107213658783784) (lf 1098979471933243428) (lf 990895282651873428)) (node (lf 9224227824150620029082) (lf 16643981336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 117660629778496) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056879) (lf 122608834936902) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1204363) (lf 3359031) (lf 891787500258377736) (lf 1204363)) (node (lf 57728185999369) (lf 138551552344140) (lf 1044938474622779440) (lf 57728185999369)) (node (lf 98531217821735768159698950) (lf 7084333443002902364200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257831) (lf 9150666037728258162766) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154255887) (lf 3178857) (lf 1098987168514752524) (lf 3154255887)) (node (lf 4362477585) (lf 9297915697060171284496) (lf 8117504248913009967172) (lf 4362477585)) (node (lf 62128917192781) (lf 954858784151732270) (lf 62128917192781) (lf 62128917192781)) (node (lf 111225898279994892218925104) (lf 122610311200780) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5838675991) (lf 100060054863896) (lf 1044916484659019796) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 963862685005709336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839151175) (lf 16912449588) (lf 5839151175) (lf 5839151175)) (node (lf 8121131065) (lf 1044940128319766570) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237135) (lf 13086851124) (lf 1098992666072973348) (lf 1237135)) (node (lf 8389140541) (lf 116554675683352) (lf 8389140541) (lf 8389140541)) (node (lf 121510733455517) (lf 963875879816708160) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067569) (lf 1099005865245966440) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 103358119837708) (lf 10000343173)) (node (lf 129205167022219) (lf 119859854442586) (lf 114356457701424) (lf 129205167022219)) (node (lf 1053962173398212802) (lf 7822239234749645635624) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803301) (lf 14965792804) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 26939175854089) (lf 3252619) (lf 828743699055018004) (lf 26939175854089)) (node (lf 133603213631667) (lf 819734302119346192) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020455122562727954) (lf 11677564974) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880275) (lf 891817739512496148) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959660571) (lf 13087014936) (lf 936842186350477348) (lf 3959660571)) (node (lf 66524279119913) (lf 5100699672) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510256153) (lf 837769591349788726) (lf 6510256153) (lf 6510256153)) (node (lf 8389615707) (lf 134153237332016) (lf 8389615707) (lf 8389615707))) (node (node (lf 6510092321) (lf 100066497658934) (lf 8560118003799113007142) (lf 6510092321)) (node (lf 532543) (lf 6420223628153316507676) (lf 532543) (lf 532543)) (node (lf 1827023) (lf 16643981388) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 6272559592575707807752) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 828755793682972684) (lf 13355901063)) (node (lf 3288637453) (lf 702640708586242064) (lf 9002857882564526833714) (lf 3288637453)) (node (lf 59929625501773) (lf 113260972589096) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846250155) (lf 1004400582565707784) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 3539327) (lf 882786895388868628) (lf 5570207763)) (node (lf 64324987412501) (lf 927820693310636048) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852433491) (lf 954858784957300782) (lf 7852433491) (lf 7852433491)) (node (lf 139104933028083) (lf 122607894986788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51129237020685) (lf 981891931620196380) (lf 846774590507466788) (lf 51129237020685)) (node (lf 1531963) (lf 102261024309272) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 9298113876334496874550) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 1004406083345154104) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88859811084653856798556166) (lf 1116994973108994106) (lf 801734199408476202) (lf 88859811084653856798556166)) (node (lf 869299194305118368) (lf 1134992876326256668) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892515) (lf 138552827412566) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 74774038741000) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 801715507710803976) (lf 155659)) (node (lf 31338833174537) (lf 786499) (lf 97863783039024) (lf 31338833174537)) (node (lf 125358554259650) (lf 1134992876326453276) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443547845) (lf 1135024762163740748) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3375457) (lf 945857082320945164) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 7822122127965194256400) (lf 8117477222917199183932) (lf 8781505959233624260750)) (node (lf 8781650092566125297862) (lf 963862685677174824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 12818186252) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840614172431630340) (lf 107212048171024) (lf 7453367392674450538516) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 981870486713761816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 117112149942421) (lf 105558217064500) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 122606686961702) (lf 16712130743) (lf 16712130743))) (node (node (lf 221207) (lf 1116999921246863400) (lf 103361341259812) (lf 221207)) (node (lf 35738222026805) (lf 117653516156952) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 138551351017536) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 122609103372362) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 81367081844748) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 1080977171206242382) (lf 990899676335603760) (lf 128105521160329)) (node (lf 1035941177349128326) (lf 8855220874082240544808) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 981901273442500692) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301985295) (lf 3342697) (lf 1098989367538040844) (lf 5301985295)) (node (lf 62125695639569) (lf 783705506442493968) (lf 990899677409542212) (lf 62125695639569)) (node (lf 12396716473473078755344) (lf 819750794793762862) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175186128) (lf 134155384815628) (lf 16175186128) (lf 16175186128))) (node (node (lf 12282159239) (lf 107214866432024) (lf 91262686642212) (lf 12282159239)) (node (lf 31339772813337) (lf 837765192095219736) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951430) (lf 6443073588) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 105015306240048) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1826959) (lf 10939531316) (lf 1098999263142838308) (lf 1826959)) (node (lf 68723570810909) (lf 981902372551442456) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510666338460) (lf 8855419045659984740416) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658034785) (lf 74769206706184) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 114354578292748) (lf 2617319431)) (node (lf 1053944578863022218) (lf 1135026965952036954) (lf 1098993765584617520) (lf 1053944578863022218)) (node (lf 44535388921925) (lf 102265856147496) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621465828) (lf 122607895044152) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 82209907356971112272592904) (lf 3219847) (lf 936830091722522644) (lf 82209907356971112272592904)) (node (lf 1089971177395601554) (lf 837748701971038224) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605361361107) (lf 119858445107246) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 990896931314827284) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361555) (lf 138549404860440) (lf 97859890708516) (lf 10537361555)) (node (lf 66524816023577) (lf 131948911951896) (lf 66524816023577) (lf 66524816023577)) (node (lf 1549291054145634328) (lf 864791190456238134) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8255135803) (lf 1004406082942500914) (lf 8255135803) (lf 8255135803))) (node (node (lf 303139) (lf 1116999922186387510) (lf 8560172046994641551398) (lf 303139)) (node (lf 1581247) (lf 9150341751067296202780) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 131955220676686) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 666607518889443336) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79790579942186610048679940) (lf 3539279) (lf 1098971775351734284) (lf 79790579942186610048679940)) (node (lf 7315267597) (lf 819734300642705424) (lf 8117477217419641045042) (lf 7315267597)) (node (lf 51132458639373) (lf 131952670539816) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722712141) (lf 882810539452432392) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10403094675) (lf 756694357259911184) (lf 990873288056373268) (lf 10403094675)) (node (lf 31339638464533) (lf 963849491537641488) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995624981) (lf 981880382721572910) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028053) (lf 122608700391460) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280076) (lf 1135014318951071772) (lf 936846584397053988) (lf 85837127663781805736280076)) (node (lf 67623924883483) (lf 963875879145439256) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003407855771) (lf 7822284280641524072506) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 122607895412792) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 127005338443943) (lf 13087801408) (lf 828755797172748330) (lf 127005338443943)) (node (lf 1597507) (lf 7822284264148849655836) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 16643981408) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 6789149491433807593480) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 8560117987306438590472) (lf 1138821)) (node (lf 26940786647049) (lf 16644595832) (lf 909828284765110320) (lf 26940786647049)) (node (lf 1026937276495052932) (lf 9298113862040845713436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 136347495694412) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559947) (lf 3490145) (lf 103361341259788) (lf 15944059559947)) (node (lf 7583703087) (lf 756683905725431824) (lf 8560280145480326545468) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 8855419032465845207080) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 122608163454988) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 1116999919636250640) (lf 9002893894868871446548) (lf 117108525670533)) (node (lf 101717107859607) (lf 1134992876326060056) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206549) (lf 1116998268757737524) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 122606687453222) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319063) (lf 963877534318641198) (lf 1044942872669356068) (lf 1319063)) (node (lf 68723570860085) (lf 136347495530520) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057741) (lf 1080969471202000960) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023663) (lf 1044950575089516626) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 1044916484389896204) (lf 2483101701)) (node (lf 1044936279962468488) (lf 963886881576763476) (lf 936857579513495600) (lf 1044936279962468488)) (node (lf 50033081294923) (lf 864783491727261736) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 1080981565830070358) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892722831) (lf 3457393) (lf 120953527566348) (lf 13892722831)) (node (lf 32439284441139) (lf 819734300642934800) (lf 990906274479308880) (lf 32439284441139)) (node (lf 131955422773392) (lf 837765194645454894) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679219) (lf 860280997248581652) (lf 7852679219) (lf 7852679219))) (node (node (lf 2214797333) (lf 10939367448) (lf 936839987327189028) (lf 2214797333)) (node (lf 66524816023607) (lf 927837185984806936) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798001593970114710) (lf 981901273039798324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437736) (lf 122608700391472) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2214830097) (lf 138549404860468) (lf 828753594659766310) (lf 2214830097)) (node (lf 139100906021021) (lf 119853210615832) (lf 139100906021021) (lf 139100906021021)) (node (lf 138553297895580) (lf 9150666030031676768320) (lf 138553297895580) (lf 138553297895580)) (node (lf 8657838145) (lf 846751500762972168) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 7248052236) (lf 4765048839)) (node (lf 7315267627) (lf 136352529055840) (lf 1099005860212703280) (lf 7315267627)) (node (lf 59928551710789) (lf 9150422822457658785832) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465768) (lf 860268901815189512) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 114909770817673) (lf 3441021) (lf 6567788569145960087572) (lf 114909770817673)) (node (lf 31339638579237) (lf 8855301925681393827856) (lf 31339638579237) (lf 31339638579237)) (node (lf 133605361344659) (lf 138550143057966) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867061) (lf 105014500835364) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12550627475) (lf 107212853116956) (lf 108856349163556) (lf 12550627475)) (node (lf 136901614297257) (lf 100060658843672) (lf 136901614297257) (lf 136901614297257)) (node (lf 51133398278219) (lf 131953610063926) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 1004417078058942514) (lf 16980598971) (lf 16980598971))) (node (node (lf 1368227) (lf 13087752250) (lf 828755793683021866) (lf 1368227)) (node (lf 1581121) (lf 8855220867485170778140) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 14227865684) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 74770012209160) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92918464454791) (lf 3227987) (lf 107756703318028) (lf 92918464454791)) (node (lf 7315365901) (lf 79169937670160) (lf 9002956961756329164850) (lf 7315365901)) (node (lf 1695823) (lf 963862685006004264) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 1004418174752014344) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 6936777493816350752788) (lf 14161207443)) (node (lf 64325524299813) (lf 1116971880478933008) (lf 64325524299813) (lf 64325524299813)) (node (lf 6241820693) (lf 1135002771931267118) (lf 6241820693) (lf 6241820693)) (node (lf 1135043461982863588) (lf 122609505796132) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 121506572230805) (lf 878301994170105896) (lf 97863783039012) (lf 121506572230805)) (node (lf 103916399648939) (lf 1116998268757737496) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 138550948364346) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 1099000917242314812) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8486322024707362447522) (lf 1080971125838446656) (lf 909820590465564714) (lf 8486322024707362447522)) (node (lf 680003) (lf 10469605404) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 138555109113976) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 6936741458422261956616) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 8560136001704948105224) (lf 1138823)) (node (lf 57727112224777) (lf 119859854393420) (lf 101162317971504) (lf 57727112224777)) (node (lf 12027736550504854511682) (lf 9298140883638609985564) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 963883576398102606) (lf 6912794663) (lf 6912794663))) (node (node (lf 5167521805) (lf 3195235) (lf 990899676335603724) (lf 5167521805)) (node (lf 62125695688721) (lf 7600815242275805528080) (lf 1098981670956924988) (lf 62125695688721)) (node (lf 44535523155985) (lf 9150666016837537234984) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129454063665) (lf 122608834625548) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116558232961156) (lf 107214061027352) (lf 945837292856688660) (lf 116558232961156)) (node (lf 135801968320663) (lf 864783491727163416) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364884) (lf 14362001460) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147497) (lf 860288695306485802) (lf 8121147497) (lf 8121147497))) (node (node (lf 1269911) (lf 107214597963828) (lf 111057922768932) (lf 1269911)) (node (lf 4362575925) (lf 1080977167783411736) (lf 4362575925) (lf 4362575925)) (node (lf 51132995575837) (lf 7896161332227578953792) (lf 51132995575837) (lf 51132995575837)) (node (lf 1958079) (lf 122610311331932) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 93461307228172) (lf 4630618117)) (node (lf 32438747488267) (lf 1135023667417153620) (lf 1044946171204288560) (lf 32438747488267)) (node (lf 99740291179273090748661770) (lf 1080956277062271016) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196222757368004648) (lf 1117024657037197408) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13892706439) (lf 3178869) (lf 747678904554389524) (lf 13892706439)) (node (lf 63225878437907) (lf 954842291477315600) (lf 63225878437907) (lf 63225878437907)) (node (lf 1728595) (lf 7600923345159537033262) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1004403881905946644) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214797321) (lf 117658683621400) (lf 801734195516096548) (lf 2214797321)) (node (lf 35737953542185) (lf 1116988373152940056) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120967255) (lf 117654187327540) (lf 8120967255) (lf 8120967255)) (node (lf 136905574121656) (lf 127556167467056) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 4362346521) (lf 927841589735833654) (lf 1044926379994775590) (lf 4362346521)) (node (lf 1135012671898730652) (lf 136347495694360) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778327) (lf 14362001484) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 1044909887320064008) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3162443) (lf 1044926379994693644) (lf 13355786375)) (node (lf 4093992973) (lf 1117024662070427760) (lf 7748461271151486107698) (lf 4093992973)) (node (lf 59928551710733) (lf 864783493874843688) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 1004393985495842824) (lf 7315742763) (lf 7315742763))) (node (node (lf 936836693155233928) (lf 3383707) (lf 765693307761541140) (lf 936836693155233928)) (node (lf 33538661834773) (lf 113259361976336) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206032956583854226) (lf 1116988373153185838) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434676557187077582258228) (lf 14965669924) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14698373275) (lf 13087506460) (lf 120952453464100) (lf 14698373275)) (node (lf 136352328261814) (lf 1116992771199516696) (lf 136352328261814) (lf 136352328261814)) (node (lf 104575551798932480008470554) (lf 1080963973643862070) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 105015306715186) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274414891845003001860) (lf 102265520914490) (lf 1098971775351783466) (lf 88255274414891845003001860)) (node (lf 96718788228421268288241696) (lf 85767007666204) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876131) (lf 119861129461846) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 891787497707962376) (lf 3178773) (lf 3178773)))) (node (node (node (lf 756683911430455428) (lf 3277145) (lf 127550328537100) (lf 756683911430455428)) (node (lf 96218744414351) (lf 981863889643962384) (lf 846777892263657528) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 7896134297435675148328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 122604674187272) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 878307490117713936) (lf 7748434233061047418900) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 756690501989793816) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 864791188308672564) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982748884) (lf 122610311200804) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 121508719730837) (lf 107213658619944) (lf 936849882931986468) (lf 121508719730837)) (node (lf 102816351084699) (lf 14362001432) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817037) (lf 927843784262795322) (lf 53332555817037) (lf 53332555817037)) (node (lf 1139548161054572732) (lf 122608700719172) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1384489) (lf 1597516) (lf 1098971775352274986) (lf 1384489)) (node (lf 1728707) (lf 131951865233436) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 981901273039798348) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 828737101985349640) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3326245) (lf 7674647250169005228040) (lf 90119)) (node (lf 31339370061863) (lf 14631329882) (lf 945853783786012720) (lf 31339370061863)) (node (lf 11953940565910645915652) (lf 981870486714155036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 981902372551442508) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3490139) (lf 97863783038988) (lf 2885787659)) (node (lf 1071961176664260774) (lf 6420169578360718196752) (lf 882808888305942588) (lf 1071961176664260774)) (node (lf 131405666967695) (lf 9150539916047970631720) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194287) (lf 14965571596) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801187861) (lf 954870333050617872) (lf 9002839851673342902292) (lf 46732801187861)) (node (lf 65424633258023) (lf 85767007469592) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 1116992771199516724) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130803) (lf 134153237332004) (lf 16712130803) (lf 16712130803))) (node (node (lf 990895282853224596) (lf 1080956280485314600) (lf 891816085010481188) (lf 990895282853224596)) (node (lf 9224227824150619963546) (lf 16912449560) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 12885688384) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 1098987173548294214) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597579) (lf 3408183) (lf 1044909887589253128) (lf 1597579)) (node (lf 101716168335497) (lf 981897979403911246) (lf 103361341259824) (lf 101716168335497)) (node (lf 127008023109831) (lf 95668786282536) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 8043744303011894837332) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3211625) (lf 936859778536783884) (lf 5301739535)) (node (lf 7583834161) (lf 783705503489703952) (lf 936856481880997956) (lf 7583834161)) (node (lf 53331750395921) (lf 95663954493486) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192074449) (lf 127556167467020) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838921751) (lf 107214597963800) (lf 9003056024455457079316) (lf 5838921751)) (node (lf 1515577) (lf 92365419511832) (lf 1515577) (lf 1515577)) (node (lf 5839052823) (lf 116553870311476) (lf 5839052823) (lf 5839052823)) (node (lf 8658034793) (lf 105014769844266) (lf 8658034793) (lf 8658034793))) (node (node (lf 1564823) (lf 113262784528436) (lf 115455969345572) (lf 1564823)) (node (lf 68723839311901) (lf 1080980466318344216) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766813) (lf 8855401031261475225664) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 134153237332076) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 107756703219724) (lf 13221568645)) (node (lf 837765199679471754) (lf 1080983768276009050) (lf 1098992666072973360) (lf 837765199679471754)) (node (lf 981897982089117834) (lf 819747497601056808) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789388457) (lf 122606687084582) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 26939175837705) (lf 3424633) (lf 846758097832935444) (lf 26939175837705)) (node (lf 133603213598867) (lf 819734303461523472) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953392339) (lf 113261375242286) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 1004411578487455764) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107144219) (lf 131952334995480) (lf 945849385739436068) (lf 6107144219)) (node (lf 66524279119897) (lf 116553870114840) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120868889) (lf 105565330604086) (lf 8120868889) (lf 8120868889)) (node (lf 8389615675) (lf 134155384815664) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805813393) (lf 107214598307894) (lf 828753598149492774) (lf 10805813393)) (node (lf 516155) (lf 92369446043676) (lf 516155) (lf 516155)) (node (lf 6510321745) (lf 16912449612) (lf 6510321745) (lf 6510321745)) (node (lf 3326211) (lf 6567707497755597504520) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 846770192460890124) (lf 13356032135)) (node (lf 7315267621) (lf 756683904919994384) (lf 7453367409167124955186) (lf 7315267621)) (node (lf 51132727140365) (lf 116559507521576) (lf 51132727140365) (lf 51132727140365)) (node (lf 15772246187) (lf 860288693024784392) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570256915) (lf 89619861536784) (lf 909808493555744788) (lf 5570256915)) (node (lf 33538930286629) (lf 79171280273424) (lf 33538930286629) (lf 33538930286629)) (node (lf 5704933397) (lf 9150539919346505515054) (lf 5704933397) (lf 5704933397)) (node (lf 136905641320661) (lf 105015977410596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85835946946058649289785356) (lf 107212853477404) (lf 882803388063301668) (lf 85835946946058649289785356)) (node (lf 33539064487979) (lf 12885426200) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 1080963973644025910) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 1004417078461595704) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88859811120682653817520134) (lf 1116999922454822970) (lf 6936804527508742930474) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 7822239228152575868956) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 14630518874) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 1098953083654012936) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 9002812823478508863496) (lf 286739)) (node (lf 57728185999399) (lf 1597536) (lf 1098976173398310960) (lf 57728185999399)) (node (lf 116561454579844) (lf 8043735265026314502172) (lf 116561454579844) (lf 116561454579844)) (node (lf 134155989721284) (lf 119853210615884) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 11476885643) (lf 3408225) (lf 101162317971468) (lf 11476885643)) (node (lf 3288719401) (lf 702640713149677584) (lf 909830486070214716) (lf 3288719401)) (node (lf 8191291231262545068174) (lf 9150548923247225389096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911023) (lf 105015306240012) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840616371454885892) (lf 1080953530431176720) (lf 7748515297854340235284) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 85768349646872) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319253) (lf 954868679756480564) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 1004410480183771174) (lf 16577880279) (lf 16577880279))) (node (node (lf 221199) (lf 1134999476013858856) (lf 1098981670956531748) (lf 221199)) (node (lf 4362575931) (lf 119852807847960) (lf 4362575931) (lf 4362575931)) (node (lf 53332555767885) (lf 927847081589702720) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056431) (lf 1099000918181838922) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3359035) (lf 846758097832804364) (lf 1089541)) (node (lf 101166412513416) (lf 1080977173353726030) (lf 1044942872669356080) (lf 101166412513416)) (node (lf 1035945575395639430) (lf 9150368779262130241576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1080980466318442580) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956875) (lf 3285391) (lf 990906273405468684) (lf 9731956875)) (node (lf 62126769446929) (lf 8855220860888101011472) (lf 1044942872938086468) (lf 62126769446929)) (node (lf 132505178595473) (lf 819750796135940142) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507124957392) (lf 105013292859412) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14429642887) (lf 286744) (lf 828753594659684388) (lf 14429642887)) (node (lf 66524279136309) (lf 864786790262095896) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917328870719638) (lf 131948912148532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554745) (lf 122607492284464) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8191210140627507527822) (lf 13087014964) (lf 127550597431332) (lf 8191210140627507527822)) (node (lf 8389107741) (lf 117654187327512) (lf 8389107741) (lf 8389107741)) (node (lf 1135028616763703452) (lf 1080969471202164800) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034753) (lf 765686706262343688) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 115454224138252) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 131952334995552) (lf 120953527566384) (lf 8633913991695749628042)) (node (lf 59928820162635) (lf 8043618178033072422952) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052579048063144) (lf 122609640030271) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 82209907429036952849072140) (lf 3375485) (lf 1044916484390027284) (lf 82209907429036952849072140)) (node (lf 1089973376418857106) (lf 105562780467216) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410819158163) (lf 11677728814) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 1044940126843371540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537361547) (lf 138551552344088) (lf 101158828245028) (lf 10537361547)) (node (lf 66524279021593) (lf 136347495333912) (lf 66524279021593) (lf 66524279021593)) (node (lf 1549304248285167640) (lf 9150449851752004452406) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980599027) (lf 1004410480989077554) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 1135007172595253302) (lf 8560226090190170095654) (lf 319523)) (node (lf 1564859) (lf 95667980976156) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 136353267253326) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 9002677715489687502856) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9739988966106397196292) (lf 3211601) (lf 97859890708492) (lf 9739988966106397196292)) (node (lf 4093943821) (lf 837748699420622864) (lf 9002920932959310135346) (lf 4093943821)) (node (lf 59928551661581) (lf 136350717116456) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501035) (lf 1004410478170505224) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013707411) (lf 878294295977984016) (lf 1044916484390125588) (lf 12013707411)) (node (lf 64325255864357) (lf 9150548910053085855760) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 9150566940944269787182) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641205973) (lf 108864469516324) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85837127663780156267462668) (lf 92369915904040) (lf 945853783786012708) (lf 85837127663780156267462668)) (node (lf 94902964506261946789871642) (lf 981890277923356696) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675210) (lf 12482871354) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 1004410481660166204) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 100617059360903) (lf 105564055797824) (lf 9002857878166480322602) (lf 100617059360903)) (node (lf 565315) (lf 864776896805077020) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 16912449632) (lf 1597603) (lf 1597603)) (node (lf 3473693) (lf 6936723444023752441864) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 828737105475076104) (lf 1204357)) (node (lf 57727649128485) (lf 16912769148) (lf 936849882931986480) (lf 57727649128485)) (node (lf 1630279) (lf 8043744272225569259548) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 138546787385420) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 3514795) (lf 1098981670956531724) (lf 42333143932939)) (node (lf 35737416622121) (lf 7084306408210998558736) (lf 990895279363031100) (lf 35737416622121)) (node (lf 1712209) (lf 1080956277062631464) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 107764957872140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 85771907383428) (lf 1135014318145765392) (lf 891794097328144404) (lf 85771907383428)) (node (lf 135802102669479) (lf 783718697226534936) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 1135012667535654964) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 1099000915765919782) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319055) (lf 95668451147822) (lf 107759387836452) (lf 1319055)) (node (lf 4094124061) (lf 138546787221528) (lf 4094124061) (lf 4094124061)) (node (lf 53332555702301) (lf 1116998268757835840) (lf 53332555702301) (lf 53332555702301)) (node (lf 2023647) (lf 122609640243282) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 81371108376588) (lf 4630585349)) (node (lf 127555698237576) (lf 981901280086278228) (lf 108858899480624) (lf 127555698237576)) (node (lf 58829174317131) (lf 11274715176) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605860044900) (lf 1117010363385905238) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745222795) (lf 3482023) (lf 1098999263142838284) (lf 11745222795)) (node (lf 30240126951443) (lf 864770297587728400) (lf 1098999263142969436) (lf 30240126951443)) (node (lf 131955422773392) (lf 9150422825756193669166) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986896979) (lf 122605479002132) (lf 7986896979) (lf 7986896979))) (node (node (lf 31337759285257) (lf 13086851096) (lf 1044926379994693668) (lf 31337759285257)) (node (lf 31339772715033) (lf 981880382318559256) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510272597) (lf 116554675683380) (lf 6510272597) (lf 6510272597)) (node (lf 1121531563521933496) (lf 122608834625584) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4362346525) (lf 138551552344116) (lf 846767993437683750) (lf 4362346525)) (node (lf 139101174472861) (lf 1117012562409111576) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 9298239982621621616704) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 891787497707765768) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 134148203511820) (lf 9597689991)) (node (lf 4093992997) (lf 138549404860512) (lf 134148204101680) (lf 4093992997)) (node (lf 42336231399437) (lf 105564391079976) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449384) (lf 1004384089891045384) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 87970662170760) (lf 3506557) (lf 6936723450620822208532) (lf 87970662170760)) (node (lf 31339638579221) (lf 9150449830861283524624) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206034056162730178) (lf 927837185985052718) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528305913909) (lf 122606686879780) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698111123) (lf 878301993364799516) (lf 111055640854564) (lf 14698111123)) (node (lf 136902151184553) (lf 954863182198259736) (lf 136902151184553) (lf 136902151184553)) (node (lf 67626206978123) (lf 136351656640566) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 945860937054306354) (lf 16846315739) (lf 16846315739))) (node (node (lf 1400995) (lf 927843788759089210) (lf 846770192460939306) (lf 1400995)) (node (lf 35738222010417) (lf 9150368772665060474908) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925349) (lf 131955623329876) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 801715503818375176) (lf 3457297) (lf 3457297)))) (node (node (node (lf 92918464454789) (lf 3277139) (lf 111055640854540) (lf 92918464454789)) (node (lf 1433647) (lf 927820693310210064) (lf 8560280139982768406578) (lf 1433647)) (node (lf 44535523139655) (lf 92365419806760) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389501005) (lf 1004423672310235144) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013756563) (lf 837759150552727568) (lf 7305712375291212873748) (lf 12013756563)) (node (lf 64325524299797) (lf 1134986279256850448) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852433477) (lf 9150666020136072118318) (lf 7852433477) (lf 7852433477)) (node (lf 1135043461982863572) (lf 115461539381284) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 121508719730843) (lf 837761900606865448) (lf 1098976173398310948) (lf 121508719730843)) (node (lf 103916399648923) (lf 622616) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 963872580610654266) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 1004418178778546244) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8486285992611741450374) (lf 1135012670153392192) (lf 936842188229836842) (lf 8486285992611741450374)) (node (lf 1614019) (lf 116558702215196) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 954876376337989708) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 7231889363602151653384) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 846751503984590856) (lf 1204359)) (node (lf 31339370061833) (lf 13087014988) (lf 1098979471933243440) (lf 31339370061833)) (node (lf 12027664488512300269574) (lf 1080949679992864796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040927463) (lf 9150548944137946316878) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167620109) (lf 3260771) (lf 107759387836428) (lf 5167620109)) (node (lf 4362477609) (lf 756683908678221840) (lf 7674755369545411149892) (lf 4362477609)) (node (lf 62128917192783) (lf 9298239969427482083368) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225344864161882050265136) (lf 111063492804620) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 116558702747780) (lf 10939170840) (lf 9002956945263654748180) (lf 116558702747780)) (node (lf 9076653869361651925158) (lf 11274616856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 786484) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8658034805) (lf 882810541734133802) (lf 8658034805) (lf 8658034805))) (node (node (lf 1269903) (lf 102265520603188) (lf 1098989367538040868) (lf 1269903)) (node (lf 35738221977629) (lf 1117005965339246616) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556701) (lf 954868680561950784) (lf 68725718556701) (lf 68725718556701)) (node (lf 1827007) (lf 1099000919389798492) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 3221520396) (lf 2483200005)) (node (lf 102816082649227) (lf 981902379597906006) (lf 111057922768944) (lf 102816082649227)) (node (lf 129207314800843) (lf 7084369471799921393704) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803303) (lf 1135039055815114848) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892968591) (lf 3277173) (lf 765693303332306964) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 963849490866274320) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222141603906) (lf 864786792409727022) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 1004406080929234964) (lf 16846332147) (lf 16846332147))) (node (node (lf 3825410057) (lf 117660831105048) (lf 828755793682972708) (lf 3825410057)) (node (lf 35737953542169) (lf 100059182432280) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510272537) (lf 119853210615860) (lf 6510272537) (lf 6510272537)) (node (lf 2056315) (lf 127558314950704) (lf 2056315) (lf 2056315))) (node (node (lf 6509830169) (lf 954870335600754742) (lf 91266713255974) (lf 6509830169)) (node (lf 1135012671898730652) (lf 138546787385368) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778319) (lf 14630469708) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 74774038544392) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3244363) (lf 91266713174028) (lf 11208351879)) (node (lf 7315365931) (lf 1135039060579942512) (lf 828760195219259442) (lf 7315365931)) (node (lf 51132727140421) (lf 8855301938875533361192) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943819) (lf 860280996443275272) (lf 16040943819) (lf 16040943819))) (node (node (lf 114359947894920) (lf 3408255) (lf 801722100888240148) (lf 114359947894920)) (node (lf 64325524299827) (lf 9664462864) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206034056095482002) (lf 927837187193028654) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 105015306240036) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8043618171440365453450) (lf 107212853313564) (lf 127550328537124) (lf 8043618171440365453450)) (node (lf 136351858475176) (lf 1135007169977434136) (lf 136351858475176) (lf 136351858475176)) (node (lf 104576584825608357357961242) (lf 1116992771199696950) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 122607492759602) (lf 16846119099) (lf 16846119099))) (node (node (lf 1368103) (lf 107214866743354) (lf 6936777505910978658346) (lf 1368103)) (node (lf 96718788228421268288176160) (lf 954848888547082268) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925351) (lf 14362083414) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 909801896485879816) (lf 3195157) (lf 3195157)))) (node (node (node (lf 92368171745412) (lf 3359067) (lf 7248150540) (lf 92368171745412)) (node (lf 131403384971431) (lf 79171279847440) (lf 9002857885863061717048) (lf 131403384971431)) (node (lf 100949364644900102929432590) (lf 927833888658145320) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449731119) (lf 1098983321566609416) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 10939924496) (lf 801722104780570644) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 783712100156669976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51132995510293) (lf 12214255668) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 127556167467044) (lf 2023543) (lf 2023543))) (node (node (lf 846764701413228692) (lf 963877533915988008) (lf 945857082320945188) (lf 846764701413228692)) (node (lf 138001260044443) (lf 14630469656) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057755) (lf 1080966172667281466) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104999932092) (lf 1099000917779185732) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 26940786663461) (lf 13826023502) (lf 828760191729549360) (lf 26940786663461)) (node (lf 1613893) (lf 136349911810076) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 116554675683404) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 936823494652854280) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p28709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc60eb93708bdf17bc9ca535783924d5a984c5c326114cae0ec932aa62b0f4498a52f983aa4be228bc0490a2d4f0e07182bf1032043a9e0c0dd00be07da3f3c8c90fcd0a260f981f90c520a229dfc1ad0f414ef614280bb016601e23fbc7f7032120a64648828a5e34bc415f53b1a7621b7a9ddc6870d554ee60358ffca76f05440bf53b58dbe4ece20393b1909e23029d7c1c907d14eb63f188c0a757056c08f42838f420a0c0d753a980ce18bc21853a7817602dc016440787de101a572c4a515c94e9615082a315a9443e27284fb09ee443a9c0d3a527022c7c1998c40a7030d249c053a596ce351c19b8c56a7470f4c05992faa74306e444c816b0fe7211c3f952ab8eaa0e0a209c047082530fe312865296a3151c2a18539175d2c7634186810be1231e46488c696372d4461f8b1d066a2c6a61fc34d067630fa5a8c34f06720d2c5a85115a22a139c955539f8f1a1de29c8c3ef008204349b084069a9f353c9c8539d87fa0fdc28f539ba46643cc277924ca73326344a5806b12294e5e1fd86670be14e562f1802303f10e161e78384a727016c03c4d4f9a9e0d241998c4a9a9f318419b8d4ea7232d74595833116e94e3e07884dca71b006c0118078a7174e1c9c4c05b03f1135e2e085c309ad4e1e31686290f410afe0e982bea70b09ac13a903ea7071d541c244db87fa136a9c0cb5306622d9a9bfc615009e4df631e807326f722ac3e8c88b0fa14de60ea862503e94dde2e981e70f92228a1c3c3cf070d4dd61e78755070d4dce0a88182a6e3199c048824ca6df1e8c36a876a85170f4c145536d879a07241f2536b8bf218f29b4c68f0d1617c2854c5250a9d100e1f784029a0f150429f8dec99fb33f4683909d08aa42d2683ccfd1a0e114c84f4d158bf2101a683c45919fb42ac854846b21312d3e87081391ff92cfe96f8b3f169e33f41a68d06969f0ccc19d8d14967f4b7c5a78b3f066a2d029b3c78d0e754d963d2876aa6c7116c22b92ac909f222c42747e391161f8a9b0c8510fcb20e43f2535f8bbe17843b0529f8c5e4a7a9aec10702d54d6e33e83cb053a029413d48b38f4a1d1433885890eda1a8446888d311654d6605980daa6af0edc1f453558cfa19cc35053538f520f729a8c5b90f6212ac2e4534f83960fa240cc8190fb94d3699d87a0a6970fe42e285c308614d2639887a09c2f04e427d810c9033232c40c40df8ce619d470b40d981be065c06c534781f6137a184c3c906114d163e6884aa68714dc29f8b8aa68300dc202533f8b864ba4016814d035d2b96255849f15c9204e46e881282d316e42e48169267b223c3f5c8d30fd54cee3a8874f0be14b960e580b301b94a9e8ac91bb04063ffa0fbc1d503ed4a7e0ea92e4a14f491422a923887d70f341a983eaa137429c953909b253d429e853845708aa42c2853d2b108de429a99cc3cd07d54cde0a38560a137117422a909a8923171405f8490a56b1d5c2668572a54b4a94953846d21614a962358471213542be85792b508de4a92999c5b9038a4ccc2e493359086225644b8894a66707141f053318e9a052c1b8532f879e1d74996c6810f4110460248410a6571b3407d82cca65302cc0c3c1cb01ad06160c28193030d4c9e1a483371a914c962fd81dca647187402a8422a64301c498fc8010f9b23343e6531d8d0e1ab22d9c1610b654c6e3aa87a0a633176c2ea842ca62f0de40d747678ece1b823e0c7c1117e1b8298ac71702620c82989c01d002a01ea988c027002a1042987c6030082140c204530d8d961d7c167530b89e2039408753098e2e04c42985307821e4c1640187e1915e1f82981c1911102234c3fb53018e5a1e8297fc6850d594bf60cb819505161e5419152fb8d0e0a2a08fc7530ae5046e08f80170235020e041826704ca3efa041cfad04da3f92040c0830026020297ac3fb25e94be63128229062a018c0fc52f781d6045a97ac66701221122075c0ed01d606ba978c819119622f2404c63d25e22022248c69109214bce1e98288a5ab1714348849490bb076496a48118b8a12423e4c7c9102121664078853911621623dcc8cb10b900163dc885280030014000861703c94bc646588a490c71fbc45b88628a2f0fdc28b48778f8221da453c61508411ef63de88a6a5df18f42e786da90ab1ef442a480b919a202a28bc60d0a2d4bb61fb860b0821145e28b8412850b0f4c142486187ee10423e2c7c510c14bae46588088faf22dc3eb52e9825604bc016412d825a04a401643e9879a0fa2973c75302a615ca972c06703f14b8e1d881c907d14b8641788dd119d0f7e1e283de8dfb01d403b802c8def1bf42ec86f6a5bf4b7496f8347065e2d4296fd2dd1a9e0cb45ba52dd86820ca419f8b5ca0c341ac830827323b541ae133826504a241aa89dd03f22c2098489d52dba362458c1369056a5b309cc1339080a5af15142a18537176535b61c88d6ca5ab03bc36182cca5a706540ce8182a5a32e5470a853f1c154b3e2379282a59b065c0cf8182a5970c3c1ae52c988a6155450e5225a5921a6c34b9224a593489c34e929aa58b4b1496092c79b8212ac56d52c59b864b0e6f584a715c14b06252849b1b954afe02f8063035d4af61f784f9080500c695e92bf006200d481552bfa57a3f0c01d8faaa57b00cc01c803f1f594aee12f826b04e244ea95cc1c507b9) (ReplayFast.packedGroup 6 0x16f41e38705056a51261849447905a1e2a671c0a7014a338a9f1c7a727c551161fe83fb0ae14d6e05f828a902b08ec9ad881506e5510e3828308a88312449b8939aa87f22342e4543d803e045a891c6d9020e448a436c7f910d94d4e1a89338a6a31fc441a481590622052952c673055212ac3d3935126a6224c3c492a4a8770f1c41787c706e204841598320a8731ef444e543783d20a2c0d28322a86b131c984414982920dc29cdc0bf273550ce3de884a846b077c3188234a8630114996802ca85f01149e2542d808e103aa15c667102150a6315842ea84f1fac0b653d1838a4f42853d0a7245550962eb85e70df1508e3a8824ca8432204447541f87be05b43f88842a7f74fec20347db8cf6029c3ed414f912a17220a6c14d029e1bf2a0ec14d029e00b29bac15126e9506e3c6877ea83341ec83a845320ed505e11d91d6a82b115c91854138e1e1e82a08c435281f19fc23e46c78d8e1e82a06d40d08da116c914540da45a115c91d540b8b321e9c2e454098f1e0e1aa01c68701661abca0180dca80f183420a5405917e20f2a01c22b25f5500611d8372a6a71ec49a99350a7ff077c11953fd850a0a2c345824ca7f7201c42853f98e9a10d42b047858ebe15da0c7c1b909560aa404c93510f0a224c0c787d7019d4fde2bb8575098e16d29fac4ab055e4f429f9c5d905994f6e1ef93db019d4fc645d86a0a7df10b42968132a7db21fc3f453eb8fd61fda9f4c7f311b141a61399068a7cf016c0fb53e58f4e165433b93e3a6a617229f0c1530ae94f7e317842ea7ab1d142b040d1814e19ec068821d0d451e160dc93d48d4b05743af85748d3f1a943c2869ea7bb1ecc1ef53db8fb2210a9ecc0b325e54f5e3da83dea7ab4d4499e816ca7a702cc9d253d18f6a0f7c99ad3350b914f3e45a86a2a79b05140b653cb88c241d29e4d33d0b914f1e3a985749177211445d53c5a65a01f29dac5c9112a22e29d2c68725e54e6e34892f2a71718949c45385a21e4e6a9b1c60b08191fbe3eb87eea6ab21dc42653538eda4d0645f888ea66f08448af51d5a43a47541309070a667072499c532d80ae01640d753258322228a3edc0cf0d421f6c45d52fd803a01e2977c60327694af68a9860322c54ae605b8284a54b22d435051158d0e0a1a857c0fb0d9a0b3a141c3d30505385e2fb92ee851307541444d4f83aa4e2a0b4c1b902d134568879114963700cc70b48e58f4a4d52471c3c52665238695290ae91bf0a7c9d248dd88ba4d8a469c0371a2923463a8932c919b09c49c248cb9636353a464c3c526a523161f79340916f16ec99b48a783324bf244bc3f1114d222e0e6932487c30f141f0427b879609ea2e4c5b90b9110761f8841c88470fc4211430b87920c2a0f3c1cf03cd07960e781e4887b0fcc21e430d87920c320eec1cd03b90b060e982c0910f0f1495c43dd878a0f721edc3c507b50f661e283d8880b0fbc202484780824af2200c3ef080110261f7840889870fd4261441f87e2107a210c3f1084110961f88424897f0fd425f44c187ea13022aec5bb0ab915862dd856088fb16fc23e47f9908e1fe2422c847108920de4238836905b211c41647db908e1f6a0c8c89703211fc644b87f090d7225c4354839912e221a3ecc8970fb1004641c8010900f20e440347d590721f523e9c8390fa5207641c881c8f87222c3e14879911621e245ac8b7116921a645b88689047232441148bf91a62342440c8d3110120c646988309043234c410489f91ba227a3e3c8dd0f8d21fe46e887e90cb2374432482f91ba20ba412c8dd104922be45788be90fb22bc43e485f918a217a40bc8c5102d21be466886e9137232c44d47b791961eda438c8cb10e11e2e472878a91b7237c3c548a391c61e2a450c8e10f15227e46d878a8ba7227c2e9489d913a174a44dc89b0ba51ff645185d28ff722842e941918ff606423fcc7fd03211fd63fc81908f8f1fd40c840118f8e00423e1c7c300211efe3df80108f771eec00847b78f6e00421b7c3c706dd0dc61e3837086e70f1c1b945638b76158a2afc5bb0abd11ee2df847a88ff16fc23f44c587ea13129d5c5c127554aae1e792aa88270fdc209411f8b82047a9c4c1d527114e5e0eb9396a7070f3c9c1538f87fa4e3a9a8c1c326a14ea60e59358a68f1b349a3530f87de4c3a98cc05d26314c360ec930ca6630f1c998532387e24c8a208c3f708214ad62e092b4a5f70f4c97d52e78b4e4b9a143c3d3050d0a361e9828c892b171424a424783ae091a125c1d7049509260eb82488adf17042b7440f87ee103a20ac3f7082910361fb840c888f0fec223444587f61112247c5c5091d12362e2848c89271714249431f87a20c7a191c3d106450c961e8832487130f3c1c44383879e0e0a1c0c3cf070107e60ea81f883eb07540fa41fb83aa07ea126c1d704990b260ec82c8859b076416644df87fa137a26cc3fd09b107ce0ea81f2885f0fe421745358b8614d2299c5c30a6514c62e1853086430f4419052e3879e4b8a168c1d905a10b2e0ec82ca859f0764167424f83ae093a218c3f9086110b61fc842c88530fe4214442b87f210aa224c3fb0891112e1fd844a89bb0ff426e452d8b8614b2297c5c30a5d0f9e1e683e687cb0f341f245778b8215da2b9c5c10ae515c62e085708aeb17042ba539587f24ea226bc3fd09ad)) (q (ReplayFast.packedGroup 6 0x3c0c76f850d0a0a11647418ecc9e93185431e88ad100e0f441e6803526fe222c09f82e31e913c8e7c08eef1ea23e1c01a86b505c61c8436f94dd111539863cc81a70a6639467d28dbc812f025c43080471cc239426accf231c1203e45c64097812e3e946ac52d1972a35de6bb8d5e882b005c20a4f4986ba3d223e1c1390f853e965bb8f578a7e3702791c52325a214f42a08b909c17177c2244d7786660cec6cb4d599daa0f441e98d590c4a07ec00988609ab3025c76a83cf07a20f4c6ac8d77082a004c00b81fb0bc20b426bbc7991daa53f40d38533171a0f3c1e88f231c161cd437382ca9ab3025c3cc8ed529fa069c2998b8d02721e6476a94fd034e14cc5c683d11ab20f3c6bb8f231c161cd428b8d29056a3ae2791c7991daa53f40d385330a92382204bced5081a025c4304e838bee0b947414af590ee215a576c5410a922bb2577caef150614fc57a4e619cb209947304f218a4a2eca495c5bf015a0642492c0e303a60f3c1e880730f961f3c3db87e1124a24ac15a810c9e3721543dd4f13848e3c6a75ac2491e353a9e09c80728f87038c1708f12812f53f41e783d107a6004c00a8017005e012402381f303f607f42ef85e10c22189412782d10f86025c79082591ddd3a3e40287e30272043204bc3cf07a6093c04b8eaf04b23ad204bc3cf07a6093c04b8e5904b2397a741c6b529e1025e1f883cf07a20b441e9824f009e025c2258f2308b6022474181cd009e0fc41e783d105a2540400287b708460394071852309be3d5a741c7991dfe3bec28887351d05025e270879929fe1cd474780971dfe3a0e7418f069d1f1e6439a8f5b1ec23a0e09c87211709025e0e682e101c6025c44581dd0c0a3e9204bc7ff100a1edc3f18097021d1f0e1e783d3049e3a9c7418e9b1d1e394474287c305c2013c224888b08ea1ffc0028896aa0721e440255018f9602740384f239e46096477947c39d4e3a0c74d8e8f1d3e39447428e8b07e2074c17080e3009e022c44587c310092b7656e8dcb093a2b7aa7fc7930342142c2888572a9fb0f441e994fb8c5e019c0fd54f9807e0bb409b8f12a9ef177c00e81faa9eb120497a54f380ba10baa78c72109f61b7aa77c3cf07a203ec36682d0a9db182ca6d4f0b8d860b2a76acf0b1da953ae012811ca60b182437c4f13821a4c144454f0b9e16099c78954e98c2a013c21154e78c2a4daaa72c6bb01d2130aa71cca305363482a70c4f90219537e67f8b430666342aa6ec8af1005536e0238860a9b3183420954d78d6a1b7a9c7c6c1271d53561e883cd06b1534e1e883d329a3016c0f954cf87422322a66c3c70e8e227aa65c82510754f6e3d981c1055e4f6aa63c5e1085a531aa64c1d703aa0a1aa63c4d30a691b2e32586aa8d8f1b2c36354c58dd21bc49b4540f815a503aa61c7950d55530644a88390b9206242b053418afe1d143d381b928160eb49a054bf806a086430282ef263f01cc98f81dc8807013401b8073268a100aa5ec15d0ebe15caa5dc6ed0e7152e605780b1005952de0a2874706e152d638a8324a9671e9c2bf85c8a963072ca57c357267152b697193fca95720a441954a99062236aa53c5a118ed529610c915ea947181c2035015a02a528c8c082152435528e111821d229d40567fe9015042e3f62a50c70306761caaa4fc5490a7a14b45be46578372195aa4ec33b02461c0c185549ba93609cc136915ea93741f41339052a9335264838826720855266139826d229d525e84782652305494e8d7925304ca42e206fc0df1c7e19dc7095495813e41faa49c5410a8e38a2a48cb811a0f341c6ef547ba8f62e12a47c67327c552369598c68a91704c429a4b158afe2c52a44c74527c5521e9598de30a922df2959c53d0a7e2e12950ccfd11ba4a8423792b281f3152496840f581f203d40d754858e8e4f9260ec5950b2e15f460e547f808e01fa5e1d47f0cea2f0a8d5c26d2355520e263852ca9031254258547f8cee19cc5c9547d8a8a3762a3dc54316f530562ca85970b1e3052a3cc2290ca551de0de83a10f520cfc1ee5475879e05440d7547182a20e1a3b6c7b10ce61d142bf876ca857092c344942a9c4b389471e546f8d2202fc249546ba2a241cc12c91d6a887049ca21540382f203aa9ebc23b071e1d340a593d706e620c441e5375a6ea37b4a358df09b9f12646e75375a8de071c24b94030d621ab432086470f1e1a04a388d73076a05449c193750ef60764361824b004e17c29bac3b526e951c624b946f038e500c66993571b160a44356868106ca092411d9470a8e707149eb5471a0c244eaa37cded1b8a129c5714add8932129c56e546da8d6389670c84991c4951ae2528dc4a8d305449c1535d8542026481f5351828e161c9ae48158e9a205232bc1450e9a16041b9935102d9195632a85d50cad1f6e3d881c30fb503162638530818705141e381b5018a059c06180c70fea1f9c0a040c58fda1fa43f387c7018a0502a2dd45b02ae0b22a33c04d03cd4d6e348935aa8cb0a140d28324a8b74caca2d82caa8c719941265461820206cc0b5545f8e8a1db2a2ed35102d53086a2e8c210b423852a2ec5990b2a302aa2dc6cb0ae55166022807aa8af0a1411f812c85870b0c9d35455856a47faa29c2b52661512e093944aa8a30ad46b9544f81de0b22a26c1310a654d069a0876aa897) (ReplayFast.packedGroup 6 0x216c43d88ad098613142918553085e112c7578615009e108431d8a011b7610d43fe866d23393abe8c3919906ea09848a14e8f86021f243ee8b1b061e460c8bc826106ea44fa58dd13904c244c41ba912a912f1acca7847cd85f2346a3e1c7cd0f85201610e81dd100a202e3f18b1a8f9b0fd435987cd1a351f7e18781f88fbb185ca3347cd85f20bdc17882cd059e4154822904306020c3c1ba903b207a073c30b8211009a19749bb47c38f860b9417c90408f871f0c111821d207d1f0e35980e5027204343ee87df0fc221c43e688030986222c291842f1d1641223ddc5d90be600bc00b87bb20ae3f0410e880b0f864222405c0e520ae087485d880b1d1e0772405c2f3059e425c1ba825b20d91eee07285d9005e005c1fa8897236240a40e6821d29f24a04757927b1a360bcc16682cf253a0c04187837523a647f430b804d010e079c40587ba9d5f087401787c2912f225c1398fe6912f005413988969d5311746dd48979d3e03942eb8dbb234a11748cf844b0892205c2a9847523361494027889715ea130274fc4691b753a1622e843c9cf30c3c1664e6d9cda44948678273206939b65bd8139204e3f8c1398fbc9cc71c5ca4548178bae1754240842d003a1122406c8171019200640588009a8b010ca514acb836e507a562c0e90d7613123e8c40726aa130a3b3c4f10d661d9a334c54109850f5e34e863a85770a449eb409785260a94660408b8c2a18ea036ced507a20f4c04b808b26f208ac74f806d0cd21f4415d8043006e396215dc3d107a618940fd801f00264de411582bb1e0e2b147738edb07ae39640d58199079a035c7668ace958b0f4442e8edf1cb20f3c0d58199022e05f406b8ecd1d0a3bec2368abb15960ad456242bb9cc60b5415d8d449cc7181c1e883d326f207f40ee8805109e0f441e9862503f6007c0098e79023939566a3833b1b1519a60368e9f0cd21f467758f3304a23a6c78f466987a20f4c9bc822b0c4a07ec00f804b03fa53f433486070086398c72a8ec51cda077440287d11d2f04fc7454e6d85aa0aec75c4e638086181c17681dd100a1f8c3e884f90276043407180e51cda01cc7314e6d879e0f44a7782d10d863e62334c3d107a64de411581fd29fa3bbc72c8eaf006e04dc74587cf0fc219a4a7082d705763b7a334c0e301ca3b7ca778ef680db3a7c1e883d30c4a07ec025937903fa08aca7e866900da180c7368eef1cb23abc01b81370a063a2c9a284069cdb39b409f813b1ca939b6301804305de0774402884f0fa201cc72a8503080d01b67758e6d1e663b0430282ef006a04dc0ee88050fa201b40638e968cd33a7c1e883d30c4a07ec9bc81fd045619a477586051cda00d417781dd100a1f44799804b1d2e031c09f806c8cd30f441e9862503f6007c025801326f207f41158ea90c0619a401b84071d6a21444038ecd05de0772766cedb018e3a12334c6030cd2396275ac037080e4d14038466985de010c3344ea989c2047274fc3d107a64de41148ee31e62094478e8e9b879e0f441e9824929ee091a045c09701163a6c2fd85f91dd53a6e7bc86071dfd022e04b808b1da91fd641487f4823305f408c4e8b809e01ca73fd4e31a1539ee2f386f489b71b04078850f09b539e627084069cbf004c00f811c9a8b3d741338f2c8f2739fc7754669a7f60772045c08b079e0f4c15d8edf1eba19a42ef825b1d6919a61e783d107a607ec00e825b1e250aee1e783d107a607ce16582c90bc2007c0fd408b81163bfc7d082671e79022e04581f31cfe53f402182bb1cf63e0ca69822703fa3dac16a888b10021ef439494e6857719a473882bb04b6397a15dc3d107a6016c0fd85df057519a63c983cf0f3a0f441e982bb0bbe19a40fd801d048d0aee1e783d304ce096c1248f1883e71e741e983cd1dd63c0c3558edb0d3207cc77984551b2a0a4466d41f39ce2095476c408ba9fa0f3c1e883d31cf207f410e81f303ea3bac7778f03009600742ef8611006e093c76c808b1de6112423a8897000a212474f88c4811719741f781d3079e0f4422a808b080a212444d87b7057a0aec6a24e79a9fa39e47778f8304e63a6a73cce791dd63c0c01b8615009e3a2c455863d1d3e10144248851000a1f4c211854100e53a7e2378e849d1700dc30a804f10a61f44427842300e614ec2034e799cf239fe7bd82731d2d39e673f8e79118939fe01a8615009e0f441e6885110961f4c40387bd00e2222c31d863d05aa0aa438d835d1e6139e65088e7908de096c7454e799e4e09647544a11942239c47c584571d5139c61e783d31cc3199c048824e942311bc22a8a1101223a7a508c3cf07a6091a492c6990c7522a62a0863c8573540c261423d806a0b8c44540979daa025c2f9860b0c1a0f4c1e885d503ea07ec02d83cf0bae00742ec801f05a2012c009840f079e0f4c12781fd29fa08f473f8e7b1ce239e472c8e5f1cc619741f886150e42073435a94390c7908f6a7e8e610f32069c29984e1079e0f4c12781fd1e4608f415c87211e0e3cac1288f4485733bfc7d0825b1e4908f63cc873509c20f3c1e9824f07a2378c5088cd31ae6355c29282b91dfe3e547928f5b006a143411e8ecf0272249215cc3f1079e0f4c12786150c7a2294002889708ea11244548f611f4e3cac15c865d113522a630a863d115222bc7a48ef71de6))) (q (q (ReplayFast.packedGroup 6 0x5f42e085151d1d1426284866c9e27185c30a86df9dae4e5477845ab8b8214442d586de9e0f1ddc37d486d90da11f2562c015049915661f98ac501d21efa2abc5590aae4c92781c045044e3c0602d807e9dff170c2e28f17272a3e22562c55515893bee3de86369def1b0c779c0ef059d3bbe42e8f5e8f9b1b0c3e64eeb8c1a536a773c5c31dbf1524a4946df8336068c2e085170dbd16ae3bb85aa8843015430e84209db31aec2614ed59ba214fc6ea4e1f8a92387a07cc5c301f11efe43b87be81f303e47044ecf80ba4d2a766c5550eca3842762c50b0ecd3b062e185c50ad13ae62f384de9d531d8c37a4e8f8eee16ba742c6c3059d2e7624c849f17252e265c484a517392e8e05480ab0f6d2c56a028768961b3cfc7d182671e0123062e088c095df170c2e0865a94030dd41dc46e1a75a1b824fccbbf16961b545de41e383c627e45da8599177127e62c0858d177d23065d18ba50b022c2244bd33925bd21e62e185c11c0e15fc70648758afa37ea42fc4351bf520769b08108903720141f048198e9a52a4a29480b8f660f6a402d3cf10811ff60e287b50e8a15fc1d094cf0ff750143b547e38e36170c2a48d068f8b1384271866d1d451f0e2a08d3c8cdb170c2e0866c8ecf1b0426b46df82fe16b2336c0f109b1196e1fe93468cb30be40ee456980ba10aa245d40d2831106e0ea82308583019c9ef41e3961a2c5458741cf8a16104a086c0e30d6a0b9408688190581058e0f1804700923f0c74287fd02c619641788fd905ee3f6c74f8e591cb6005c00a84bd0a3a073c7ef8449089615a42d285670b46106c3b38fe488370b241de831306220f8c0d7848b0f41073e02380491f8619641788fd905ee3f6c74f80e50d6600bc00b801307ea022436f887b10ea21dc40e885f1fca17f432d866d0836073c0e88fd11fa60c3c40582c8883711d4008841b0ba51b7e02380491f86196417b8fdb01ca1acc00b8e8f0bc21f0c7f24659808e01247e180e50d66138400a80131fca196443c87c5098a130c2a9852308963f7c336852508ea280232cc0471fca17f40248fc301ca1acc270802f002a004c1fa88c10dbe1b8432c8fe30fc63f7c3fd84c31d1e14943118fdc8ff7117432d808910ea21dc42f866d08ea27e43df87fb0837184420d88968fc7039435984e10892112c2a984c510f61f94985810d0a923704234867101363f846f584af15bd19a65768aee8cb317dca7841e384e6078c1378163008e00547548805203d078e01786591d0a18143fe84e103c60be40b186b3008e005413986690dbe22f446088710fc6130c985810d013e3d5a334c4e105f21acc334881b201a0b047548365049919a63f188790cd20432757c05503c9078e023804903c519660b180470092005407480e50cb23f1a337c6250fbd196613782591f9620147e242bf8e0651220b1c0470092058c07282be82c7011c0248163057f3f0c0f1c2731f99058e3fe8e850cde177c35984e10572011c01783f502c6074c1728eaf1fbe0224747887b10ee21c43f2881d002222f408682bf02763a0c7ec8fe303c617f47f241e38bbe19642e986df03c61c6ca3c8fd09d5f09cc75c41639d5e058c75cc265008e400a757c04702c63f92747c4e1008e004c74784c282c7098401785fd02c6179c023801704e63f4c7eb87cd1fb519be33780470cce3aa613982591ff119be02386670cdd3a3e29185251d1d3a7e74f82e305ca3f0a74fcfc705f23f5a337c66f1fc93a3e2178fdc9d0b011c7f38273205139b629f8d1e9637188c2164a0188563f7244bc42d1fb9202e1b283751fae0b94160480586ea09323fec2b908191eee2aa8dfc8c671b6c33886368b67092c21bc5df03ed102e333844a8573011c024860d0816182c11e84e7057210dc2729128886f09cc27290d28573139481c423d805e005c00a80131cda16cc319823d206e40ac133902c847b17642eb85f30baa0fd43dd912921a21acc0e6821d047a445c0278dbb2a021854002889b140210dc23a8449223508f62178523047a1ff487f423d843a1acc07482b904791ff61378259221243743e6c375059d1eee2eb8e9f04e6434c86687bb2192205c75490ca8f771acc6dd845d2196112c224855308ea280442b88770a4a12fa336c0890cb63a12319cfcd1f8609cc7d545b38bb2175c2f985d5005e005c00a801301ca1eec359866d0b663f947d681631fb618cc43888bd112e1f0e1728fd7059e1d9e1ba866f84c23f4a319c4c50aa6112c7548fde8b671acc07283f5039a0be43b38fbf0c66130c26285230aa610bc2258fb71f72185432d85550ba63eec45787e10dc24c2c3b185b28c670be40e6887b10ee21c440388bd11161b8436f86330cde174a3b3c2f90ece21ec3f2930b013e36ea3b3c2730d6603942618523085e1494812466d81ca17642f985d50f8619b43b382f910091d9e35980e50be61d9c3fe82e510161f323fece9f0bae45b43fe887310aa36ec22e916b0892120423a91691403185402784208ffb13142a9844b1d5245aa3e6c8c1112d1d9e359917505ca1d9c46094f08ecf0394405466d8baa1f3433681fd044a08443b391830fbe44e23b3c5d90be6058c9f982cf042208943fe416385ee1d9c0b188c10fc64c2a3fecb1b061e4052336c5d50be61f3435980e50bb2175c1fa8d1b05ee0bc416682cf1d1e) (ReplayFast.packedGroup 6 0x170ca6d8e7702722e321ebcea50072026c1eb94db1ced0f5e027813908461eec03742899e1a002c2e1819b034617042bc82890a4a145c0c083d7082638242c58e328827170c2e085970b02381a1ebc5c30b82301460b857d18310a260058ec500a33c94751400b80a2002c768866d1e4a3ce42fc8f0d1d223a8c74387c50d7603a429280f980861f42029c52529c90146786800b1da219b426c885d061e1e5c318873b0c623cfc3cd85c30b8a18c435480510e52378c6f6946d0a4a3e42028c79b0c621aa42e18f691eda3d9c29286971bc1002e79c800b00a22bbc20985f90082101c42587bd109a21f4786841705122bbc3cb843880a301440058f39082617e4020840710961ef4029939101f23c441708f5507ae3cba029c0e109ae014a07ccf0d00a2002c26c841900b63ce420985f90082101c425886f109a21f442488711dea3b8407182d701f23b9479e84d7044e3bf400b85c708be01f42a88c6b018218d42564439a93e2e02144d4e721523a0a07cc2e11df2149476c405381ca038c7ac4051892e002c79c84131e1a17e40208407109a21f442887e5109221c40028f110b6e03e42bc8f3d0872108c2a7854d0012014c0288727021206e42e4888d05123a0c26081470f8e391410b8e48851315e479c84131e1a17e40208407109a21f4005854f0e4e153442887e51e2221240028423001204240dc85c9111a21949c887290e3a1c6c0288053083a3cf420c884b0f7a13642e185b70b8218ec33d847d05123da47268bad0ab611e2144c6d10b8617041138289191636f49a08777192110e607c8f3d0016106479c84131e1a17e4020840710961ef426c8f110a4a3a0c9b587290a7a3da41138b2681f3002c79c84131e1a17e4020840710961ef407f85c30872135c28d8ba1174a149429e80f889af170c2e086c109bd10e60058f3908263c342fc8041080e212c3de88510fca03fc2e180e100564e4408481610872135c577851b174223042928f9289af17e478c8f1105c2085c4928f5e887303fc2e185c11e763b7446082e10a364d1c797400b89b2106402d8f3908263c342fc8041080e212c3de85c30b82002c36084df002e1f8c03f81fd29cd04d602d807a80173ce42098f0d0bf20104203884b0f7a002c2a0852501f33a0ca73400b89ae3ce42098f0d0b86377c07f85f90082101c42587bd026a21240028f11083a108c02885270a36002c1f885c30b82152431b867b093e1ec42e4888d111e219445f847d1bba1b442e1819b0346170421c843511361d2407c86ed1c1a16c49b2838b02fd149e2fc8f110b8617047738e271c5218dc24f87b10cf61724446886510be11f226bcf3908263c342fc8041080e212c3de884d10fa03fc2e185c10af2146c77394e709ae152c43a8e2689af3c342928e8288333ce420985f90082101c42887e501fe170c20c85270af2135c28d8ed489af170436085c309be03841fe93470272399472d82e1021e135c68e45278832149c79e81391ced149e20c8f0d1e72104c2fc8041080e212c3de884910e200142e181391cea14940728ddf037e105c78885b70f2e527c09c853f0c6e39d4721841d098619ec24f87b10d6e1ae444f943e88333c343188f39082617e4020840710a21f9442484d90b861e5c2e085c516fa2dec5bf8b79170224bc20c8f4d1eae149c07080e501c63d6495986c31cf21cea293c41907e204245d187b70372051c21d85b70a4e149472793030ab93d5e5c085c516f217045bf8b7b0b862df4020840710a21f4c3f286d11e7a1b0426f8e7701c24acc037939102121bb42509341170d3d3607f85c30b8215e42c0851b02121b0407084de9e733c9474c4f378d861bd279ac03f260e077278cce8702ca3bf2745c37506413a0e77c82171e7136f66de8ee105e63d326dec2e105ba3ba23cfcddd086a36f226ccf251d1111e608490a90e4e051c0dc81910f8e228c44684790b91135e29f81011a3d1056376873486b7038c35a92f11d050a260cd805b044e0c3c3ef835b0bc20b2c1f4830f0f3e06b414444138826105427c84fb1efd1056273841309c21d9c27c8f7688273c3420984e10bb2135c3068f35285a3a2a209c4e10826138478685c30b823c64745841509b13a2e7458e7509e216ac7404e8b81fe00c474584e71df13a2e0278f110bf6087409c8e8b26fe1f2c002853908453cd679a8f9f09e23e4a79ac50109da3e6a78cc4e11e321d9c27a84fb1f3d3c6627a84e71f253c3678686df8b86171436f4f0d9e1a099c2e185c51e313c362e185c51e6e4e547864f1384ca3cda144c37505113c4630a86170c223c4430a85c30b8a4e547898f3504ce3cda788cf110b8617142144f518b86171473993951cb93d2e11393889e934bac3e54f45840a087472e4f138b8617147894f439e860b541738f4c9e873d9416d8f4a8f771f4c42d44e989d2114c3dd4b49809a4c7a3e1cb490f862d2a5a4c53d0a922d22336c50f0cd93b467a18ed087af17ec10b83d69e873ac41338eb69e7f1e6c2e286ab096138ee2be8e3a9e7b141c3b3466b8cd618da79ac5c30b8a185c30a8f189e67009408b4f259e4a099479282731e853cb607781169e57099479a4f259e4a3c12793d433080d3c961368edc9df73bec4254f239d823bc278fc617009a08440f24f1d8b861714027804d1e333e149ca8f149d1f)) (q (ReplayFast.packedGroup 6 0x33443c7879b06a6353c78c8015008a52b464a8c6d1a42375c5fe820b152d325615190cf186e2c7c0808bc6880b2ca464f8405192e32540df8e42a17b412413691989ec323147bc8a92955f44e4136903a952f041c85e4a93955e0aa414a82a31525237e7b088df054e0aa454b48c584d2231460285d70baa4ea434983e3016a036a78cc0b307c63c047d348c58d362abc34892c51fc100060008f19232e118c82a4001918a09b48238001207523168cb91390003082c00040dd918a0374864864924a64a168069283852a40d282bd05725030a9c14a8cb8a4f719cc6cc5253918a474e7ee80d8985b19cc33a8dc6984b30b4153829505463092864d0c919a3467c636828f19a1467e14a82a3184d43269948c05980a467a660cde11bd614fc5c140dd918a09a466085d5046603747d190c90f2a3da40ca8b830a66494c6f540dda192175c2ea8fe123a61a4c05a80dd0396415a929c53f1bc1474e3488dcd1bd612646e150c9852a0a9c8e990c91971474e119827f2291461e0ae8388998323141349187198243246164cc1918a4ca466051939be619dc6e14cc1a30e464c8c38c6c985b330462f82911859469603381f69fc73f441058fe2a33f31b48c9c29f1b11461e4628269180a43261f18f689f3f018c7cf4c0585460a9c62b4ae1813e4152462cc05118a2b82602c8c5180a43247f050cfa19e1a6486848c5a30e44941518295055217cc34d860b04522aac34892c51189461e14a82a922eb3de455551499c6e1a64895d14904a64152892c2a305522a62891c2a9054e2b3a81ec26d04aa40f288bce9f1fcd3f868d1826d20993e663d781bd1f3123167f091a3232644d402686751189369e6d78b730a7e369a86ecf9506ba0b0c1dd50cda19a2eec2a18ba6a19b15242a38e2ea197027467e50c9896a1a448494f95833e3e541424aafa1922a841478aaea1930a4c1508c2ca12f2a041498b3a99532b0c1498ca8a1272b841498cd086ef0ddc16742c385860694a2b42c38f3a1e6c3ca81af05860c92848c5491be14226714947aa0af36241488cd0a08336bc1488cf0a073208c3f64ad58a9233c204bc09715aa0a4455750359be237ac2a48b82a0532b841528d8899830a7c1478cc0a04f2b841508c6c9ec33d8446f8aa0a04b152469150238a9232fa806cccf16623f7e2a48cd29fbb1a442584e318c6e38c27e9cd1f0a922d0a7e5c6490e753f1e7bd80809f8b1e5439d4fc184963efe00a801d00fd3ef697c81ae9f77016c02c83249f7304a41674fb78e7219527d5c80f10a64c8a7d3c07f1f431e743cd801d265a3e847ae4f9f862a07e234dcfa70d363e7a7d3d1af0d3a468a7d2c7950e6a0d727d1c48500ce10b27d0c37927f93e7e34c91a09f335274a6583dc9f2b0de404793fc9f270de41264f918f3a1e6c16682cb06ee03cc0d74f8b82fa046a7c3c3b3059d3b6624192f51db13da67b48f83834a035a7c0c0b50d25032e24e80cb204600047f94f7b83964ce27bcc691096d28067ae80b301ae0d740ca81c714020c9226fc0f509bd3dde3ca87349ed7120c97a4f698bae17543ce8ee701ae1a5c0598692918b00dc4624f6780ba2c6a7b0c2a50542317a462c071268a23127aec0b305093d6e7ad8f5d06820cfc5e04f5d9a460d345a64f5b9b6a344c1a38b729eaf0eac6c64f55854e0a546614f4d993a0a9c6304f4984fe1a4a79fd09308aa424278fcf1f232211748234f1f88de11548254f1988c211a48234ef588ae42522acc0890ab13b9e0c9819f01ad3b6634992b908913b1607982cc9d4b00dc0268f1f1e9201c2455c1c702fd101663c8677193d09ae02e842c8003185c31d88a511564bac4278001080909a6752826b04d24152752d04504da4632741c4852631393e2eb85d51c9d39e60598e77838e035a727c27f03ee393600e824a9c9309fc124455983a61562722c78f0d59390e2bf94889c6f526c92947db89461f6a2cfc59f2245353ea698d4e975b0a4c5d6492589ee24922adcb510ab511e62c0847886b70b941ad4e33879e4c6a495c3cb125538a62a4947c9c4f02b4a084e0d82964fe2703c1c327e9239614a88e4895b138425647dd84221f720e7c60d039d37761cd94b691a706e4a0543ef87de234a443c7b5110d31ce287938e983317049734c178326067c06d4c058192032c7d64bad851e23b25d1c3bb078605441c4493fa02a084c1108fe2927b31cc2508c76925f13e420349258c06101a471c565089523069fe824691371c5ca2648758c3e18843d0485f8b4a217a437c7030611217e26387e382a615ca3e8c7950f1e1b3c58e47c5833a06540c047bb803e04aca6347b7845a02023b3c62708591d2603081ae844b087c11294a48e4f37bc6ed8545170d1c7608e81808d77071c05881ae8d6f185c0f246a98d8e0b3a34bc5c5016a06ba336c93d127e17c231bc71b2921171e2e3846b08aa4a322e3d28508b24a0a2add2d7177a4b5c29d8e368aa30ad417f454f8cce02442d3844a8a9b1a242f845278f6a238a26cc6730f4a1a8226bc78f0ef112b627384fb09f23dfc3b38f7688f3051c2094439837205aa20cc1c3094252ca209c1b902d90f5e2d4818085130be41728ee08017002c762828907ae16ac7c943d785123c340058f110a4a18342e1819b034616ac28b8ed10302104c1eb94db1cee04e458544139da2) (ReplayFast.packedGroup 6 0x1d9c8f681e525be47c46f981dc9d4b166c3b74e9f81ee06ba745c1e906b9393e0ae815509b938e61aa81fa9be7013c9904c53808600ec84f484f8002314c2eb8df30d22099c8358265012e317c124824b25c60dd400a8025210e32a408b884e9be7000413382651be5200685182ef00f220040ee4df3a58a12d4858408ba146411c97588a501153206098832298a7314c30482a918be35a455c4c5385520a54132826722ea312685c869d21612aa600f807a95433fe413f8ff2952b08cc13f91f70d3a47ea549c78f05630ed43bf41e5806a010c7fb40798c3a3aba017c00100f23014017826504ce41ac727905f03fe072c8648f691d06428c02a861d07d20e2c24b83d50182175c0f2827704920ecc1d88375192e327c5e58c3d210e06e41708aae83cb0ac40f2402f84ca099c8358e4f20be07fc0e590c91ed23a0c85180550c3a034c1f48f7b0be61e743cd829503ca4bac3ff8a93233e3c647ca802f035e0d7c18890869527393c0e583e91ef617642eb85f306a63e44843802f00fe3e9c726402f805e01140ee884f85c240da395c1b7074e232235bc4b101b114e6377873483133a7c7e782e1201d05c69e4847882df05bc0c48170880b1b543d287ed0fe2231c46b936f0ede1e1c3954079800201e40ff826720d60994727905e8197141c98440799526237c6f980790a72098c133906b04ca317c7278f95152a032c99c908f114e2aa2065c6091c6e18342f982810f3a1e6c1f181af02420c9c3488c810b7e2f2c55082770f1e2ca408080c3206e314ca17811b0a1e0ecc06585150ae6101229ccdf30c1a182454982770be6099c8358265055238dc84f8e4f0d3a010c82f90b11d4a185c0418e832146015435b880f25d6214c42788a52646101c29c936a80f337cc3068a9311be17642eb879d0f364ebc97181c926722a5403c8aa118a6099c83582651c9e0a0412693711f2a00940d782cf210e0b8415a9037189205f41a981312196356203cc1c926724b8c9d7860d0c1209dc2eb826720d609941548e37213e393c126905f002a3a9403c80829be7317c54a8d6984ce41ac1328d6906ea42ec17190869ad317642eb826720d6099412690bb004a0b8c1679086952b2a5461e4c5f84c6099c132909497830ad48f24b5b919e1da2557c59911a64cf40b8472b8d321caa54ac2a9152903768d280670d221d9a000c79504d200045ad80dd155e4ce47bd8195118a317c5e082310646192455a4bc18bae17543ca805b04fe392474581fa95c338f45e0853f1c712ad655a82a915c12abe06e800118be2abc324860925b61c944064c9596ee36041a68dc497fb187402a8fab03c92abe4628bfd046120366c582a71be11f262eb85d526b23e02391c5db0bb21e54453832305863ee418f469b9b1235541998b828c770a9c1548ad68443055437e40dd96b600047e38795101a3094348827711be17cc3ca88c51c6e317c7278221155e185c34d8e83217a015435b92eb114a18ec306873725b61c8c06e463b9c6e18ec1538c9518b11a6e059869b01b6229c3e44d058442081c89b4b5b800209a42eb85d50f2a2d6c99c81951a0a08bc462827f1c92092c1ba801d064207ea564ccf705262be255acac9156a29ac1978a6c956b0cec1a38ab495932b24691832d150534165ad8f7b0106317c10f8d05027e2ca2682c21f055204fc5334aa395460aa464e4b5b96b608bc4628bfd84fe415a5adcbfd16b5317ea4c918297fb3f746124b5b81b240a2543ca8714d204045534ae195c2348c682833b16992b865708347065e2d6a570cd69065a2f02554cc49187a0cb45944097812e0a9c15482951551211e1a78b72901b18247db47c99652317c1998c488f6f087c1038fd081bb3d3414f82a31b69000613485d701ba0004305822d101a0f8c4628e4f0f6e432474180d30caa42f41a98cd1155e23141f1879d0f3609dc78c8fa11f2a005400b8045035e0934a5681330766148c02a861d2646216c00287c91092079442382a31be62ff433b8ae0918b40f4895407987c61e743cd939300f23e54996480d81ba00041168c04800309a406e88c503fa089c00080c100ea38dc557905507aa0f8c1a8835721923a0c06990bd00aa448c94186b7056320341585123955e015471b861704d2175c2ea879d0f360a548a486990d6e203c42991230d26092c23a8025011e10940d785230265448e3ce879b1f2a06bc21185230a4a04cc07a91a6a193175c2ea93a91f033e0406d505581ba23141138aaf1c6e000403a81fd0be6415406e88c5044e2abc8648e83217a015471b861703fa17cc15382950d6e203c9758853114a2d9c4548422a19303744628227155e38dc000807503fa17cc34d90558c2e362482b863b05221a44452876725d642f4823c0550d6d000606e90550001211e864826d208e211c81550c9a32e211c86850558bae4c4c7bc824b2292424a67cccf905262bea814d1232051000606e88c5000209a254bd0af0649000634d82270be62a5c1f18fe11c6e00048494f61a192465a000c79d0f3609dc7ca8001265a011c03d4a978d3640a2462c26901ba23147b08a971809325671b91490d324bd422bd19720aa115c8ce4a97952e3a0c0698cd11e3200540228c9506be37c45c1889b219f15046f050c984da411a64ad1491c9e52b464a4a979c6e034c3ca87350dde)))) (q (q (q (ReplayFast.packedGroup 6 0x175c3ca877f06a20f9c99c8195064231241ba82488eff1a1c2ec85d70a922b9c5478ac7013e0ea40808b3b15ee1dfc1d9824905962b3411d82b520c532ae38194cc94db1c0c5364bd1819a00043438a691ed21a1c55685491f422ac2066c29300020334343868517a1327e381881897a32f4466c849d19bd2f4625084a719ad033614980010d0e2cc41498f69000203345e886871f4233ca5e8c29300021a1c651829300023da434286870cf22f449d792e326ae07241c5933906a2331c6628cd5195632cc2df86770f461b5464f48ad868e33646578cb51f6e048c437882d19ea19dc3a388d90f4622b25e8c29300021a1c671809d01322f42671c0010d0e338c5e780010d0e175c1d481010efe0ecc12488c5a0d623127dbccaf056a32d23bfc78f205e1dfc3bd85150235338e5e78101198a335459dc3a90f461b543f7c6770b4205bc9f4876e819b06ec1498f69000215243f78fb9019a3e8469147ef8d0e4ebc971935703920e2c7db94af19ba521465b40cd83760a4c32386850d0e0ea40808fc701320eb47db8b3b19ba338c2cb80cd0fde05ba7e3c1bb0c8e1a1c06383ad1f6e2cec6694fb98d0e3e845eb43ad82020eb27dbc6871f4233ea7d5c7ad075619dc36a85950edd3e9e2df8747056a0afe09182be9f43191c3ca83570e752cee3758b3a9f232aac1478a989ed300043438f6905420a3c5554f6980023da454c4f8182620c927b4c6870526309a557c6eb0e690eb61d68aae927b129c49e4e2b993a325a64fc7031c552c5e1518295162d2bee64f82a115f5304e7b48c1317c53da608081031a71304e0828c129e3715245ea4e838e060f2433c92e326ae35fc71f82b50e8e1e8ca23886e96b719e49719357159a2bdc3a394cd0daa2d6a202c7030f560e2c0a38819159a0ecc57b858d080a05aa715c747299a2d6a40cc3c9103137ce9d085c8954f0a541548aa69ad307a41184d5586a61cda64ec2a115e5314e1548a9e95470a8c55141898312445a57ccc9d05422be2624cc49208609448324c4984ca094c89f4bd595e60a4c6784a9195220a4c5ea437786ee06ba59dc79506ae1cda550c29505522ac254ac29505522aaa500c2a9052a2ab2456c6d50ed122a61548ade90a70aa4571484f8a9236ba407d0911bd520260e38696900304ac26e47cb833a0c923e4c12310dd1c8e0dc839727991a4e2cb86928e3b1ed4349d335110d0b0e1538d0a83cb08cc0f4835d046d01c61d48bf0805f04040b740018bb21e743cd8001005e213c133826500e2079403b82c301661a4c7bd81cb06a20fa47c88b4316a6421c15a82e116c240dc97192f68d2701c42f9c42517050b0e017884f00e20b0ca58928485870b0c14a82a7165d0b0e5b982911675079642781e526520004017826704a201c40f282c304ca098c42787950e4608cc3248a00884b0a9c5b344099f2a06ba161c691046e08bc30481df03d609fc8fe8aa10ece47b4a5f804f23e10796427871d03c9022e29f8e2a810b010c2044071909e02143488277058601c4000826504ce00bc0fe85f30baa474c116822704d6417c04590b8810b0b0c000826504ce0734427802f0bb2175c2ea879d0f361a4c23a80b50e3a01d403b822d044e415c0e5835107d23e4482f90b920d61f2484386170492092c74192e302b2021401290a3022e06bc09983f100aa40dc291803f01c63c6c212471d909e00bc38e82331f42415a38ec02f0c924a12161c84f1ef601c4000826504a2099c01782c30e3a08c413f81e923da36241998d548e3b17543488f7b0e3a09ac13b81fd0be61824305822b20be423c85d8c5310011c7611b822f0c9209fc0f491ed1aaa362419a8df08587213c0f2cf7b20ad01c6000826504ce00bc0fe85f30baa0a5415381e51be601c438d864905861a4438e822704d6417c85c90a30c2e202403c471d8c921c8c11942c386ae32fa038cdf303ca0a54000826504a2099c42780c1005e07f42ec85f30baa1e743cd82c303960d441f4871d18921a440598f9100e201d4113826b1f2a06bc82f9087214601e440792eb10a61ffc45482e10f9522a63ce879b03ba00fc3e5d323206e148c075813280e307f42f985d504662a540ef827f1f462a848fd91f1006a013c30a80710f961f4c00288ad115253a2624c295199d1c760e5822d1ed10b0e6f981e5054e0a54000826504ce098c017884f1f023e9c82b835d016608cc03b82a704ca099c13185dd0bb61e743cd8c49212a342c06a8f951ad243740d782c30de21ddc094871d07713e9e1538295005e3a2c65f4f81845a08a465f87951403280484a4f4d86fa06ba6f9c1e5054e00bc3ca8df30c920d5c2a287350dde360a6f9c1e50bba00041328267109e00bc2ed85d90f3a1e6c7a68df303960d441f48fa701663e447c082331eba3e5403b81af256615246918d571bc64ba411f9451210d3e063488f809f4f0a548064fa18396089c7b44f8184a2099c11384b115293d360f2884f005e08b46f981cb1ed137ce1538eae83cb00bc3ca8fcb03c91c8e13f906a83cb213c7bd82a7052a0004132825104ce00bc75781e5046237cc13f81e91caa47b20f2cf7b1d5e182c0f2822b0e4639548474eaf8a92362a6f9cf7b054e0a5465f472380ee3dec2ee8795064606743918cbe83cb3dec06081fd0be608bc0ef8cbf0d2207ac13f81e91542) (ReplayFast.packedGroup 6 0x87c80a469399720a4c567437794fa0a4c65f4171838a0e7c34940cd8dae1b54644400180021a14343878f06ee1c0406686f10ef61de41c585790b4616a45428a6d11aa05c41488b6b16d22c0c5b78e270372219a0b8cb2f16662bfc59b87b5038a027c0b84a8586ee2e04380878f019a1bc43bd83b30ef216a42d18579071600041bb86850d0e195c5424aaf8b722e545aa8b4516c62e3c3d68c9e8caf2ddc5828b610cae2dfa542cb3516662bfc59b8b2d013e051c70693ed082503361bb80cd150a00043438377166103361bb8b81000203341bb868716620a3c5bd8b1f2962150c5c2470186ee1c045c3437780021a143c78377155e331c32386b1092e2f3c1488d070de21dec3bc838b0af2168c2d48d731b26366c6d58bef1c4e06cc433c09f028e509c4334d738de21e5439a8eae9a0f2f3c14883771b0615146c34ccd867e348a5e7c001155e331c32386b1092e0ddc343878f1972333c66281bd0f6a3fc4378877b0ef20e2c2bc85a30b5217246668bcf111e027c3f58478900314cc400852c99c702341254cc780020ddc3438fb8955f1c041bb80010d0e33541488d8c8a73386c36b8d3086ef000429c8dcf0a72331c00080cd269e072c34286870bb217547d586b10c8e338c1bb828f291a341a29cc0010f2a1a9c5578539155e03340008497198e4d3c1c581cb0d0a17543c787951f564d5c1d986f10ef215e42d18d731a0e3da429684bd1b82379c5fd8d1f005e1fa4432887f028e389c2af874d1af935ce066934f198e2abc7d5935707661e3c37887790b460e2c2a48d731b8a2ffc6f486578476027c32b4fab8e023eaa7efc5491c352abe00086a70f2a3f7c5578ff69ff3078486a4ff7a11237542a38dec9fbf1c043934fab9bde15246fa437783963dec3ca83b306be04c41bb8a970a69331e00086850d0e3eac6678cc7093233127d5c5d700021a1c066934f1fbe1a9c7fb83b31f553fde00086870e0233527efcff100021c04343879519aa1bc439a8fdf199d3fc60008687199e15146644fcf8da61b545a34cab8db2348a5dbccab119d1fde41887f691ab23541488b6b09322da246acb3509322cca3b7cb7709322de2380c70100021dbc46a470180021c043438fca8e031dbc0008dcf0e0200043438bb71fe2333a5dbc70100022edc3438fde9c870e941a688c88e031dbc00087011b9f19143584701800203343b78dcf0e020a3c63588d58c8e1ac2380c687194e1a1c3428cdf0b7e33cc3d18f7b064e4d3c1c581cb0baa19e43ca86d519b219dc3bf88ad17a60d449718ce3185632d40ed87470ed223544678823299a0bf438082b31f0233a26e7c0cd00023f3c34285491b9e072c9a786850baa390a7e3c54918f53eae1248a6f9fc2094413391f694db2ce41488b708edf1dbc5368a6f150b0a445b34a6f8ede00043438b308edf29b400086a7092e1a1c7d58a6f1fe21e5465f8cd9194e1ea41d2867728ee20f445f876f0a7233923b7c59b0db21dba537c00114de0a446c08d0b0f4e06fc2ca85c9111e22fc33b879507562a143b74a6f8d0e32e46628a6f19453eae5368fab1f8e3fc61488d869f8f3eac0008687199d3eae5368ff10522362c5368ff10522125c3d381bf1f8e16542e4888f117e3eac6854ff1892e1e9c0df8fc70b2a172444c884514da00043438549198651dc6914fc794da00043438cc5176f0a447574a6d94da2e045368b43092e03340008fc7296229b45bb85950cee1e9c9a7838b03961a1434385d50f2a2cc484492b31ed23f445cf8bb30a5a131c5db84350e8a517ca6088d69fa33eaca4f8b7916fa235c263886b1c4e2dfa536c0cd1ef600049a78fc706a252c424b86850d0e17642eb85d514d900be04f802e996710d48fa48ad8ec633cc45687a30daa4b8c3bf8bd294db0e2c0e58cb31c8637b46e08d1f1aa61e8c33b86d50efe2fec9718249059629b46b84e4387161e540df8fcf0cee390c84485490a7e3da46f494831bc53f3e2a48dc49f973f3c58f4fc780023f1c3438fcb1f9f0a3c5984fcb963e3f1e06680010d0e3ee400084970d0e4d3c1c58fcb051e32ce6678cc5194606fc9f2874719664b8c7e38bce9f974d3c1c58497186e31ac63181bf27ca1d1c62692e3178e3f1e04f83ac98c3318414f828f19853186617829118c13ee67dc829f051e32e27dccc270522315a1bbc79d0f361e548d2842d064a007c03083769f43092c04680d69ed309ac216806101ad3a9610b81ff1fe12f065e091a103fe473a671d3e727812f0610b820b2269088e1118209042a44da066c0010d0e2f040668cd785222aaa066c0cd17822b3a5e8c7a30da63a925e0c001019a0a94149868719712a16368873494fb2b4c1488aac94ef1e5429c4a6f8f6a06f42ca933528ed05be2d393e0819b00047b48647019a125c35840cd819a2ae40008f691f4203340b78ae286e71e0c1b94a6d84762f023bfc09f02021fba0b7cbd1079603347b480010d0a1e3c33c877f14ee29d453f85bf0f5a05bc53292e326ae07245378a8526723eac3a38351119e29b444f416f8f5a06e404f83a90b2e1724446888f10ca1fac45f940f1c4e05bc2098fab086629f40838143150a15d42d18a788eff03347b480010d0a1dfc9d7935703920e2c99c83510a922ba45738ac715ee16fc38187a30cee2d6a3bfc34717a203347b480010d0e)) (q (ReplayFast.packedGroup 6 0xafa42fc001080a0eb4212847315aa1a042a489990d06265c2f88ca70d0a337c5e98cf50f1e331c61581db10321f8c66c844519da19dc21a919c9033151c6724473884a072c1f4838b080a152467a8ca70f461b543bf8cd8884b0eb420280010f1e19e4212847310be2b543428549132e266467a8bd319be32bc58e87a325c64ebc2df87030fc632d4653838b103233b242fc549155a33d4653809902022cec66c447380022b542a4899713322c742a0886719d110962028472875b0eb42029280875b101414a8cd3075a1014212934f07660e2c7bd832726ae0a5442f8cc70a92329c5e98cb5195e3edc08081b3028a048c437882b19b21fc404f816690bf101415182950a9230aa239c5470a9233921d6c405084a0a54151878f0cf211cc6178f55075a33ca429d2e30edb1eec46243ad9ef6348c6638cb103960fa41c5832719f61e942a28ce70eda2f5c66e84a5013e0eb23b6c7a525c632dc3a3944b19d6217c677876d25c2514a3f7d1fd04a246c23ddc661049111ce2028295054e11cc811463b893e32f2239c425052a0a8c0e583e9071615246158cf5198e329c4568cd8884b2a842a48a00880b11cc2028687170510162398405084911ce2398687101d11ce3dd8a850c760a9c20288530d2200044f88d9b26d21fbca628ef51bba135c5f7838b0af2168c0d98dab1b26051c21a86750936027c0b6886308e51fbe153840510a61fba31dc2a7080a214c000863b0f762a14343868b0d221e3c4f88d9b1b664da433987ef1b26126c3f18dab086a111425892b08fdf36c42a38d9e8f770aa4153840510a62b4a31dc2a70546101442980010c762a143ca8bef13e231746d983af26d219cc6d88d1107860d1c2a0927d1b4a2dac1ae463b80021a1c15482a7080a1e5431d88df11fa27d456c8a8b26d219cc1d78ab707860d1c93e854106ba2dac568440590a61a1c2028bbb080a214c5de82a30f764ebc1c5935725c6101442986910cf21eac5cd8b2713f22efc5b285bf165a19cc3a38b59176e1da23ddc4050d0e2e0c3f7840510a6000415187bb158a072c1f483b307162a14348878f0cf21e545de894517362d2c5938b650f564da4a6285bf165a2d64381881911aa2ed2562c405170a00043f787bb080a072c1f483b302362b145828b4300022cb42028a8512662d4c5bd8b7716c24da415a86d7020e19d487f86c31bd12b1608d82a316322bf45918b210dae041c33a859d1bd229b489047bb8fde000442984050546072c1f483c1177a251459387bb0c6d1fbe20288530d0e2eec2028853055229fa3ddcb2d1ef62a143478de31e96314c3dd440590a637b442984050fde1a1c3488e210b7e354c6b38b2d158a38aa6a9cd4103924ce419381231d051fbe3f781cb07d22a1420288530d0e00043c7879514a24da46a983b30a8238d46e594c510ce13248324dcb8d0e10148664d5390a61fbc34384051a82307c0e583e9071638fc3d186d515e71dfc70947ef8fde101442986871a811fbe20288531aa62cb457987ee9ae3099c132903695e70d1c343869100021e3c5288c1f149e38845798d6726d204041d485bf0246030c6bf83b307d2064c9c186c30ef51fbe20288530d0e307c71f8af302020ea43d186d501321fbc7094d53880a214c3438e2a95e335c46f78d531b960f1c7d34ac5a5c6072c1f48f7b0d164ca44628ac51e312bb633986751a6110162028a8510a600045788aec98a708fc7ae4af18d1e1a443ca8a0f26d22cdc31b4aed90a6151c6ea4aeb8efe31da202c2a910a610144858fdc880b314c59682a910a61a4420293af07164d5c3d58ae9158e2b0457b85bf0e0619cc5ad44058d0e314c5968ab510a61a443d582a90cf21e545748ac715822a3c2df81b302020ea42a38aed15d61324298819d032a0fa42028af1256a168c57b8ae70daa1dfa7eec2a910a60004486936898a70a8c4298c5291ab168c266945b0d9d214e000885311aa2a1434786910f2a24cc9b4908925662cdc5be48d58d0e214c5c18853055229ca429c687101e0a9c7578853150a1524348868f00021e5450a936911aa378e7ee92e491ab09ac84492b311aa378a429c54910a53f763438fdca0d714f45d848a784fe229a7efd499292d0eb60df83ad1fbe165c9e4802e8fc716943f150658d9e14c409582c8a0c7152447449f593ea243c15289f293eb0a9c15488fa91fb23f44fa82a5122123f615382a911f9417e47782a913112be60eb81d503b25192551caa315f12bee345868f0f2a0ff4597936903aa0c92552cafb05460aa45525055873e4d427d1c6271f45383630f86509afb16fc706874d1af9158e21a814b0e9a4cc42b184bd05661f42823c13109920c948d28e62a07b069406d500f8726030a806c4c90a613fc60c983e89f57067408f4ef58f1e16a437487789bd31a5489486991a0e449a6eec78f0ef5373e85793089afb220446d4d739bba0e6c0a2945c9a0f187c3264cc786a23dea2a6c68d0a99327e41f882305fd32269478ef5250d2f3e88e84e322251f8e26687e28f771a443ca93690f761bf25b5c1e902624c24366832496c713343674b37899204be298852d025e10b259ac3fd07f214b2597c1d907fa1b342f84b2d86a24d4c0f488a695ff0cb46914a8583ae07547ae4a6d8eee1bda49fc37505912356264852c90cf13249844701927e) (ReplayFast.packedGroup 6 0x24020f3c05503cd2a6e2a48b92951f265c01641718f6a05c24fac9f516cd2a2e07d84dc94fb2b7456d4a1391360d72505ca0119e614fc6754a018a92150467449f9a15e3bdc28d49f5868e342a4f8c2b51ae5265e3ce879b01e63a7a110c159044124f62d18b6e91fb23f449e498b942624c42a48a0a87bb1ebc1ee493d9842390247ecc211c36308471d40fd823603f232bc6571b01237e57090cf20d62eea46ad2930d324a4242fc85f0aed22b633893e290cf1b0c1664863816a123a42fc575099e16d226ac4d50d9d214e0e281b9037e2c0a239cd2508e6347a427c661049d20e634b84b090471824683481f8c16341a40ccb3f0fdf226c3be47ed8c4e10a23f1c1951f051f465b881b317dd1dfe299877da90e52423b7cb671b1615246c3455b8ab64224718476d869a0d045a145898d86162232bcdc30536331231bc53d1995167e6c48d87093e12946c7458d8b42163470741258f3a1e3c3cd81248ac7197c2244409816a12c21b9c93d06e62a72202c79d0f3609fc1408408875b449481343778f3a1e6c3dd8ce3262d0dce24c8a9a80c3018421642fd85fa0a4c7c842c58cc2092a147c08f035d04969c381fa805f00bc2028125052a2cc2092c02f170600bc20281251f95095629e8ba0824b1014017812502d32d9c1488b30824b05a42028377269e04941d987bb26ae0004663838b005e2e0412a8b6116622c1432b8b4316a608ec15a85970b46516c8f142558cf224d449b8aaf163a168c26686e928b61f420b4c02f21122e02092c02f170a04942028377005e2e1c0e586830d0a1e545c0876f16ee14f47b48b311fa22d0a092c405024a4b8c3dd87270dee00bc7e787ef211219dc5c841258b6a1c9c37b802f2112046c5d28b0f0b3e2d2a061cb0f020e2d2a017c02f04aa0a441d68169005e0eb4061812482d3213c6da4125a12238f2017c12504aa0a446c5802f080a214a017c1250d0a09541478377080a00042b1863718c22f346418f7b269e348c1af838b02020b141d98c9918f6315404f8597005e126411d81450fd205a44178372858b262c4c68b1d0d061e541e08c99058a14fc8238c8e8c6f049412a829106ee101431b877d269e0ecc3b6477d9d5e36c231bc12504aa0a446c585630d021a0c3428377080a00043ce879b0f2a072c9a78cc7078223140eb824b06f200740128027011a06bc58e8b3702651626597851e8ac704947148dec824b000409244c9833e0e22212c3a9075e345a12ac3ad080a109467b82550a924102212c4c904aa101466985890d0a1014000878f084a408c3d781bd069a152466c863707ba2064421883b107220bc4cb8cdf13322f4c58e85a90fc61ba4676877d0ac60ed465a4637873a329a212c0010366408c3d7834d07460f7442187f10a9220644cb8999163a0e8c34086850f1e336431b8cd90af2162c67684cd275610922c4c4050b12334a3a3c195207916262028cd500021d1c20287a30a9232fc0de83a51c8620f445f877f0f1e33645e98997133219dc58e87e319da1624a2f477f874a101466c8ce50cee2f423a3c4050a9206cc65f8cf50746390c42187f119b2168431bc02f194d0dde31b8377052629ca31bc40506ee2cc2264c40519a50dde20284c90c6e1d1c152854906ed1d1e20284c90c6e152453e46378c6e2ac41528cc28c6f0a4c1488ad68993101412a838795c60a4c66942fd95560a8461341258a92049212ac54901860004092c6830d0a1e542a38637025e283c6ea8a0b09922c72061c12526ae030c14783ad080a3c6c7bd934f064e0e2c1d98549192e307c6a08d7f198e08ec0a28d67056a1f24a55836e824b1d1c20280c30a9204949a78f7b064e095417e92e31a3e37bc34286790f462bc217ecdef1a3e0e2c5fd86d50f461dfc6e04255a69e1a14340828f00021e3c6638c3b193631fc4c189850daa2c7412a92e30f76314411d82fd0fc631dc2228c930cee32ca17ec6f7070d095664d87a318761b541c58aeb17910496149828f153e1a1457485bf000224344858b1d15ee1e8c33c8ac1068e0eac36a8125158e1c0c12a8b5b25c6099c56682b5299a207c17e425595821b541d587a3151e1dfc573412586a2049412a47478a92030c14783ad080a2f5464b81cb198e0fa46b3838b1a821d1c9718d530f7635fc11d80df1e511d1e1d68e3f0daa1e8c5798c1e88e716542bf8d2a870f452c132906c857f12649f24255a6720f9c0e483c0824b1e541a882c52672065419040c3857e4d5c1d6840500021524678899713322f4c65386810d0a1a0c2f881b3068e0ea40808cdf0b7e030c6578123024a2ab49a783b3196a3edc0a2886f1056209c3f8882102ce099417d4125a6ae2f4c653810107521e3c04c900f196a0ecc1f4819327060e1c163824b002a045c81740c3880a15241d68cf10d0a337c15f935717a6329c08083a9068e06cc00089990d061a044cb85f10f1e1e540618aad269e331c1d98c2b0f7632d40ed8145024a1ba466c809f02ce1fb43f48823105e21fc17d856305662d8c676412582360952061ccdf0b7e4d5c5e9810107520d1c1508c2b06a24ce41f3819507660c8465a8b2f018604949848ce884ab095485f4425889215ba12ac25521a10afe20283ad084a11cc56a86851ef60c9c33c854919ea2f4c66f8ca70f464b8c2df8cb5078e1d1c42f8caf1f6e))) (q (q (ReplayFast.packedGroup 6 0x2f3e5e784f909ce4aa279dc1bd038229fa702cc031c0a16646ff4efd9e763bf2214c5c30b8a10a27c8c5d726213e0e29294e89e773e741338f3a9ed3129471f44c5a18645dc8b780e509e21acc2624bcb96522f2c0808c3c9eaf338405f80669eab0ecc9c14f498e1614b276fc6ef0dce17c2214c6230851056e0ad8ede9e67072c1f24f298c12193278dc1011a6d3c6631194f29deb1834206416f82de046a76fc15700593a9600a8f329d3f067c2bb478582ba1e123abc7570eb617c2249c0b509253a0e57a841e9c934d542034e4390fa215a720c51319f538fe3d885c88e3b071438e4a7d94fa2b746e084a11b7138f63dd8e61102138ee37286eb0a9938c61e8870d0f4138be37f87950616077c145440b8122102a710c4af01664bec033c0671c4138b6322863f0be138ae38587369c534afc0fd4e218c5e10b270dc7130a6538661bd94629b571a1c97d8dab050d380e2ef85d70ca537f612686650f4137a636382ca8daf37a451e8a630dae26da6f4ccab14761b544d44de39f7a4bea6eed1212226114c88d4dcf803a02dc0fc92fa99571b4c6554dcda5ea36cc22446c9a49e48ec22e907a8d8b1b2436287a09b97381469386d51c0536ce05b92f289d342b485b90a109d242ca6d5c0b70499366e58d862300c2019c97d4d8fa4ae4b648b14d8995b6318c0358b768d7b1afc35e87a09aff08a461f4d7d8eaa0e226b9c7090e0e17c26b6c4bb28812a5e38b8a969acf1c2c39a4cd98dca1cd2314c70b0a65086e66c86290436083c8964d538cf6044268bc62b0f41328643a864c8db3345c32a40cd819a1b623f6c2c105161a443f64c87a99200b49d3805b05151b666918c870db23282695c1ff04264712146c1d50519345e11786250c99345668a839d071e342268acd6d1a1d140e2818d0b074a3492281c39d1ead13f627e922d24a2140c8764cfd89464f6a66cd21b19b2453a67dc049081d0e861d087a90ff651da67bc5a90f0133d63c786aa99e31e3c67286aa99df373c98a4a978262226c9848ce1152d33ae3c6873499d348949114ce78c8a18fc99d4ce58c82191c99d400b80162c32088c7b327e20f6a085c0471e01000e088800302152d6e31186508c770a6431d4b5196b62d42497c033125d0aee0e282ba984323146104c558cc231522ffc6070bfd1c3e387900c8f930cec3e449258cc2392201bc037124905be3a9816e99031c5c6404ce18c5e469266ec3b528d1155e2dd855681a30ab4068486d8b7e21b2314d1bd0402457a06ec62901b9336e242876699b308148da4c2985560a6c6144cd5a43a484c237907095372a6c70c4cc3a13632c6658846108d2113c84c4bd797ae33546618d9699ab0d2c1a78b6895372a6c7094ccb8e4a1ca492a4cc386922e5265ec017003e01fa610d13b1842418412c907e996f08148df4cb58c3e182c3284bb198a62ec4858825923452e865d084f709f243ca659c65f088932c6658845108c64a8a658d09f089a42aa632cc6d18d612946314bc197823192657c019004201fa647c05d0ecd320e68a910f09f2138c88f408b811638ba14bc29719b51226313848904d502862c585971c5900360b2810f001a028263dc6030082140c9d986e289ff41f4102905889fb13fc87984fd21c913fe28084ff246531968ac9243040a46ea630c29719c1313e35380d89763314c8fb4ba7828e0514627408b81162e9c5b5c5371761022e2a2808a96b72d6c14b82ab19e12b365668db08d431ec49da86a08447088c5b5483981b23b9c3f1883896a32d4462e48bb91760f8262ac6291e91314e629825b20d1314e8268261228907762fd804f03b9310e5908c590666310a617cc53230630bc7f24c5398a630bc1008ff298a7405c10191c6985f08641069138984344ec12d9060983f3194635849f18d92b1e45d93dc956f2b1c6e148bb91762ada12bc2571f5d088e1118ea51fc52fa663a853f16412f5e5908c7b069a31625eac2191fd12f4630292568bff17fc2fc91ae979b17ec3008607255d2ede95e86050c0e48ca5d0d23309f643925b5cba120022dac7ea4ba197424cdc8964ba1843a080c8de4b6fa002086c7ea4b6b843a08147f44b6596ca40747ed82051fdd2d965b2918b042244c25b2c203043a47225b1cdd71b92127c6ea4b5b9b5e0a6465f4b51992e0a6c6154b3b9bbe14ec5c04ad595aa3702597cc6f18d614f46344b0f89323732558cab11b892bf66378c6b0a922c7a57bc27f0589077601a932103b92a3e0ec8a8e9517010428192ee8d9b1b345454af38c020772578cfe104ce42c41328fe095d745641399078955f2abca354ae99b0219d46c44ae1889e1184914485390a62fac1cb8d6a955f4aec8ed825722c11f4655787d095b336246c084a51b0d2b5e2c08dfc90a70e8c1c78be88fa3214c3e84ad5a58237aa21cc1470b0210e2568d0891fee2e02381c9c71456259c50f89df148a1c0c2c58d7c87c31ecc1f04acd9b4a15045b84ac7893e36e2562c335069a2d5255bc7b30d41095676f8b5104aa2e92558c54916ed2abe42981bd036e2c3a556c0fb0a3d265e3c78155132e0e2242fc3fd00360fdc01581170a3520de06285b0905b055c42f44cd899a16d23c5c65f090611120c6c3c70e060cbc15a878b105a20dc437818d06e12aae2d1877891bb33f495088dd08e211b49514a9d8932) (ReplayFast.packedGroup 6 0x32256dce83010103265e080c908c62b6a26ec6c509b9408e25786b09d073a0c57e902319c23fbe7f78216a05f18ac38b94f29fdf09b47f74bc5852a2f126f9c1b90b0237ca607c57d0b2e163c6075027816a12bc06d50239d0619547b384af016a3efca1588c49e9b3d34825803d23213d3601d804321313a0e7418c25079a23147df8d2b1e9a017466d8ec10f4219941254d2b8c561c2ca794d058cca0dec1274cfb99f63414695501d9f7e1122804c05d28fd3a0e7a6805d19b612bc7b386aa842f085c0ff8e82842f417410b903a9e9b3b0402e8f4d184a0f340e583e9182e1d1c34b8f67201215a421687670e6a17542f087a10ee61bec062935f06f623127a6c6ad191f1a14647431986323d32588cc131622041c5a6500f838e036a806c70d297539ee2eb8e7aa01738643d0424384861a2c9ec40fb81f64c2271ac5451c69132e2658bcd825621ca221c0b9088517fe5e685ff232e17d48ca4ac38dca1bac2f844a79a82129c5614fc7a6b64bd246ad22511a92c8663b8fc716414026315870b08614016439835e9fdf3fbc105821722713fbe8d781ff23a13f5e3868324905b20b42d84f819f0244cc10591949f03085c0ff91cc9d07082c8294e41893a31fa695ccfb225e082c8c04cfb842e34aa221c4431021314e385873a91c733ac3bd48cd81660a2a45ec0b50d0a12bc40848738e1614c242ac1471fdd205e0dc85810b9119ae33a84a50b2e1a8232ec7351c761bac9a646339dbe359a2fec38b0bfa098c13445fd919a4584137907e8ba71c5c7c045d1a41e0b848794567a4ae420413091dc872b0e5415a94532956510a262c507201910de9bd863c883b06bc06a808087eb112c0e884368573198c2b3844a847b120403341d188164e6c2234095803a111a043c5e10bb21932007c46f001e09cc8b3400f88e2003c0438cfb0822144c3059276801f11c404a80870bea145c67d85130a1a49e40079272810f021c13990c2801f149430a83f10e42139435981d1001e00242118857000a215445788a5113a19ac36d4095810e11a422e8471047a0ae404a92711c8243ea15cd0f71c8249a211ed26d1c8243e204ac8170902218400980151c1610b2043c45d08d2021c00a809510c2409c048823d102e314a11ec27322d10256139809483a31acc30a85fd0a4a1c84261887310e21ef445e8632812b0ae42fe823d204614141f8808709c211748b7916b01ca1acc29280950122130c7eb913d10ee53b40e8865d0ba618548b942b9847a408c288827322ed058e3068860810f08f422e8471083a021c282926d0cce09848f140879d06021c471916e810f058c20e85d70bbe08f4270845d08e2021c4308013012a1314216848124da14449374095827203941fa8039009e149415c85d10b9e108c42d87e50fa60044084809500dd1316934851124d5021e0b180e5083a08f4270803908ba1acc1399005010d0ae609c80e50072013c29284c3057221ea043d16b22d2199c89e81d1010e1312802c5d70bbe21848b580131f4f12042164e8388d23e9a262c3f5009e1494008887b0985058e11e8471083a175c26285050a22536c804816310c11316a6d900a883b107411e90230a0a11c422e84c511c70994903441d883a08f4270846908ba11c40728e8324da49c4225844929b6154c23a8481201649a4027852511c53a0e2348e831f4f09cc8b64e83847a1384288841d10c2058c741845d04e645ac7d391689d07039422e804f04e645ac22584490a4a154c23a88e39d06130220ec45d08e2107413984c591c645ba20ec60b0c1a03fc234845d097a09cc8b5916d0896112440b855308ea45cc8b4916f098a1854292841d10e5238e8b888e322d508f611e8017081d08f680e900504790ae63f287d30212026c037423d857201a407f9363081a3bd4207823d04e645ba802d023201e1174802902784e645aa811c47104e645c280ed00f08ba11c427d84e7203a408c8028ef524dd408e77a9278a03b3bd493a500f8bb2103215cc45d08e20ae220ec8550839403636090058aca137215cc40d285a103c2eb900b200a005415c88e32011400617182f505f243d27fecffd05c20bcc9324ffda2160b6c8804ff383d20a2a45dc5930a4d1fd609187f50f910e6e199829b117505b60a2839b02d93fbe0dc85811c7e50842af4e3d848e02e471e4fe98a2229b27f2c5c328253f8e2f085d90ca50b4636382d09fc3138408d84fc973b0abc2518ac69597027c5654b9b87aa348c59f94ce8ae31484471851e899f04c438b9315064a07a41b1415782ae133c2b844f389ea13cc8794b8997122eec5c8849b17352e265ce8b8899fb029c67e4fdd8afa10d42b0c5c9284215826e5c1db1fa93336033889a99570b948b14c798bf23ad262cc3ab2549053e3d8814e851f091c046828e985308041018ffc97ab2f548da4b9586a624de386873a8a73372c6558538926b24dc49a802c88cf119c6668b9488cf0d041a68b4488cb119c232909e88c32da46a4832d1a190a6632186490be10a5e14b8c5919760a646ca429798520a5c63c445f88c2117a7edc1d71841211e1a588468c9f178c2ed864e9fa3177c2eb864c851b075c1464fcf913633846404fcb8c960d5439d4fbd8e1a0c827dbd41d02fd3ebe58e86aa9f4f1204224445f87fe2384231845f21693e7607580450239)) (q (ReplayFast.packedGroup 6 0x104c2f585db0a6a150438d86f5099e11e4596856712ad11e61a3871b271a11e44ba835f00d6076c7ec447987f20ff4731872300d611e2391c6d50bd600ac7f383ab03b640844a8817d07620b3c0c444cf87f20ff44e88e63099d15062a086f3965a255c4e6864f839252ba2a0c53508264e342a0806b2732193c4a845418a8225444c6864f92ea07241f545418542372a29ac3f907fa25544ce81c91cc626ac2a083eb1a45133e2a08a4282bf15044b140d193da064c068815e88f315044bf41b58a82348a0c7c12307924faca30416d8b7e24e20afc4131436283c4ff81b514320ebc04c85790942234c44787eb02da11e41fd83fd13aa1e1450340d182c227b40c9841302be0264379938d01a229444a28985055201ac7d840d18826133c379938d143605840af8a2f0de602640da85790046178c29a83530c9e13a42e4888f11261fac3eb88b50e4603441d98c8f031e1f7c1d4822312e103460da897913c62764068935c8a6b17ac01580270bd214d2379c5eb0056009c2f48b2d0a6b0b346478534831f02640c78fb5129201ac4c444cf804e17a426783e682bf009c2f4815f26720f9c0cb83b3049a4e920afc5eb005617a40af8b2d059a323c2c2415f804e17a41fd83fd0de60fa41d98775049a057c74f93a48de71a1c1e98197033625f497d87a1062e17ba209c4131219133e1d985348827009c2f485350de624442b380230bc60fec1fe87850826223c3b083e907ce065c97d84cf0fbe323c2d844cf87ce0d5c26747618ace23ac50d89050766245c54e88d28827159c475876107fa0fec3c28909028e15e43f584128ec30ea447946f38ec223e43d885790ace23ac0dc8a1b120a127c2e4888f0fd61bcc39147618ace23ac50d8905093e0ff41fd87851212051c3d885790372172444787eb11e615e41d4841388261bce04f89008da74b8c6d54567804e17a4141d2e30a69064e4f682830326133e2b3891483271b4c34383d3004e064c267835711de4e342f792fb222a088c0cb81ad0e621072267c6d303261a1c01185e32672065c97d86cb03f1064e34383d30bd600ac2f483530e1a0fac2678193032a065c0cd94451f7a4e943d08f8706ea1d82369ca1b120a244448688e9093e06fc369883726ae4b8c9d78909122e23e41c5874d0afe523a369c8e90a8a217c4834567a0c62432141c9ed12be4d5c14144e989d229543d88a5c89d31eac3d68a50850713a40e494af076e0a0a2aac0270bd20ec429ac24d184113a6999883707a617ac01180270bd2178c274868725c609343b08dab25e607e418b93be89d320dc2748a5f154a14d433a8a2489d320dc27483f707f61554150848b1441155641b84e9055a19cc29ac3f707f60ff491f924b249e4b2491844e987f60ff44c489911302417c339923f2496155492743b78bd6176c1fb83fd0dea14621cac1c9076e0f92141c6d3106e07242f58023004e17a42f19357072a1a1c9719339049a1d846d58f9f25e607e40cf81ad05050e569ab86d3106e072401185e3072a07e41f584e8872b009ca5685db0bd24d5c1ca86d30bd61bec96683b1049a26942b34395a6660c9c36893570da620dc01580270bd20fdc00d83f907fa1b5c1a992e3023a17bc12694ad1b560a1c0d287950a6a269427e89db135228dc4df8a3d072a28d2369c83703924d5ca5784e88b0b4eec1148daa89d317ac2ed86f307ee0fec1fe876711ba28745128a230b0a1b4c95b84e904da49424afc95f13d928be25084ab145d095e7da82571f592b6e904925105c645724d2c2a120bd25f601385e90f1e1d5412692f282bf00ac01180270bd2178c6d5824d02be07e49d28197035a069499c8283862e0a0a4afc3f707f6237456d895f12fa4d740ed89a495b7286c1fb83fb15b62374510868709661ab256dcb2d15b5323e1d98ff127052b6e2f5802b07ee006c1fd88dd12be0aa404c82cd134a41bc81f82e1022e40b250dc69107f20fec05f8494908f1c2c59a483782a651123b3c3f707f6237450d465d8a9214fc32e8a3b0e1628d232ec53f166a28d22b4c0bf25a9133e1a983e688af0d4c3868321032a0faa16ec5d50bc218fc7d740c99d822b6c1e980c9191e115c3d082dd26b63d9c9dd44578c5640bc135929f26b5107680583e885bb323c20e866505b90dfe78f845685bb323c20e82dd07a63b041bf441da22a3d5c979437f9eae4a7c0988fbf049a39141bf841c85bb0b049ad85688193020456d80c90caa3d9c9ad82dd2715032656d805d0192037405980808193032404043f5a212463417c929c8193032494f8afd05bb3e046024217842e0bd47fe4217842e434c16f90c2842f0b7417b917681bb4d6c3b3828a81932b6c1e98ec107f203240ea8f5700ce0b0431780dd253e4e6c817813101023efc29883f50cba0a8c10b81cb099e0d8c8578e83108e3f7a10bc3d3106e085c2674837863242ba1fac2a301920b0494f8131205e14c4033808100ba01fc0238cbd1f7e2b6c06e8f5707a63b0441b881107ea03142b54837858204c48178ec1047a035441b82c1026251d4033939b07a637f241bc83711ba370a2b5c7a10ad6137281bcfd31a4520de41b85b49f03072c1f54e8387a63b0414f8db5039606bc691837903b609a210bd00b269d032656d83d31d8201749ad87670516067c0cb80b3278a011c10b8f81096a) (ReplayFast.packedGroup 6 0xfec2a48a45145610d47a680ab092e12743a3890c8157051c2dd81b307920fb40548883110a222441488690ff25274a0780a703be26649d1890c8153051c0e988b70aba1e2407494e510da21ec05480ab002105b60e983ed07ee0fec4a2894b128224e40b687ad0372051c24c8435102e3d34446887f0f8e157405480ab01d21efca7243dd908e009c130c261128a0ef62a1894a804f0fe459a879507f60ff429781a5092a06743c68577061a0f2409086ff108e15e40138945123224ec4a58941127205b43d685a9093210d44a78745298220ac451867f123a034419a8e2e804f0fe41fe852f033a2cd43c6830d108e0acc2f585db07ee009c2a48967147216a437a89af0a3e0ad40be838513bd009e1fc8b350f2a0fec1fe852f034a12540ce878d0aee211c7318a3b14aa25a45248a31037e16a40138499086a298c446889910ca2114a07899b1736034219cc65d1275008e507802305ff281408cc53f1265008e01188471429009e2a281bf0cba16a45118a63093252ca011c11907f20ff47318b350a5e06540d283fb0f2a12540ce878d0aee17ac0158023004e006c1de85490a86250449c893b05fe24640bf89350a2a0b3419c892085ff15e40b082fe877b046459a83f907fa398c2978195034a0fec3ca8495033a1e342bb8579128a2914515854714720bfc2f5802b07f605fc50f8515059a26bc19cc43524de498417a916a861b0fe41fe8e6313750bfe17f83f907fa14bc0d283fb166a1e5424a819d0f1a15dc731854912ce271c5228a2b0366051c1e487c9067616ec3fa8825015a20ec4cc80d107460f7217fc3f907fa14bc0d283fb166a1e5424a819d0f1a15dc09086ff108e398c291802b0046009c00d8941124e252c49c8919128a24d424c81b9028e1eb421a85c91fba2244446878910522194437830d1c4e11ec19c8bfc84c3211c2a38a14823315e41fb83f907f60ff41c5811904c2398c59a852f108e1e340ce84130aee0bfc3bb851f12760e8632e8a3885ff17ac2ed83f707fa1bd428f89bf147624ec51b8a3d0dae1f243a287a30ed622fc41342618232280c015801b0ace0982141c21503fe3faa0b5c1b7028e05aa130c261064e268c2f580230bb6178c00d939d0da21ddc37a873305060ef417f83a106ae07e42aa85530b4a133c4bf45538bd6176c3bb86f50046006c48d84cf8446133c9c643a1871627b41d08a3f1386510c412883b110e291217fc9a304c24e7436887770bd6176c37a8283064e17a42f185530cda253c36982ff13da0d5c0ed891a8aa7268c130939d0da21ddc2f585db0dea0a0c1de83270046178c2a980d113da07ec1ab85550b4a258c4bf89c1132a04047fc45a58bde04044ae45538aa615e417f85a50c390ef6193857906a627b41d0861d077a0bfc4a785a58a7e29621dec9410a7e29121d0c3fb07fa1e142d283bc85ff15e43fe874507422512141d39d0bd6176c3bb86f50da20c9c1c5857900560fec1fe82cd059e0d4c3c289ed0c3a0bfc3b0853f148a0a0c52c42ff8de625b44a78a4d0202051c17f903928c11bce379874512ca25040808c9f0e551bce3d483a10ed6246446c88450e5518762f585db0bd2178c3368a3f14860a0e3a283a084c3268c2f585db0bd2178c30e86f30cda17ac01582cf06ea0fe43b3828304c21f5c391825921160bb48184723a3d20bb486c426187fa1494391826107fa0bb4819825921b51d9e2f5802b059e0dd41fe87670fbe149485991a904b247e23efc3f9214a466c12c91f28ecf0fe43b387d705de422c12c91e88faf0fe48a1904904a645523b3c3fd0a4a1c8c1778261a09e451c13091a68e470ff48bf908d04b247aa379c9a307f20ff43b387230da614543eb82ef0de51f5e1fc83fd24ea149493547678c3a17ac2ed85e90bc619b23b0c38b0bd600ac011802707ee006c1fd82cf076225044a78935128a27b43a281c519624f92391c3f907fa17bc36982ed0de7496c292925c8da70fe41fe916f0a4a45a230eca050a7e283a2f7c3f907fa43f429290f6882705f4209411989c200ac1fb801b07fa17bc08c8c828bdf13842f585db1e0d068e0d187a08b0b145408e456782fa045a141c51505051506386831e8a6b05441c044cfa96201fa209c02b0036045a141c02b0036046210dc70d1f95079e3c68738832718740f341898f1a1dea0afccfb0435034606889ed1ef6064c059818902be0a2a0c9c0b303120a2c00d8f0126510626011801b265201fc0e583e9184210143ca802b00462cb459a813282bf089c99440d193da064c068815f0312257420982831366286c4d384a326ae26dc154867309724912141c5eb060200ac1668a1b004e17a42678cdd049a12dc14144cf882615e450d83f707f612dc6618a21143e31645124479a0023ff20c4c3010d0e062423c896712a224642a486cb12d111e62f481c925c64ce46d585850bdd062601185e90bc607f40fc86d30046178c0fe81f925f6065c99c801b0bd600ac166841312aa24649c6835f022e01ac11187330311057e06889ed02be064a141c3f707f6330c5d88a1f15ca28820afc0270bd2057c141891882bf104c23c815f0de64e3429a854106a6133a2a0c01b00560e544aa811712a201ac1a18fc91fb20bcc17c90110eee406229ad35712d1057e23c83f907fa133c731935702bd133e9ab895688f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7640ea81d72366477c8f38303139e0344530834d129905b605383cb03b207540eb832924b247048f3830504f20642068c1d903aa0d542a0407d83b207540eb838307021e343e54021a69e0f9c010807d06ae17742f686f501a24ebc4a983af04a103460ec802900324ebc08b821704a101f6010894d00fa29842a48a5680fb0d5c1f34021804223fc0b6897a8043285c00c802100fa029c5d681d903ae063406882570742256404c88f681a307640eb80d10032008403e818d12ee372c4cf418d814e075c1cc823b1fe905b60358930814f264c0ea81d71eba029a093c12707220ea44ac4127933e0e5c4a940a7814e264c1298567096d029e4c9818d014e2a14251825f0942159c48740a7831a0a0c4c980a703b207540eb8a852992445414288ed0cf21e3c487819f032e0e2409394af11ce1524489412791ee075c47d81c5054e0e3c8ec915904b62b1a053c283132607640ea81d72992445414287950f1e067c57c8389014e261c4bb8973024e25ba053c993031a029ca64879515f2075c0ea8285032e05b44dc94af124615244e5416d9326063405389eb03b253243c781d703aa0a140cf8389032e4454a57816d204a247a0b6c1d902da296c09389e482db07642a489471252049e15a82a92409029e0c681c3018216e44c9825303aa075c12e80a7055e049c2b7816d29920a143ca867901462be40e089bc824f264c0c6825d014e0abc0ec81d7240a0d9c8ec40a786ca0f5412f85670aaa029c0e181d503ae532414287950cf21e3c0cf81a515f227240938333128d049e3da83c5110e1c74421857910d611fc23e8417086614cc2ba8a41148e1c14093855684bb264c0c6825d03b207540eb94c9222a0a143c784c913c1097e12981d503ae4454516425d8386094c0ec82af04ba4f440b689d702ba289c2c0857f12c23374519416d99fa05b423889fa84bb094c1c5828d13ae075c12e87db04be09c48a2425d83ae09741379144831b264c1298a290506260c2b38a4f0cf616fc0ec81d503ae2a14a6482851216128c3ca878f0146067c0cb8af9071227144ee83c9038227bc1f494af0716250c52989ad03761eac0c682b523c20db43fa41c1879207640ea81d7055e1ecc0e0920523b246ec1b4836b060a0c1c992456783aa075c88a4283932607540eb911505050ab66be83b88507264c1298a850aee0a0c251890f094228b2141c1d9132653243c781d703aa0a140cf83890f2a2be454281fd00324ef49538567055a23dc47a88f1056a0a0c8b6456783b2243c4f089c9128e159c4d8457793262a140fe81d503ae0064527890b055a128c9de92a68acf0ad403590068947264c12984a30ace242a251c99304a612ac2518a288adf381c9e88567893e240a2aec9f70732274a2aac9f3071e2782146c1d903ae0e041c1819f0f1e0a322a9d05b2086080c7d94253817e1a44146425183ae154c128904504a64502128c25104ca419a2a9c1d728d515463f5883d07b1148e94c918905c6498a28dc4a509d3165c9e844cf83aa46da24ec7a50ce61da21d0cff1070105760ae83a088f70aac31a83fa88731c341ac443586ae0202209ce151bf2127c71243fd8c4a08ac9c443fb838a127c1fcc67b07190fde6f7858d17f50fb630b85fb040a18f21efcd3709562af21eec4f321d90f6e02080e5103a101a1dec7a90ff60f6a1dbc01b0eb21d7471643a183b2075c3af8388872b41dc914846f247d0e363d9881a870b163c2934339900a0f7a186cc2917a90bfe386832284c31d0c3a0889c83a7051c2c583a31595053e2e3928f250e114c94b4121820210e2074c6850d5503461d88534805731248ea402786860d3c691402381663fca00dc02b07ee006c1fe802303a6034419c851b01fe045c1fe802307ee074c0a780d10672146c4238027076d03460e9814f108e03a2013c14f108e0fe41fe8e63004617ac01583f700360474166851919ba1b440138327072a2cfa013c1d307f20ff40a7852f00462cd43ca83fb034a12544ff878d0ade048437f88471cc6009c4a589cd1492348c4f381bf02960ad4184882b104e24ac410899b0aa20e34068402783a60fe41fe814f0a5e008c59a879507f6069424a89ff0b7e1e342b781210dfe398c2a487ad124e2504490892d07921d3415a886f104e20a441088a10aa219fc1c6802683a70fe41fe814f0a5e008c09088471cc600ac1fb801b128a29544e3854706760e8428c851b0da203fc42e81d314b2045c4d78cdd13be0ad44378827104215441c6935713d9074e01183fd07ee053c4a2884714aa151c1d085190bd6176c754416d8cf62e720a7c2ff141d04660a788b881d315141de40ab896212ec054c0b50929008e50781190045009e068891c804727f41fc8a05166a1e541fd83fd0a5e069424a819d0f1a15dc18683c90242211c73180230af20fb41fb80ab09d203a4013816d0366074c52a8a49146229742528817086a22347a6887f0151074e0d9816107f60ff42bb82b307da0fdc2a48a45145629440a38435093619ec7a680a90e0622241c287f3071651844d740e9908e0982055c023140a0f740b083f9166a1e541fd83fd0a5e069424a819d0f1a15dc18683c90242211c2bc83ed07ee16b4270816d036602ac52a8a491462126421a8f4d0152221443f8869111a503c2e4899b0f6a0342055c12107ee) (ReplayFast.packedGroup 6 0xb562e1855a857f0b5416c8f6284eb1f6c1e38efd1e7a170c13a82ed1df21b7c09d87ea84eb0f1c77e82bf1d623a3c7748f0504ea3a1a15fc5c30b8a0c9c3cb81a90e860c8c9ca83210d860f1c77e8f3d0b820b9c3fb856f0fea14547658ec70a4a32346488c7d19162c940df8745057e31d22b7c3c71dfa3cf42e187771ee23dcc292856e8fef0b9c2e185c5064e1e5c0d4874306464e5419087db00160f1c77e8f3d045607a43fc87771cd63dc43fb8f728ff3066c99c86c30c120f1c77e8f370fea192c28a90571d6d1d0e3ed800b078e3bf479e85c30b8a0b4c3ef939507fa1d0c7658ec71cae1fde292813f16f91d0e3ed800b05a61f7c1fe83c71dfa0c9c79e85c305da3be436f87430fd714945be47df9d660bb476b47db8fd61f6c1768ed08fb70c9c3cb81a903be0c8c3f587db078e3bf43f987771e7a3be475884e702760b5c77086c3059a007c3fb860908623cdc778871b0fbd1fde19387970352077c191819b0e76225a3fac7970dee171c39d47f38fe63c241788eb08fe70bb41778ed28fd70c9c3cb81a903be0c8c1698739064e1e5c0d481df06460c9c0cd88968fbf1da472190a885a70c9c1e38efd10ba3a3c7a18ee105a63ba23edc7db0fbe3af41738ebe8fbf0bb41798f648fb73b9475882e91dd110c62e185c508610b661778ee085ab0b6416a8f088863188c21847d78a4a1da457a94e48f970cb46a647c78f8e0d0c19e8b668f8f2c7c19f8c568f87011408b47bf8c4a19423d5cdef0e922e1a3d2cec705c23d4a105c20b0c791e8e7cb87691f091e4672e8e750ed3149499143678b860d9c597465b8b82170c144865b0da63b2a3b3c5251bbd1d5e35986b50eae3be23b0c5c30b823d7c32d8f968eaf2bbc77047498a7e3792105c20b040a3b723a1c139027639a23a0c1df1e8a084472d40858c064ec4042472b9eb214947a947239d5a0b8c748470585362b1a37fc1bd172111162158ef0878f111437f8dc0815b0f1c05687f728011bfe22285790b8617046ac87030dfe1e443794703a6862e342a28dfa8de71bb43bc457f8de630342bf8c068dff21e429f86fd972e15fc5c746f38b02166470846d39f360be477c428985123b4c75882e31d750a261448f6305c23c222bdc57b0b262b5a2bdcc070af6300a33fc04d009e3c32222c5c50b8219fc22286d28daf17dc2fd8f088cff19fc369c6d31d56116c7c646d388e21164750467f8bae17042e28447262219fc7be84711d3119fe235846d1d5519b62be8f688cd7126c6a9465d802a4bf2319cf7b1195189e3138b9f0a7a2e62313c53f1c3d187607284ef098517c630487331e6d10063908401109a212c45787bd1c2d17be3ff8af28bdb11c491845eb8b2a4f422f4c70b0e71178e81f906f05c642022eec1d504661ccc11740cf8386033a297c4c70a5d176e87990df05c643022e3c6090df516ee68e8d1f0a6e346a2d2c0650e9116361538ac68b1316547b44585870206022bbc3d9030115d60488667049515be646948d0dda32142a28b2485cb463c1729164817b02f40164171894a05c22b0c7770d82393c9c1455d898e03142d18faa8aaf338424880668373051c0dc856088ef1d14211841f0c3211dc46d888127a915560dc866a8a9b1e5439b450d809203c4286811c8a6b18940ea860926021af4267c66504b11326312822b0ca1128e0198ea688ff189c68b401b80362b0a16ec01b05b911f600d86328533006c14c447b80363b7a22fc01b0ead110e00d8fae82b7006c0ad443380363eda20bc01b190d101600d8cf087b3006ca0e43cb803633921e2c01b19cd0ebe00d8d728743006c71d439780362a3a110c01b0441053600d814c8723006c2a64389803652e21c1c01b26d10e0600d943086ef006c58e436f80364d321b6c01b267d0dae00d933a825b006c09642fb80361bf2016c01b0059096600d85f082cf20ac41387f1104220c40b382fb04b20dba1b4caa115910abe15792da83a34bd40e88cb31b650d9e0ed83078f86348a182c01b2602199476f430384fe2312133c26504ce427a157c26504ce42ea146ccab2299068e0d081a283bb17640ee4283869611ea13cc0450b09085e1c5821684bf125c22f425d83fe30a212dc7531555095e20281c084a71a1c7f94251838a3cea0f0c70719b100e63448442801b00e400641dd8bc216220e0c66106ed02862ce80a0831b08740ee416d836e41520aec3331f31050e186912d229e08347ea412782962052010c02104a101f605a8810804301f40109357024e07640eb80212556050c1ce899e82870e3c093c1d903ae008495589d30722268203ec1d903ae0084955812704a10086128807d004207640eb83a5075e157429a895a80fb00840ec81d713ee01f41c783a313d214d44b5407d814e00844fb829103ae050c4c7815d03c2273c03e941713d10576053802113ee0a442674143814e17b40ec85dd03ae26d40a189e90476477c8a082b505c6273c8f780d10de9050e053802113ee0a440eb91d702da0c9c01089f7014e0a440ec81d7070205444b581b707b2210c0ae8a4b0b7601f44e78143004227dc4b581b7136a029c1e5802903aa00644a68117024604040c8827921ad05b6053802113ee0a440ec81d7031a08ec4f4815d070201f40a88a4b0286273c4b585bb036e26d4194816d10860f620c6c02113ee)) (q (ReplayFast.packedGroup 6 0x5f41448037012a013c3cf841e812b002c74082f91cad01be00583c71dfa170c3cb8b0d0e6a3e0c2ad8e811cde0be42898e5680a700143b482750136007c004820f018e014c1e38efd00de3e2c16985131e9e0b54787406f800a1da413a809b003e0024292800b051201bc0724037818e17042e2803705f23acc764809505a900de00585c10b8a00dc04a8f8e81cb002c7bf82f91d8501be30580c70b862df45fc88610202004c16a8eb28013149400585c307fe138c004851f1ba1002627180432946212443887690a4a083c0638053078e3bf407f817d05a600dc35984c30012108c7888b0d00de399416a879080df149427180432946212443886b3098600242118f11161a107c07384bf109a21f445788510fa61da4303820f0716031c029806f027a039416a82291c96042438d83668213108c30d8619078e16dc08440e58846186c30c83c70b6e391c74480e50213152c36d87450f4e227c23b943e81cb170c38d8d5908de3c52037c5250b862ebc585806f2152128438f8df2806f002c06380531ec63a0478b8f8305aa2c32002c01f041e0f1c77e8005109203947c5803709c23512072c85710fa21dc42d87d30fca149400f81cd07e2026c00583c70b8617140cd8ed31d0203942738139006604240278011098613045d78b9900de42a421d86b909421eb40dc419b85f23b4201bc20f078e3bf47c585131e71007e13a800b041e0f1c77e8f090eae3be429284e5006e3bb400f885710ee130c0728eb101f3144c7c5401f8136396c02782751df214940298ee1041e031c3cd81ad0ed23e0c2118ed7161a1844187822905aa07d400f893f25e500de04d8e5b04ea3be429280531dc2002c7848757041e031c1e38efd006e212400288710ed23e0c30e8ed7161a3ac416a817d05a503867a88e7308622c3439083ec8137066c04d8ed104ea002c1078053078e3bf40be80451f16045c79684e10a2603847b18ee11eb23d3c359860501f1066e13a820f00a60f1c77e85c30b8a066c0be80451e5a0b4c215872a83373b4404dc2750016171407f86d300e63d9ca76851f013614947c482f91de1026e00582750da6139c2e18dd080e7002c3cb873505b1002e10780c7078e3bf479e877704aa01cc0cd809b0be22c340058f111df23bb427780410bf2101c4248851109600143e987bd0ed23bc41028ecf0baa082a102c7411cb619fc251409b80a63b84039c07304c609940058b0d040a17ec10783c71dfa1ddc74780530a22183437d86c307de3992039c26500a60f1c77e8f3d041e3a3c12a8b0d0016098c2fd82790136394c09c892f268a01ca04dc2050bf609cc3b08e7d179e3c7409c8eb507b6026c201426384c609c413ccf2b1d3109c610783c71dfa0994586800b040a17ec78887771d1e3cf40298fe90a221834760871b0df618f436188a51eb21e94002876884c70ffc132800b161a17ec12a803f041e0f1c77e87771e7a12b42038849109600143de83ed0e36098c79b85d51d9e1e8c1398ea30ed23a72132c20f078e3bf406387770be2098e0298e9104ca3cba12ac20f078e3bf47478ed0841f014c1e38efd04c6095410c820f05e63b44792827901de3a42105cf370e36082a12ac2551e4a394a12ac21906420f9458682630016084478880530bf60fbc10782550c7a229497587dd060209c477742558b8609521f7cb0d0cfe3c442e18ed10946095421b43e5961a098c00582110cfe0f1c77e84e10a2a144476884a30fa621441f78eed05e63dba190c0c704c61ccc16cc5c30ef9098e16c8f091eea098c7a342d985b2083a039c035009a080c03942d985ea086216ac2290cdd09d61e38efd097a3cf4284865a8353009412640c783523db477282731d25014e02982db0431014e15980531b7a014c17081a91dca014c17080e301fe0acc1e38efd0b82031c58682891e7a1ddc0058ef909ce1f5c7918e5b0e8200cc026813909461f3c3e987e110a204241f781611dda14442d7419b878e16ac77e40c785c203fc15983c71dfa0a243bb87330c121bd413a8e870e6606b42e1819b1cb604e476e80d7018e0afe53f8a7b0a7a2a0a029c20f00a63b4213ac22d1fc5014e1e38efd1d1e09d415f8f0902fa142477c84e51d0e3e2c2898eed0c0600f4169843100a63bc2169c01328790afe1e38efd1d1e0acc17182bf0e45014e7248052857f0f1c77e8e8f04e63ea213ac21905c60f1c77e8e8f1e8e1e5c39a8b0d0f36170c7d486ab0d32237a10ccf251d0d083e7928e9483530f1c77e82191e7a09d419381a90b861e5c2e282bf041e0b6416a82e705a63a3c7b983230a4a4e547b842d5878e3bf410c8f3d057e09d410782d905da170c2e287df272a3b2c2928ec6841f1714107820d04022c3477c8e5b0a4a3d9c77842bf84ea0cf41a183270b86066c99c8b6c84331fcc15f8219008a0c9c13a8343067a0d143cb873905aa3cb216ccef90a4a1b7a16ac3c71dfa066c0be83e516e9086613a82191cb6083436f83c71dfa1fcc2848ef9068a0d0c19385c30f2e1ce4790421985de0864740427584ea1fcc1e38efd05aa3c241758ee902fa1f6c36f85091df20afc19385c30f2e1ce4292872505b2396c09f8bb285ab09d43f982bf078e3bf43ed83270f2e0bbc1738eff1eea05f439c82d509c2144c7bf86070086101c42887d31d2e3a0416cc0451e59) (ReplayFast.packedGroup 6 0x2fc20146bd8d724ca403d93bb07591aee1f58353114e0952201c3e308050d861b088cb1fbd1ae69dd86ae8a97460c2a591048d6710bc96a46af80f63012354ca6705522ca234ccfbf01ad0c769c480d5063a0382349c57115a119fe0d781f88cdf2a7c1548c968cd312cc357465b9a221f2c5b846598eb20962327cfe50e26096231ec59917b917ee2f3824c80e701cc6ce8d9f0a7e2dea039c0730a8a14ec6d245e186f60eea03dd3bb00f517060df8a7089cb006c2a64437827e04ec7e64303886e0cec6a442c38e2a1c4412c407b84ee029c1e98269058617042f08231046e07b40f585fb118a0c0c30e863d0c9e4c4c03d8e19008e03943838d2b25aa199c9cb84e508f6183a31ecfdf0c572cb455a42bf8cd20afa310d35b0c3917862e083570586178431085491152203a310ca7305522e0a30ec4b9258a2bc2272c4e5023609b22fdc0bf04fa12e49628a6e8b8b198c07245c1a0520b0e2e282c3165a52c401788cd03da3d2c7bd43978bf63f7a161c2c3046207a42e08fde84cf099c7b042c38b8a18743108277014e09a411388cd0f2a1a3c345863d038e0b0c11f862b07750b0e13b80a7044e23343c780b300ea01dc1e982fb072e03d407382c304d918f613b80a7044e2334345868f0f2a09a41e1862b80361cd2310c277014e09a47ae93d903da07a47a5878f00020e0c2a686c30dca2e8a2a5c2e124bd0b0e2f98277014e089c46682c30f2a00041c181050d9e1b9c2a5461d8b8a00bc46681ed03d23d2c30dcb3f1fbd18667f293968b8b4ca42e246079a462d1c2a48d368b8b08cc1818237046607a405983d304d239dc1e183b906ba1d542e2426d9ae240ac13690d08c071cbc07242a79b0e0a9c6f545fb8bf6355c57f8b848bf73f4c197834716a517c601281328bc32b8c1548df08ae7082c0bc81730ae517461bc80e08b8b0394385801f054e330200fc01f1b0d0b0e1618d2089cb13941548c1316222dea14fcc63053e36022e0c5c1054e1a6a2acc04d0ab1170668584459a8e0cb45b3406580ca1112110c19d04420a3a285c50b052217022e1c79d0d55043e370810e8b8339545b345b79dce22aa2d7c54d0d9516ae3558001005e0ddc372854c8b4b0ccc6ae456f83be01b4070812d04c515462b785508b0b1e3439b44258b0a10945f54585874a0e8c60043df87be34e22bfc01b0e6d15ce09980e08adf0a7c1508ace8adb49fc17c91028ad73efc126455198ae0a9454c454b9bae0a9c6c14537875e05b229ac22727cd14960e580da84d3317c13442f185e2463a285ccb916620d3466945098d260a9466b44ef93ea362a273c1af03f512b6077802c851b12b414644e589ca139c535810714c9139e08181051511139653c8abd02022a32191c1c702a20602094ce85059604a419144e386d61de226fc2ed05e2458a26ecaf115d64912267d051235645720adc15b0ae5130e8ac907904de488a260c1990356036a25fc7950d590c8e17f83230c421932256c2f90ba112867ef84a08947181401f86588943526490e447f8e1604ba23cd0c1205a09cc878406f88f601ba23bc24b058a177c356865083ff45f490b81ff238511366348c6b059b14fc58f4207840e084c89a420f841e0b320d1c56d034505661e783b701c905560ac81550059111629594288877142c77a443786660d346af4431a14e2b8491f844d246110a60e3820485cb11e417290c6884708fc0ac940925e5107e3058652883b0dd4857400581ca001466d406380c6017c07041ad87d63efc0d68e1907d109d634383cd03963dec059841d04ea1aaa20ed3d31ef64d3c34383cd06f2023c190824d27761cc47014403879a0c5c18a832107ff023c07043f18e1a35521f7cc2d23250fb61e6845704aa083c26743e58f2a18ac03e842c87b70f6c09f813921890f6e7ec813b1f85001600285a4878f001429a43a7800a11fa1cfc0050b090c160028304870300146f4436f800a15aa1b3c00509b90c86002900a8633001420e42d9800a0c62147c005051d0b4600282d085ab00147ce4289800a1aa213cc005194109d60028de284e300143624265800a1af2131c0051c5109560028e30844b001435d4219800a21d2108c0051c65083e00286c684170014a014205800a51d207ac00501e907d600283808373001499641b7800a23420d7c005270d06b60028d4e833700149a4416d800a0dba09ec00526010426002932e81d7001497b40e7800a03aa072c0050f41038600281ae818f0c9c112870116dd026e0db839f0aa205b204ac0050d8a137a039cb710a6e2db2037c3af0e71014e60e857e80a30e9c38e404b8a8a34f201bc5e10bb2194201ac1471be500ce59d800b8a6e15145be4005800a002c5a1401f9b0a14fc5b3400b800a170c7368d1c801300d41018b48800b002c04d80050012007c02580371e123bc472d86df1d6200cc09c8429161a3c4436b82110e424df201bc009000a01cc214800b006d007e00480050016007c0398431006f3b1c17c8f88803f170c2e284448013086404d8005041e0f1c77e8f8b0a2613840be82d3001600247408e6f01c218140218f268013001410783c71dfa05f4169800908623c4c74e40098136001400585c30f2e2c3439a821d1e1a4ffc597400584ea014404d801f000a09d4004806f0a4a002c10783c71dfa170c2e0876900a6))) (q (q (ReplayFast.packedGroup 6 0x184000812500f609b4114862084db09b403080011fbe18ac092426d80c20a9a092c00100c2025c1e6826904da0494a579313032e231430e86c50aea0b1424a8d2b01c909b60008061012e04941ab82930da904960008061012e0f34134812507c62314138935707660a3c12381a5002a03ac363826c84e300043698369005e025c1e6807b05520f043544125800201841b486690da90186092807b00c208ac9ad800104e10186092807b00024c74030822926b612ca030c12500c22cb403d864b01063f7c09f8291170909c6259800114fa2bc2030c12500f61904325827104524bec9ad877d00c2284a138c27105270a4c041427180022d9c1528a72824b01ec325800104e204942a48386824b00040924293827e3f7a138c00114e60a4c598412595be0a4c6674001853e049418c807b0be602cc1388001051618949c488c506c209a22f9c07b118a0a7c138812504d2309436283cd1ef600040cd431986324ca4138812518090c660cc829f04e2049403d8269184a072c7bd80d70e6202bc46282c506410a7e138807b024a1952138c29f00f609c49d186250d0e4f4c092826906324e241b0cfbf1c32095218cc271053e049403d82750c8a1a1c54280b307a609a473b83190e621c349c08fde853f09c40928275053e0d8406487ee853f09c403d93a30c4a0494329860b1c0609d434380d9010612bc6e6829f06fe085457e42718be601ec09282690cb21a9c13883cd1ef6066c36288c48cb303643568fbf058a23122f9c12500f6380c7dc81cb118a092c6718698899b13342d843bf9672280467940018002383218cc63f02b205b41df42719f72049603d8125296200bc2f981cb079a09a4138822d0fc60c641d8847f851e308218cc31900f6049423f94b1005e17cc0e5869c863309c409281cb00f608b406b80af1dce0f341a8847f04d252c401785f30c82191c20886591842179c33383190d8a091c38c83b307624fdc2d888dd0d6f2ac46e0469d879a01ec7e888c50496338c00a80ea88ff11fc03d812504e208b40e583cd1071196603d8125296200bc2f981cb045a3e8461045f3a65208ac466447f824a52c401781cb079a01ec13486410c8e3dec663822d26521f8c77380d7015e020c462826d03ae1b142ba824b051e179c1d983b104ce1bd49fb82af0b6204e45a181e305f2133a13cc6090ee609e21e0c60904ca1bd2148cfd3065e2d4a138cf7b0249099e12c8719036e05a41e0413b84ca09c428f4125824a0a4403d865907a602cc2f9822b045a01d4a76935b119a099c3ca8001005e1a3c34583830e7204ec360847e8be701ec092865901061adc9ad82291fbe04fc2f94659824a415a09dcfdf052209a439c806f0dca1b0c1e185410ae609b409d84f916f5186e13f822e8ba32334285c7950e7103ee07d93148a13135c0b642a7901a0a9c2a485f28437188c70d4169879e03940848658824b01ec325812501664e8c12982290c350496092807b0332192c01782690106231436280e50efa05a438b813f0869049603d80750c9600bc11588cd118a15d445e8b1b045a3f7c3f7850a80f7049410d807b010108862e8828e80f7086c092807b04d232f47df8caf118a092c12385df079e0de49f38fef0442309435c81cb076207d42844221824a086c7df807b118a0b14355421b84360884092807b0d3a1b2c462931305891a7636b8220886b0d74250421b84421b5c110821b03c2231436581d700020dda10dc07b0442049403a8269043652c41e181c7204e231436581d70f2a00043418f7703820b141bb80250d824fba110c221024a01ec34e8097086a0f345ca93670462016c273469d844201eca589056852b05340c04291814e0a541484221844201ec54a86da8cd33f7c1a386d2844309a403d8125118a1b140eb802f0cd20f340e5822101ca40d40e583cd00f623142ba8e37005e049434e8af101a6038403294808d8b199436246db80f6424a35ec0f3041d0a46053829113e51abe3af91868a131abc1368101178a2f2a092c12500f61af417e812500f608dc1ab85088d7b1af436bc02f0d5517c600e85f08d8b0dec12442118a92365a092c1250fc61af40e3807b04d223140e086aa824b1af403d8269024a1aac3f188c50382072c7dc4199833206ac06b41258d7a09a4355802f29620ee435e86ab0d0201ec4628e4d0d7a01ec1348233046e04941a8831706aa0f0c0178210824b049435546bd80f6334433486bd00f61b1454a9092855333e4154829515651b1603d8cd10cd201ec36246d5a12e0aa414a8a688da72a9c65446c78d8e32a484b810115211b1e1548295150d1b160e580d71dce08cc0d68c208d7b0d4411b46b9962e2ca2357cc23052a30f2337c1c7030119a603d905687e3175c43043eb8eea03920d6ce9b032e338c2ef826280f706b49cd807b0d0e4f4c334407b80f61af40d686af07d60202150cb2f05420afa1f5d3d91eba072c7bd802f0d1e0fac7a542c38586039202fc05f03f10a8e33782a3193906b603d86bd01921ae413481ad07e21fba354c6d5055d0e5e35482a105462a020d6c26900f61ae435e8277014e0f4c0408cbd1f7e02cc0e58397035a3e54460828b03720384120868f026611f47f78b1f18d61514633439780f60d7c1cb46bb8e0637fa1f8c45707e20fac35d837503921dcc1e04403a6b6) (ReplayFast.packedGroup 6 0x15520e9c00103a510162b3840483bb179c0ee44238002136205bc0b7084506be0ef81ae831f06cc0c74321879a0c821cdc67d073513fe1da937289870aac31d42d987a20b62221c37318ed0bd6221921685e70bcc17a9106895f454c918827320e911e60008478891704940404331a64e0cc216fc2f505be45c219ec33d16e234441a18c5c867b122c19f833d164d122e5a58349187511f61a48b4288ef2d9c0808bea88c7118c83f93cb20f1118e231922b08de4912231c46908c648c2221d21508a241c215bc2b708731f1c61b442da6121df2214c3471b41107e1a0833f1751100e19f8b8487fb3e8c3bf43f78cb60fdc5a5832916b10fde199833f1a050fc6a6f8329067e2d4a1f6c3331ac103de07b80e086970d2c591433196d20cc45aa43e39e8211bc74643d986920cc45ab43c7818e2bf21dec7a9162a23221d6c45f0d9d0c363258156853f06fc5b4415785ba1aac340829e80a715e40298157182a0c321b3c0f506cd0c3670285910b263032150cfbf195e117c225428d8c96106c2e194c305ba16bc0db801a84bb035406980e0842b193c072421381fe0a32104c207229e3f64104912e840f0c3412e821504263fb20ffc1ff040e0a821ccc06303ed0ab61e1842907750836132930484070ab41e1420180da080c10682011cb10e5e3618376840701b473382031dc506be03681ae871f174c6708e6286470c8c1dd438788f63bd21bcc0210306061402283d881270674049812c86c30f44096802d01c203dc192434f88721cd21a5cc5b0666311218fc2cd1c1e37fc2c38c08859b303c2bd42bb8b1616046e040c7818e405215bc027056e0cf41a28b74856f348c1a7834b16810a8e27f903e854345648dd8201242d06668a9923305c64802092c199024a1ac20f7c2b7111507063328248824b066409280d918420704322931d1f7e11da0e0c2a1033203640998c21024a380c0e093a303e207bc3be8c3f083e01fc7df8609008a09341ba82bb0d2622f2150c19901b2308426e874707fa4e8c2ba88bd1ece53b46588d59097e14ca0e0c0d91c063f020cccc21033204949dd86ab058a005400e807f0381066661082a103323e043538255024a075c33283b7049236ac12681ef002a01fc151813285530b3479f42a198420aa418f81c183ae066409987e327761aac34081c10396071c15083c28553075c0cc812505ba4e249d182a9063f04940cc81d705ba04cc1b083030d4e0c7a1b4cb1f0a7e31a21b0ce191b9e1b1218fc19b1ef60c769c084a086330fc4125430380023a347a082731db50bf603f8fbf03720de412342cd88ba4b3a15dcccd0ba50a961248f91048d09d66e093d11b0106660928c2103ae06642eb85e71c06110a0cccc21033204943be82a504ea072c7d042a5984204cc1b182a309420dd498a8b3e85470ee473c8248833312bc0928133184206641e7837506f60de415194c3054a09d4154c6ab1f7e0b12152c36309422cfc1528067063d0a8e06981250d4e380c10c80e5063a4e8c7e04199984204cc09282a32986170c15493bb03310aa609282750f761aaa153cdcf04910a963f788ca8547380c2b54295852a36341cc8d6a852b0e941c78d7484df0004261426180022aba092c1250265094e000921120e209bc8a74133800217f48a8907304e6489a092c1250c96308436593bb0d060b1400e8133046e38e41194133824a192c3658c2103ae1ac433093bb058a005415086832046007401284971c6e52c438d838b0d2a07f400080d504ae0a8c19383550a6a0f0c099825308fa103c08e85ff08f20a5431c85790f7a359c39386d1054a149c1de8a0d14120982152cd0b16ce04146c142a38c96530c39d42a18d060a7e00d8f7684db36fc6628dc11b020aec6b741fb9c3607ea133c3891ced04960928c2084a7184430b8615085a46e2092c1252746094c11482270d62530c3f18e210efd094e09280b304a63dec097cb3f094104960928f7b06a2072c2ba88bd0d8a099c35594c30d06198416287bb04ae018400e802507620ecc3f1813327ee04bc71b41cf9a462d142a48d2c825f16c4000812f0d6e122c36481cf11fa1c846c74267824a3dec1a881cb079a15d436281d70002191c320822d189e1f8c77380d7051e338c1d883b30bce099c9fb826c852741bc139920c84db16c413686b6833309240db83ba824b0664a6181250aea22f41ae877d0fde04c49848067083a0c92148c60117a10666092822d03321b1462780e504e31df438b835c84db1b24134c05307ed003e837800f2419087e968821f158a2da2092c125046212842ba88bd00ce206210fc3031aed04962ba88bd09422cfc0928f670fdd049611780670fdd020e0d292f9051501ee322863f0e6205b40ac83ba80c3023c7c9400180c201ec00083ac80f70494138826d07a601840008fdb00f609a434386450c7e0204462808307da373c70c819b01ca3f7c385813f043e2c9c1668b2484e301840008271072e2a8c2a48001054509c6462802f024a09b4030807b04d209c4148835f0806366c44d42918002018404080831fbe087c57e427180020a82136c06100020bf2092c06100021542030c26d00c20004092835720510496462807b04da1924321812507a601840008271295e18740cb869126b607ac1e387390e0e1c2c9cb86b284e30184000902884db)) (q (ReplayFast.packedGroup 6 0x1042e780850dda11ec24586091c1a132415580810e663dec2e781dd0582126415c83e30279077665e8caf06620b0c2a0930d072a4d7a042c48b0082173c65e84e105561c6c2b882c103ba1144042404180820aac040805304d60b0424c82b905263dec16cc2a319a90a4ea6a85db0906130a135ce5100820aac029870b05260b0424c826b09890a4e0208cbd0556014c04080d501a60a4c7bd8fc506623f3c64093151d0a0b649ec429385561c2c02086ed00a6125c24582931e92520c3148dc31b8e36fc25e85070f8a1d145fa88551b810a4e15594d50e1632bc029808101aa122c02e8cdb0bb60a4c258842708f61d74332939b152d0a4e94f835907d20a4c6104041855632f438d833b09e60b0402044f38a3e14842b885651d71010602081dd83ba127e1ca82ce8677359c155cad105563bac2458655197a0aac19d8867093d0cee24580530caa38dc279856a8557122c32a82ab008e3c04292835f05ea057c69184fd163230c419d921a8a4b159c155c48b0caa0aac29242f585ea453c87082f9243d14961af851f0af64cac2288d2289fb348c61b86351a410aae029848b0caa0aac279c2c104d61fba155cd190ad60aaa268c49b0895127e1af84a1093e155439484d11656137e1958b5c89a3009c1968c4a893f348c3948e368933126483a85ed2459126624c846b08da41fa24cd24f08de41ea23ed2f505810e7e1988cd50b860d2a198c33109410e56610837502650b06300839480a7014c26e40c9879a1f0c0e4839f26d9014e064805309120202029c47d00a5032606482a309410a5e90984f921c1032614b8053091602042608c170e8e12641b180c9201253b4a6d85d70c1a0b0480e449983961a5c9608b0f15a903262458053052e3efc0408499019251bc612846281930a5c064846289334bd42b193d90932118a14bc081052e0f343a38c1703961a5c245858a8937197c2e2439f82e60e7a244c0b50a4911f697a8c2087630ec427e42a189a221ca14bc48b0542032414b42a186b20d8c3868081195e3efc65e8c170e8e016c150848b0b9e1ccc23e805288ff3b545bd447da9da15c4227cba11b750a5e14b946f0b150b067bb84928543014c1b183591f7e113c23e808106b21d1c1b180531f7e32f415082c111363942160c70d07a21224301836f0cc64c2422582c1261a0c92150ccbd1f7e32bc040835907a20d8c37786e70722180c24986630542112c317930d296911f61e884c280b70f4402d444f869e0d8a21cc70d0e690ec62b293848083114402042f589be430417790f28557161c8af42a388721f1c23e8d0a80b73c0c17a832480af09541ac4053800202043a384c100ae4ea40e583e900a60ecc23f405380b60aac80494ed0102015c9d48b9529a2011c26081cb0a4a02bc1f4844f0e8e18a42458c2103ae341414785af076238dc416861d054614b413980df00a6133a218c77319d5015e155900929da016c02b808110c6011c24584dd0aa212841ac870d082a501c39a40578102016c155900910c61d1c24584dd184204cc2a882ad0776128402b80af01660dd41ac85b31fad0aae00082ab01021d1c02d862908623942155c2ab01023d9c7df849100fa104e1628c2085eb01142798f2c85570aac218805b01021d1c2458fdb1ca2318c5bb8dc11b862f042a2849f1b7636e4387807d14ee0e42155c43100b602043a385570c5239420ffd15724060b8c920410b8dd605b202dc05b03fe042c06494ed05e907fe040810b0192122c02d8863198635645908a9b11360aac1af81ff1ef6167a17acafd0fde0d7c67d410b8826042c30b810b0102104c804886329da122c24d889b06be18cc17a410b8216104a077c0ef1559016e04087470982016c2ab877f0fde1e3433f44138916195421880810e8e305c260848b0a76188431581cb0d2e104a315c36302be2c82209c48b16422f042098b890a923702310cce10fde534229dd3a909220d8c5eb92172436307c20986351535012e29d804a8c3b2fa463b4617a9da159c590835f02bd185633286610c05176ea6a86028b0f43bc17c925488bb34bc55d84ab1a59114610985da889f1174227845120fd113e234844f20ed117683c923908ba4912228c451247d126e59788df178218542c3849b0c6a388a30ad07d08a248f21f1c3e30f2509ae2408e0b04d50b0e1e882c28c031804a0a907e8c03115430044c38ac61124223875b0c0512665a88c1f0b3e130c24c8c608c230ae4072460188ba41d22ffce3d184117ce9cd93710ad1173e2ef85d70ca1170e25784f908f115465c4859f0692307a299c53316d62eea299c53b1c690a4e07288cd1a0902165db8479055e12bc987884d115e535c149914c80832e840428ba108f20abc2578a8b0b9e0102296ccb722c1010623c84af008211e415784af0aa24bbc63d86b50ce648321fcc1bd07f11316299852d025613122d7c3890a49164e2ba8c208b172adc6e043d98b322c221a5c34b07b2352c19b8b7a89e7071c0fa43318662310a1eec4f307ba13ec9284085a2be48bc92a920b0d6a02122c3c49f0c4d15ee665921b0e42487a2b5cc631b8a18d46e14567a0121fba2b0c6bb0e06382429d8b908aab43bc8af82e1241515462fc8efb080d0abe1578d8e873706f41cd4433804210ca0d3c1a70d7906b613e81ac8a6b141c2b044d98002) (ReplayFast.packedGroup 6 0x21640c9421785be46b416d927880a71e343ca87990429012e10b845c808f0f7c0298047009612ac5a54217842e129a197c3310d610cae197832b06820ca46b1432f8656352c1978da0866303a4259432d95ce0264604432b9a46343c19a8d00860b0dac3bd42e5811a0ffa16ccce304410b0e35785750f090ade1e587788557537c1f88444852f13bc3b684031a45024e0d2809284bf0a5c155825f16e10aae1a3833f1b610a8e3aa83b8852f348c688834d1695097e1a08bbc84a739c430c421b8436110a127c3ab073a36620a1c143089900ce019847e84370dcc7208a9e8413348c2a185471695081e3398dda840306bc1cc406580ca12520b7c1d702dd078e09284b2834f04cc1ca83b882df0c1401341438286082410387b68297400c7ea82731f6100de01b8b92825349ec6ca41198cea3562084c6e30b961b7207dc13f2005032e0de83e0810b000490b40678cea487202dc1190d3d00de3398b96804f1cb40b682650b8d002e0058afd001640dc00581db0002009c8a7400b80160a8c02d80371729016e14b82c305c900de00582d90016016c01b8067089a2c7c635832d0a8a31040658c6680cf002c02d82b700cd00de5a18297010a347c01b930880cf3f6c304872d0da20a8c1e6857906560d0c5a98b8114e604a42dc81c30c7e097c39f878f0d7e1dc41db845f04b22e1c5b08b7f09360eac3d3814b0ed6235c46788952876172420c80a3092e20445bc400b80161134385873900162c7c635854518ce000402d8515169d002e00583370695002e00580c6806f15142838d1a801700040058125006d016e07d8067078d009e02d8027170a0d145a1406781f6019c30486530c46195457e903702de1fbc12940fb81f60424629844c8213031c07dc00101f6019c396800b0c7e3f6c0b7844d186e2c7c635854518ce11ec26581091d0a313498a9455188105be0928001006f453c0ed8b4327722ae2005c72d0c12383401b86510c4a188c0d38201055608640f1816f17022e0c3398b870dda1d4c5bd8801001505be311917b07b605bc26d824f0ece45fa0b7c6230e5a182410d8f490256143c63986fb06de05ba127c5450a7e37846e886730dda1d220f1c2730aa5069e30486510c461894706844d186e2c7c6358c6d043632047a48545034e319c376850f18e219cc2a540fb849e03ec1518b9506620a5a07dc067049e3f6c304872d03c62d0c14b80851a3e151407d8131262a4c247e78d1b0e1e086c7428afb02b219420f1c60900020a8c100832b0686076c5a981290c7e097c22f83c503c504a630482011c1a00dc32882ab170604f431286730a822e1c3aa812886632e5416141e3a2ba4ce40e481e2855718243288625185d097e304813d072e115a127c067186e3f6c2268b1f18d61c2c2a2832d0e76319c62086090dce132c7e79315190207c41c18e8502d21942033c2ab00ce2bf419b903680cf0aac033824e80b7016c63740678efa2bf481b825f004e0cac1a28b5d0fde4c549848c8100ce10749cd42ab85b2079c3bc82ab06ce0cc455c8b431a4a01ac19d433180020cc41b3c5e908990d2e2f48084867740648098765202d0cde000833183b6453a17ec60b16b50b9658f832d18810b6628581e705b2095414b42d98a16079c39c82550e161134161c34306562d4a15bcf7b05450aae7bd81e70ef21cf409285cf049e0f0c6108e770166338a14bccff16860cdc61b42938ada45e2135c07f059d093e1f3824e84bf1df457e90371f9e094e013834509bd093e1518252842f12a42528ac0840b238412f8465255a11a484e40a181423042083c107020a2c1a0eec21705c905d65b6853d16e9057e0bd817701c103de22884fc81e72b44297877c81930bd4045c57b1a4501fe07980f680bb039c08e405b986e0d1c58f404180020102029c5330115011e5608a6b0a7e2afa020cfbf008232f40408047195e014c3e18f3302fa0322029c48b00a601040228f01197a01fc02e804700b61f0c02c862902be173c04080d301aa0814258935b049e30820afc15f0899016e0238041197a1f0c029808101aa011403f848b0caa0adc7989071243606e40ba92190ad611c490e4047808232f43e1805301020354022807f008e0f340dc817307d1011e0208cbd0f86014c04080d301aa011403f8059040a0474657836306b21c347dd805b1dee3bcc85781750bb2536c28c404180820aac02394ed1dd61cf2042cd1f168614fc68e404780a6010415594db0c1a32f402394ed01020354a6a8f77082e02141ac83e905fa3082042c04129b60aaca3f85d9197a1c3424f8fba80830214020808103ba3dec1cf41dd8916014c15581dd010a0d641e6872f096209ac160849909061842135c0411b7637042a28b76810b02041558f810082021416c8dbb05460a5a042c3d103ba0aac02980850582126414984c2810b014c040804105561c342b083d101aa034c44d81312612017466d808504b907760ee804101022e841358f7b06961282135cba103ba0104155805309160d641e68b7b096236ec16084990572120c072870b1da907760208ba103ba0bd468d41dd974202041558f810082014c24b848b064e077431885cf04d636ec160849905270ae4241825484d711241608e011bee2e2c1fc8d9083bb10e415541a3858236ea042c1a306cd0106155848b195e)))) (q (q (q (ReplayFast.packedGroup 6 0x71ca5881251d4a0f0c212829315da094206ec5370036142a03cd4ed024a01041158075045a07f40ad818d04ee4d6c05988cd01ba0b340008823246a49148ac91bb242e48ac923807900860bbc97585ee831b056c09294ed008208ac03a822d09ba0b3461080b50aea0f1466184a10912320410f415b824a53b4020822b09624d6c000815b0b260b020adc041045608b40ad84a1043e32046ac415b808208b47bd4135992a1282040c081001504a63118fa681df011409a40c1a4163fec10e914c809f04a433b8402809b1f8c06b80b3051d0126092831e800f0364099845f0406061c1c58497000e1924208873129623a9408d83c304b6134400082c104e9001e00380d8807b05f46758778800f117c0c394b1040607f4077811b09c21c6c09280c1096211d46758415084a01241f7909525364a1c94e901f0bee00f42038c791092212c003804d009e1ee43de91cb25164dac11e85cd055210f4947404980420b4c08d80c10a1a01242898861022e3cb40ad85d5099609a42178217031903be101818706aa046c16994b1024a0f0c1dc87551ace1de412d85131eee03bc25883a70152102c21341a786f62d2c0de8d10830f061c77387e3034e072c07080af2652099a0d3c45f06ba080c0c387e30452069c7528267824a099a0d3c8cd0f2a069c19242679fa208961258c20830f061c06c419986e611b42299084830f080c0c3845f0235061e09987e31dce080c11981d5030e08941fa8e76830f08cc1c58497040607f419381251d4a0b543b18c211c322bdc190818706a2099c18783170aea0fac46e865708e2066415782f11c6d061e1ae81ad030d0c86752823315ee144c9cf832106ba099c12585d708210b5611987e31dce0f0c0e5835105aa03821fac0af05e509461fa8e7f244d080e0998203024a11fc12894b126520ecc7e8848b84923082128c47f0406036424b87e3071608a43188327024a0fe425881b1038e0ee43aa82510ef2066c2bc8679000212143148395003e11449e8838d1a8109461fc81c707720d7461083750ba6094223fc2030fc6049423f81cb29624ca47e882d9184111fe3f182ad032e0fe223ecd2d1a8234445f082eb1a7d11c61f185790ef111ae0928b83094a2e02101c20301b111a61d18bf6880719d46db437b837e07145a0408f8622023a16dc5d30262023e04780e0806f04945e18125006d080e1018351039608cc06b82d5835a308213fc51d0ab5080e099823304064b2c16d80b31cee0ee41ba8f7727b1080e3f18ee70466125c193812505aa0b6c0598e77055a0ee4101837b04fe1de407285790e1611a400082af08f2114427d840288d3096c20484b085b70b541aa823305b6049461085930d8a139c00e8af708d10b56119800105aa348c71b8721055d11a605484b088cb04946d3434b960a0d2c5fd445f838e0fe222ecd391a7619c4693445ba7a2343222bcd251a4219c468c43c786ea0f1a224c8d519d10e9e1d3842e84d7375c6c1826b089236ea226c125096111263358dc88507360c6ea8dd91bae0a0c6e4437d8b322f9a0c6d289252a06348c4426b9b7619d46eb408f811e0df42fd826a881302ec19d43e7873a0ea45f54307860e0f9c20443079a6218f469642bb98c6309c5e38c6d060e31aa13ac27517ea0aec6df4415882a1e34a0d85150ef5111668883a317c10aa61548c88884f3b9c10143f9824a0fe406c4291852245842fa915e88132f942cb8d4283a72fec6c381d31bcd0fe620480d6860f19f426c425187f20c1a0e1c251038506ee128842703762b4a221cc3527a230ea215c303051d109e12881c316e1107612b8c208833000423e8c20882f11ac22a911888070004107440183d24d6a107cd0f0a4e34da077c0ef041d0b5696584508387070c2e0420f85aa083a1ffcd1516c90a1e1ce858c80bf4e9402f828687f3000422843f18b7216f42df8e1c87cf16542d08be087c7343438e8d2c87970f2c69143ad8b6213341d643df87be34dc6a1859b1a590f7e1ef8d270b2234c21efc58f0b2a34ea1edc001095d0a8628a8a6c825704ac15041ad833e06b216ec5e505b90a06330828083b3076425640ad8b7e02b21e7c1d50add0bde33d8cde831b063480d42f3822a044c01642f18bee13dc20042eb8f66074a174cfc70ae90a061408ce28413082430342e78afa2ee2149c29305ce0ba417890c685d30bac17490d285270a4c179918505ee4312176d315060d0b9e17682e705de442a1e5cbd9069a2c021e3c07f05910f16408848f0d1a10ba1dfcbfb17f214fc5824009a1d2491c8ac82f921d2491c7ff91592376181409c8008876f492487684f124a10eae216835c873f08b4020439b82f205cc0dc4399802e2aa216ac3cf059105fe16a817e872f089c02040bf84521efa05dc7ed017602fc2154373a106116c933436b877e282c31b8b3c86cf3f1c730434b8a922ffa1a2c67d194d0cd619a92c30952129456f40fd8d821b0c37380fc86874d6c46684b486774e6c2058568817b3b9c05e88aa85b708cc1aa94fa859b2b542c584a5161d028616682db01410cde18b835c84cf07a411940bd8226045413340b9817202f219ad2c71b85044633e811080a7014c2984331802a53aa18fcb4319463484685839b19fd028616680a1063d0b7e984855a85b70c7c2c1859d1835085e10b85228327) (ReplayFast.packedGroup 6 0x455c8a685591fa90a061db830321d613ac14042a38f020a8c3bc42e585ca3862060c0cd01810c0e1db84ed0a024932158c3030561020e181808283830c0c0e0431f8606202202ec30300b908ee181823a86130c0c1cd42e586060b9203dc30300f5001e1818006860b0c0c1d3408f8606023a16dc30305b50136181804c85ff0c0c1e342f9860614220bfc30302fd0836181820c85b30c0c16c420186060802013c303004d05be181816e80ff0c0c03f415f8606057a178c3030c290b56181849a84bb0c0c12e421586060852168c30307d509e6181827882770c0c09d42cd86060f0215dc3030ae50ad6181867e85270c0c3014289860614da031c30300c500161818004812b0c0c04a426586060e02131c30306dd086618182d084170c0c14441f5860609920e7c30304c506e61818218836f0c0c10540f5860603d20d9c30303e9066e18181b883230c0c0db416d8606066a0b3c30302d90516181836c827b0c0c09e40e586060392070c30301c10506913907308de488209bd003026e43c2051c3030525026615d82cc80d32ddc04c81cb07d20ecc1c59357039e048c1e481cb06ae0c9c0d982d51a46302c6bd8e150202051415a85b902ce0c243c38371106620d43f381910282028c03480d6836706fc0d98c0885ab0c9c16a81b30a9234b46bc8101056a059c3e441cf86ae0d440e78d5e81330d5c1a880991abe2d540e7c5491ab502669ab81cf14ea2e4c0008b0701322e4425584bb20f1073e1ab8dc505e20d5c0e742f186a21524000935718120cb41d48101205a41cc1d98d79289e0ad483742ef8676038a173c1250d22315430d80290461059e15a8393028a059a037c73b0c9201ba028c59900a10b562a48c08820f058416a8b8b020e2d1216ac1010206349a169c6ed06061c2c6b387390052001a110c30304ae0a2c110429d8d624b12111c1fd0082088a0d0d46f0aea06820b2c02901b101ae00090e2801b0f9c68583a317b5000e0b282f90fca1f54403800d000601ac25140cf8e66208a052c29d014a033a164c6871ef107260e48358851f1ad49e141c18aea0a3c0e087bb00ca0392163c3d10e2e06da0d5c5a90b4e1b32046c1ab011906760cf819c8353075c0d440658f2a01920e1c355008106ee0e181ba804f182401342c38cbe3b620b7c60902dd064e0c98420857b0d548064249883214e2041c249049a020c17242bb824a29f2158c00706b10aa69ad80e2853f0e4403e429985321eb43d78d86853337b43da8d8a8527066c0054281800243ca134cd19067e2dda0fdd4fb03f5099e6b283331b45094637e859505cd08f600084cf20f609cc92741498e960af40a4411588b634b2046c08d022906862468281091d06760ce81a1044108ee0038362843f1ddc39b421d8dda16a428e42178e1a1cda0f1c001241d07565bd81d5083e10a20eacd23069a343a05ec021017906a61c1884e831f008432186490609061e3aa82b082b7377420b911108b2443208bc779022e1d443a7829880c301840c04127957a329469a8d39024e3422094c2310081047612682470bbe19841e9816c822f16143bc41159c320a0407240c783fa01040634065834a0192087cd93013e2fba085c14d0081032639e80c881e308dc005407b9fb601ea076c7811c321de2075c6910922102c97940e7813a3562036c1df00da075408540e383c612c2066c6b501c6043a056c0410015024602080d880f304540e5804101ae1f8c99480af0162076404880f100f20e3c80240918082072c06b8fdb071101e61b48129022a03fc0e583cd164e01e464c835307d2311c1c581230122046c08b80eb1e5a2f2407680f10996028c05980b5036630ac63f83f1019a326c647811f18a2324c5d3874d015903360d9838b06a6311c61d94a713e2063c62881470586324a048c1cb0082024203ccc3b1306010408a81cb079a1c6c1af815b00f24d5c08e8331019a1bdc97180e718a202cc1238c2b000208ec8ee415b8e36072c1e6811701d63cb407880b3071e2cba094c115269e05f40e583cd01d602cc09282ba822b072c02283f882270f34a5886f7030d02461e692e3009a308203cc113022a072c1c480d6805b30841ca81a9059100a6020807700f219244308129005200b4048804100f252c42304029805a394410b802d012200a424b8041045608b43188c8102b64d6c10f823d0cfa087211ec1250b4a2e4a10fccad06662cca10ec7b3000217f419c4217805a010403c94b1040b081437f8d92840b071414f42039a820cfc5dd418d9b262e4419f8d2c82530104115822d19023944016cc21005a28443c9402d808208ac0928029096201e4324864300ea01dc0168001058100b60948f6b00590246020822d094100b60eb80a902de0244333939706ce102c01683af0eb20b1c26a415b889a00a601480fd824a0b3426e4039824a0b32014c0b5008201e41168c170e8e130406d81c7007200a4285804100f200e42498f1901fa134c5e640fd8c92190c03e80dda72e3082014c0290c921cb406e807d04ca126c14c40dd805203f41c8403980f20104116822b0e8e0bfca58812500721a6c2504039808208b403c86491fb60bec01c84c10c860374020822d00f2190c324822b26b61d1c05a80db1fb60bec01c8299038e056c23d86c10b6a014c102856082b7010417d80b501b6)) (q (ReplayFast.packedGroup 6 0x3082001c00126ae0d64030808d00c60c3c31283630e360c040208133076a3f6c3b1816102f60f74018823d18420abc23c84e326e20424147860b118645348378ffb0332000a046c06126ae0d8c1ac8133076a1cc40468325215e4c2410e803281231074072408d80024d5c1ac831108a204c40d281950b7616a412d851d09ae0252030c091184202ec0308301000204cc26b8779055e11e471b807f00c60232048cc210176018409983b5071600849ab857902f61dd4048842b0f7604c412a8b2e812300049dd8c6509ba110c25b806326b502360008133076a0e2c9ab876302c230d461d8c3328e620ec417808d06b6024205dc133076a088c05d8925184102ee030822301760c5c06340c184fa057c3bc40bb82660ed403082230176000403180210ec6058416880e518420a4411e82af08f21d4412685010cba00c406040bb8636082c0728c21004a508a048c1e321be453490486050a02128c79a880302921f02046c3b518660e2c15990af2662306461c406388a20c3c17a406180c21e3c099838b00424d5c26b857902f605dc089822300c6125c63292ff0435018e1118001088600042288c210cc200b2030c13300c61dd43a8806080ff1e34362808d051501860999357184201840e4831c80c704cc1da935700020994355877901ca15e40bd817700fe18b403181f880ff0e2c1118c6508a2110a01fc03f019900860e3807f00420ed404885a9285a02ea048c091023d02ee0268c2081233f6c020807500ee01fc0148021076a071c9ab810b0aee02ec9cf87350a1a010401483ab09422cfc6108d69054900860e38021024601fc9ab85a926c650b42db851701e2062439a823a80ff071c1fc80f501b605f401085a901220104069807e82474b340c1810b1ced036e00080db023f39dc04880b501c5036e0488029008201d40e3837901a603d40b980e11fb6047c0db81b3076a4d5c071849918424dc403284a10252036c64a81ed048615fa08fc1c7008201d41bc8091076a089c07ec0e326b6036a07ac0f50cde3b9c7ed810a81eb16a404881c707f2038c020807700ea10cc1da877700022e8400d827701b707046104091838e4d5c60b80db016a02cc05780f50122060445585a7076a111c661826c8123071c06d80af0122036403b8c170336076466e80b30e8e00e407e40f5838e036c059809101b201dc3a3803901ea4b341da80fd88562ec207ac5a9081d02ee28b83d729b100e60e380db016a00e2053c4590002456c7669162811f18240fa825880d3168c177405d82da380a021cba51e36304200dc01b18ce04946eb806900da0174021406d838a06f45d2404396f60494034801b00020f8442088b507aa029c6648dd500da2d8c1418dc90cf60fec01984230c621c2c6ed87350082010a036cdd500020f8442188950d2201b46ed8dbb1ed219b42bc85971ba63fdc0198bf702a604ac9e3811f0e16098a036c5891b7501761a48b7a80871b94375838300161ccc397829306b2059c218875503e20ffa00dc069014e332402e8001008602ec36880b307aa04946eb8b7b019620fc41e8829117e023c6a881231c5e006c1ae87331a360e7411981df03da0c2c3c3849d1bb60784375838300d9006e05d8043011e35440928dd716f6032c41f88c710521ecc368801b1bb2527411a94a0803702ec05981251bae2dec065883f1052023c6a881231c5e006c0928dd7119a07b490e806d040d006e6eb868f0d16006c103921c811f04941ea84011a360e74135404381760f540928043080217f413540438176010c2fe839726b6023a021d4d9005202ec0fe81252436484c2fc80f5056a453c0ef80431bae35445bd84071016048c0ae884b107e1ef4414936b0c260c2a07ac39d1a3502ee19380b703d20ad202eccc900d20f54053805d02ca03f419380bb01e903f60a2935b01f9051606c8397094102de1098b5706522d1a047c3d5024a09aa02ec0b700ba023c00383970551023e250849707aa02ec195808f03ce00049e885790ef206d205dc1e90ba2075202ec05d016602ec142800126e239dca1681a28177071c9ac80b31cee07ac0f4805d038e02cc0148077072e05340bf8145017617cc071417f838e02cc07085f107aa38ac0ea84a081eb1cf4195407f838e05340bf405d838e02cc03f805d276d01fe0598e77038e01fc11f93592736038a03fc1c70166017419c8267072e00a40f481ed03be02dc17d807f01ea0b9c9ec8e190482183c12c80010d9e0bd43838248867301dc20742e795ee265a133c1c701660f5446682850f2a08fc173802900ea01dc13381451f4a1cdc2ad42e7800e08ba05bc3d51a2a11a41c580b705ce0e741d28d3a85cf071c0598cdd1cee01fc17d428989ca0a2215ac0b3119a0b9c142426780ea01dc1b04249968e348c0ae8d0084270ccc6a841b587aa06d4199837d04cd06d61ec8baa811f0fb45d240699992360c0e580b300ba023c034411380c60ad2047c1cb016652c402080d680bb017402280d680d3360c5bd847900d21bdc05981cb04920ce4089835f06ce0a14000808f05b6084c0da8d3286cf049418780010426117409c90028673181c00082f4849350b401486f70002032437b8397055e4d6c12440699ef604949948041072e50b4034935b08310cb60928029000e1952190c4d91b210c0e896915b207e) (ReplayFast.packedGroup 6 0x177430482590d8211ec3f180530065018e0148125103e32d403780cf0bba32d4071868900c501be0148125196a207c3ca80070e71018e30f8795103e01bc9b1406185820b0c23140318f1a1c2c182402f854e0932007c00f0c961ada00bc3c30265003e3238001001e00bc20882c1002e4d6c2c94017824a038c56e84dc801f191c32586411fb62b443be80730c962b4400b8063045208b400086ad01c64d6c56884e10062308423c80590b260a9409c8365072a003c08682af08761444364903705c20c0a00bc0610c8e192c3208fdb0efa005c039c79506ee1a1459b40178d5a192c610806100c64bb400a81331c3211e4250801700260004a76822f0efa191c3208fdb01c60854072825300ca1c5c0fd82410432003c16b903680c700043238641058204ec06e40618c962b42023c42528e20a52017c64b15a2192c3238d7f094208ac02c813f008e30840998b850e4a0abc150802f16ed0166000814a808f192c3238d7f094200041158fdb0a2e144c157823d056e1c946fa8b850eca03ea017c6410c12126446e802f03ea4e5a01ec6cd0a6900960998773007a011c375825518421b0c1ba87cd004a06a2023c03d0eee1dcc37986c326563b144398032807b00f478583b306ea0d7459f802a807b011c01e86f10ab500f601e87770d861be41ca89f8808f4c241ca90ae807f2c4c5818341160100f6361803d059e005c0b1403d86ea3082013c60903721942010c1af03ed000e099802700424d5c020800b06c6000c3998fdb02ae1b94375872f076a012c1d083830f7612e49628bb0804f000c01f8027009604ca013c001007a000c01386ed00424d5c03080470e2e04ba023d3570042000c02380270dda00f4000941b00c20e2c0dd88df057e018c9ee88430fb201cc12f8059167e039c67e80a50c4e10041b5407382324872030c35d0e2e237c15f80611ab1018e56681750a7e15246d440618cea027483f4059a6ea12ac1a683411699012e3b980e4807b000c013803f0d5619047ed808f0dda4d5c81b877d0ede0b1c96e8434804f00fc00180270d9608343554027804e011c01f800300424d5c02c81850ee600f40729313009501666108059004e011c01f80031fb64d5c12685df0bae1d44a1282f102ce0954385823d094211e427a80b700e501660238186804f011c01f800326ae0cc40138059284a3084126824b010613fa02cc0031fb61bac3978293030e04743b98260804f000c010803f1cbe3f6ca2c8237045e18940138f28809708dc1198293066d00fe01f80210096016435384b680b3011c549804b004202343ca81910d0e122a025c0031fb600fc30483a10d0a341a01fc03f00961a4461083950f75012e01f869119ba018a01fc0471526008401f8c2109ba0b243dd4047800601163bb8132807f125c14e403d827a0832004d0e521ce11548784003807e000c0be81328007000c010803d26ae011404b800905e9000e01f813302f605dc1c58021007a4d5c02280970af20024001804b022a011c2d4802109764d8c23140478116087c10b8709039e08c2022c00900060a3401f85a91fb601149b185ab0191011600082f51742181a01fc045007a002400180211fb64d5c3c0939f09ae045c1da8061012e0bd401f8047215e0bb2023d39f000600240228021007a4d5c7ed84d70f02018404b82f5076a0e2c60c82810a3a049a01fc03d1fb6000c26b8781273e01841da8009022e00fc0f982cb010e08c201fc0450012008401e93571fb6000c26b8781273e018404b82f5022e1d8c0b08b3f2432487c8a790e123fe1814280803e808b01140108047096e0232022c78100fe01140bc817300423f6c02c83990171016602c80e080ff00847ed80030012045c01e9357008e025c03f8015046e4bb424c813480ff00f43c083b5048e3082023c009000600847ed82b7046203bc11b403d807a135c01e800300fe011c202877880ff00f40048003273e50da023c00900424d5c02383b500fe2cfc6b684b9258a021203fc009007a000c7ed8116808f1e0401ec047263a011c03f8491007a0084962826e80ff169c2a7939b03a1011e01e8003004212ec202877a807b008401e82c905a21dd42d380e327364d6c19d84090a56030201ec3b5263a5104010808c8013008402383b500fe002401e9441011b4b1426e4083832e3a2c145403d80fe008425d4009804201fc02383b5001213742ff92c48013011c004935706ba008403f8097076a00f40418451215e0c4c188853104fe0b440af8487096d020e004903680ff011c1da800300fe4e7ca6184bf02f608a407e407f808e0ed40018fdb00c21a1c031c7bb1841018616882b70d55011e3c08cf7001200f49ab835d041207740d582de801300f40018021008e08b4114864b0976000419a8008808f000c1aa803d064e00847ed93571eee1cd41868189273e1c2c1da85790b5209940008479055e114427d8047041d00f60998021007a0c24a2c403d80063f6c030806311c63f6c0018061007a018e0c786490c861cc40be82f880c304cc0018fdb02fa018415b806102fa135c0bc83b518423f440414061a6ae000c1da817904660d740f283150856308202cc05928b1000e0019357015a04cc0bc817d09ae30841ac836304aa0b9418a807e800702b4001935706b20184046831506c61cc4099809105ca))) (q (q (ReplayFast.packedGroup 6 0x49438e804f1b32365401886a080a3011c5bb800d024a489c06f8545017a36ea00bc049002d00fe0238049092e2ddc6968051060e11cc1ef85490af2348c29f803f1a5101461f18d0d074a34c2023c00d0fc601240028133083202d4156403f80921c2c06284c725a652f41dd4039800219d402d4031892e1e2433e80471975009e013854c8033018c17b8ac6800b00ac071803f064e001401c807f0876183477a8861003200c4149873f0dda1b4407180b5001a0fe473b87e3084a06c4439805100f101fe01c803f000a00ac0068007069d0146728801f0f560efc24b81250ce201446f54039807e0014006823b007210ec2164039807200fe015800d01e100de1e5803f068e00da03ec0c3020604145f0407b88f204e402c4079803e0ef43d540778d4a4f841dc407590a61d54212406f838e067c05780b105e60602034cfdb0e620562032c12516e62fc40808d1280c719f43824061824a40d2019c6430065017602e800318e21654635405d98d6165c5e3403d8a0e00f202ac6ed04b5014e0008274809b0a6c0884049800a3dea023c595115900a60148bf480772fd408d803a808b12ec26e4029823600a201dc10700e500e6002835c806f2c4c19f8bf280671c34324816680633ddc344868d08f500a6083806a800b00140208c210002072c09281330fc63b9c994804d05ca095c16c83751eaa080402e82231c6e01e401482f108a230da014ce7b01ed0016014800501b100a61a88c21039600a43188005046606b406b402980520e7c71b402986ae001c9a78e37024a009c13c82cc80232f4c65f82eb19d900360028f7b000200140068011008200a420d921d024a2b6492280e320fe01046c082ab013e2fac0a6831f0262007a008c12515d100360068297000a1282006c001000a04940088003008e00440018005001a00c41dd8001008200a420d81250066115c01b8497007100de5a18333034e0104092924501c600dc6818d4108020d14563403796864f4429f847307be0aaca1a8d1c806701040a68003000201dc092833f065200dc019849701c6097401d8401025a01145df818d17762ce433e88e5158e22cc458818b176a204c13d84410472024a022d3d10af2094422086a480770fdc5aa85eb16bd00ce0018037000200cc9224031800204940184011801a0004002812500220f0c018d211244e00dc19f84568023003400080050052049401880112422112449b869a802300c400283b90eaa0104014841b025213740d78099002202d414485e7053e164c21f80ea806301040148005083601d403b80d301aa04cc1dc875502aa04a461081af00220a241228241079d0046375873c801b00440064005800a125c04c80b50076403c018403b800a026424b848880630014019812500620a6435b8ad107561df440784a5098e074a008c0030a0500160188397008207f4014812509ba038c06980d526b604cc71b8c210b260884032800500220d7416d877c80230ecc0e0400581c64d6c0998c21033a1b142c9847500020fbc8b091bf20fe48fc0e08005039a00ec1f98089072a48dc90680550326108442d880703de0042018c03109ba00c40208357072e01d40148099016a4d6c3a381331842164c15681d7034201f41f283a10e6900ce2358b76806300c41cb80e326b6034c0e1804106ae049400081331842164c15681d700ca011401982f10d1a0b1423d838700c20cc41ed847909f236ea022c133077603540698c2105fe0ab41e18593092e010403a8029024a3ddc055804508ae0122022c2af0266000422885e303fe05f415d8adb0d4a14a40228273014d01168b082e3241900c6001839701c64d6c020835700620a8c3768133047a164c1dc86a5014100c61cb80e326b6010403a8029008a1cd47bb80310b2602a2023c3ef243900b60dc8052805700ac03f860b29b6018a015c07b00fe182c4308019002a12ec071802700560bf42e787bf01520ebc225840d29b6520c0a1402b80f612eca58864301c602d4013860b10c20064009840d29b600ac9cd84010fc639dc0b780470a0a21cc2178409015201a421f9397075e00b41d6404790c200540768016805701ec32184bb004e038c03f860b10c200640098083085e02a4015806f2962218400c811710c2004c21780a90aea104404083c304c100ae00080e30976009c03d86430c1621840098083085e02a400a82b9081a15e42ba94b100fe125c02382bd055600aa023d4db082202141c58046810b021406f93d1009d021600f802b27a210dc5c0408380f612ec305840d29b6104438582d3010614143f18530810712eca58801701030c8c0c2407b80f601fe099860b0102014c0dc8861002a01fa040c60b10c20064398808105ba00bc3538169054a3082040c7330c16536c04080070975020630580bf10c2005465a85cf0686089203fce19184101ee30594db0db10086010822280bf000c08d405780ae0d8a029c653001e1932017c68727763f6c029816d0c7e003c03d805f0cca1cc40ac802e80f71a1c9dd805306a601ec0994053a776003c029407380024382037c72d05aa023a031c00f0015014e09280808067012c2f08292804f009c3ca8029024a1f8c019832d0caa0ff4117403380521f8c03180e309061214314800105823942013c0270d12038a013c61f005204943c780271046) (ReplayFast.packedGroup 5 0x34dc6eb803b0035009601a80078092007c00c8051006e0004002814100a2000400b8049000a0ee43aa8cd500a201243e880190022007c0008017000a003424b8125000e0ac411d80570872015433c863108fa1e2c1c6837f03b631b200cc01f0002001424b85270af21262008c01f0002005c0248497024a004437680030fa200a400c80250a4e0e142cb8dd700362f7c01dc6750cfa0a1a012c0190052005c00880030dda046c00f8049000a00e401b803f00d6009439787770772012c0ad803d0f1500660148049002e004400187d10dda046c00f8001092e00ec1fb8039006e0064386806b0cea012c33c8ac6807700a400b801100061bb400f8001092e00ec1ce833f27a213a42c78b08807700a400b801100061bb408d801f00020034092803b17c62c0433a81368077125c1d184e88053005c00886ed00922ddc6dd80290a8a0632014c0170022000c5fa86ed1b76007c0008049092e00ec45d80250e5e34b401b809b0052383c3b987770772012c03b803d9ed61aba01bc39d0889008e00f8001002e0124092800304be119c01b8f5b0086146a008c01101c6007c0008017000a1adc03090370cea0e7401192dd2439008e56886e90de2262c1c8877d19de1fbca1a87172612120401e804b029d0046071801f002e012424b832706ba0d8c02880230d6e2b4403090370efa09c41a5867502e215741ce804d0021008e348802280870e8c01b403f823601cc01cc07d008500c600182a2803f012400f81251b5e364c33a8051021e000483f401f803e00c45bb403580be005a018c0170062017c0188049003e04945b986750f62005c24b800301fe2d0458183a90b2e027c85a8035127900c6024801f168200c40288476806301240928b730cea0004878401f8092007c0288bd9024a344c0008d0d0cea525200fc0170006005c01f8049003e15e415185450061007e24b81bf008e38fc44988b50f62007c01f8017000201242a28031087218c401c86a30cf209543a9807500a5011e00f8049024a013c6d6805100e22fc402381210b02051c3c187e910fe157c25e930908c901460018016809f049401f801700aa15146eb40478092125c092807117e2019401a403f80923aba00fc049024a007c1ae92df007e08440008066807f15246da401f802e0124006854500620ac42f4801e8063012409286ed0006375c00d8bed0cfa0c8200bc001008e005c0248d80802f005c0238268803304941014017807e011c024824f0092005c02883bb02a2011c0248205001a125c09287e31fb639dc18f80b3003202cc5bb80310af201bc2a28dba8033364c70980df003100c60248205092e)) (q (ReplayFast.packedGroup 3 0x102c7b594f5000e0ba400580e900d24be4079400f800e0102006c013003a0c62001c0031b11002667a8020800f003c092832e800b000c19a80448007003406c80030012001c35b40038012004400f8001002e012424b8003000a149a001c0170022012400180058af200c2001c01700060024000801f000e2ddc0928e130196210c3f88d2d073a005c008800517ea04040b58e0f00aa046c22740098022007c00080170092125c193800300460a8c2bc800927a20fdc19e80d1042e009c0194009871601d43bd40078022000400b80050032001c012801b00063f8401c85ad0762002200dc0070032007c24b812500da) (ReplayFast.packedGroup 2 0x5001e002c9dd80070002308402c8133001a000c004805d163e08f407c807a801700040158e450c1600b4000860b10c20054003802b1c8a00bc20980a28003000400582c1000e000c02c400b9842002c98e85748017308497a800f26e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28709 : (runProg 6 (evenMask 217) (s28709,get4 s28709 0) p28709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h70 h76 h82 h86 h88 h90 h100 h102 h108 h112 h118 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z6803 u88 88),(R u1 Z3 1)⟩,⟨Z972,(R (R Z4561 u36 36) u100 100),(R Z7491 u88 88),Z972⟩,⟨(R Z1733 u36 36),(R (R Z5156 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2548 49),(R Z5799 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3735,(R (R Z6958 u70 70) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1171,(R Z4748 u76 76),(R Z7687 u118 118),Z1171⟩,⟨Z2004,Z5289,Z2004,Z2004⟩,⟨(R u127 Z2834 127),Z6028,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z471,(R Z4016 u102 102),Z7106,Z471⟩,⟨Z1341,(R (R Z4907 u76 76) u90 90),Z1341,Z1341⟩,⟨Z2155,(R Z5514 u90 90),Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R Z6224 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4236,(R Z7235 u82 82),(R Z719 u70 70)⟩,⟨Z1494,(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),Z1494,Z1494⟩,⟨Z2352,(R (R (R Z5708 u36 36) u100 100) u102 102),Z2352,Z2352⟩,⟨(R (R Z3229 u118 118) u128 128),Z6590,(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,Z6838,(R u65 Z26 65)⟩,⟨Z988,(R Z4612 u102 102),(R Z7512 u88 88),Z988⟩,⟨(R Z1788 u36 36),(R Z5188 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2622 113),(R Z5832 u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z269,Z3773,(R Z7000 u70 70),Z269⟩,⟨(R u22 Z1194 22),Z4781,Z7744,(R u22 Z1194 22)⟩,⟨Z2039,Z5312,Z2039,Z2039⟩,⟨Z2883,(R Z6072 u70 70),Z2883,Z2883⟩⟩,⟨⟨Z512,(R (R Z4068 u76 76) u90 90),(R Z7168 u118 118),Z512⟩,⟨Z1390,(R (R Z4928 u76 76) u102 102),Z1390,Z1390⟩,⟨(R Z2188 u108 108),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u44 Z3085 44),Z6314,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4378 u90 90),(R Z7275 u82 82),(R u79 Z749 79)⟩,⟨Z1513,(R Z5036 u76 76),Z1513,Z1513⟩,⟨Z2368,Z5736,Z2368,Z2368⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6702 u118 118),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R (R Z6904 u70 70) u82 82),(R u1 Z44 1)⟩,⟨Z1064,Z4682,(R Z7545 u88 88),Z1064⟩,⟨Z1912,(R (R Z5237 u36 36) u100 100),Z1912,Z1912⟩,⟨Z2680,(R Z5871 u112 112),Z2680,Z2680⟩⟩,⟨⟨Z353,Z3848,(R (R Z7039 u82 82) u88 88),Z353⟩,⟨Z1260,(R (R Z4822 u90 90) u112 112),Z1260,Z1260⟩,⟨Z2105,Z5461,Z2105,Z2105⟩,⟨(R u113 Z2946 113),Z6130,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z586,(R Z4104 u76 76),(R Z7191 u82 82),Z586⟩,⟨Z1407,(R (R Z4968 u76 76) u90 90),Z1407,Z1407⟩,⟨(R u44 Z2252 44),(R (R Z5581 u90 90) u112 112),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3125 63),(R (R Z6394 u88 88) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4448,Z7332,(R u15 Z766 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5054 u76 76),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,(R Z6730 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R (R Z6932 u70 70) u88 88),(R u65 Z127 65)⟩,⟨(R u22 Z1086 22),Z4730,Z7580,(R u22 Z1086 22)⟩,⟨Z1936,Z5266,Z1936,Z1936⟩,⟨(R u113 Z2739 113),(R Z5974 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z406,Z3883,(R Z7083 u88 88),Z406⟩,⟨Z1296,(R (R Z4865 u36 36) u100 100),Z1296,Z1296⟩,⟨Z2136,Z5485,Z2136,Z2136⟩,⟨Z2990,(R Z6184 u82 82),Z2990,Z2990⟩⟩,⟨⟨Z671,Z4158,(R (R (R Z7213 u82 82) u88 88) u118 118),Z671⟩,⟨(R Z1445 u76 76),(R (R (R Z4992 u36 36) u76 76) u100 100),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2319,(R Z5634 u112 112),Z2319,Z2319⟩,⟨Z3175,Z6446,Z3175,Z3175⟩⟩,⟨⟨Z922,Z4502,Z7416,Z922⟩,⟨Z1631,(R (R Z5111 u90 90) u112 112),Z1631,Z1631⟩,⟨(R u113 Z2531 113),(R (R Z5776 u36 36) u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z6757 u82 82),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,Z6812,(R u1 Z9 1)⟩,⟨Z976,(R (R (R Z4573 u36 36) u100 100) u112 112),(R Z7497 u88 88),Z976⟩,⟨Z1737,(R (R Z5161 u102 102) u112 112),Z1737,Z1737⟩,⟨(R u113 Z2569 113),(R (R Z5803 u102 102) u112 112),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3741,(R Z6970 u70 70),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R Z4754 u90 90),Z7701,(R Z1179 u88 88)⟩,⟨Z2015,Z5297,Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R Z6040 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z481,Z4032,(R Z7126 u118 118),Z481⟩,⟨Z1364,(R Z4914 u76 76),Z1364,Z1364⟩,⟨Z2169,(R Z5525 u90 90),Z2169,Z2169⟩,⟨(R u127 Z3049 127),(R Z6232 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4244,(R Z7244 u82 82),(R u15 Z726 15)⟩,⟨Z1499,(R (R Z5021 u76 76) u102 102),Z1499,Z1499⟩,⟨Z2356,(R (R Z5714 u36 36) u100 100),Z2356,Z2356⟩,⟨(R u63 Z3238 63),Z6600,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z6883 u118 118),(R u65 Z31 65)⟩,⟨Z1005,(R Z4634 u112 112),(R Z7523 u88 88),Z1005⟩,⟨(R Z1812 u100 100),(R Z5213 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),(R Z5839 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3797,(R Z7012 u70 70),(R u15 Z315 15)⟩,⟨(R u22 Z1198 22),Z4802,(R Z7757 u118 118),(R u22 Z1198 22)⟩,⟨Z2046,(R Z5428 u90 90),Z2046,Z2046⟩,⟨(R (R Z2906 u118 118) u128 128),(R (R Z6094 u70 70) u118 118),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4074 u76 76),(R Z7172 u118 118),(R u79 Z550 79)⟩,⟨Z1395,(R Z4934 u76 76),Z1395,Z1395⟩,⟨Z2230,(R (R Z5553 u90 90) u102 102),Z2230,Z2230⟩,⟨(R u44 Z3091 44),(R Z6343 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4396 u90 90),(R Z7282 u82 82),(R u79 Z753 79)⟩,⟨(R u22 Z1517 22),(R Z5040 u76 76),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2393,Z5741,Z2393,Z2393⟩,⟨(R u63 Z3268 63),(R Z6712 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R (R Z6908 u70 70) u82 82),(R u65 Z70 65)⟩,⟨(R Z1071 u86 86),Z4704,(R Z7553 u88 88),(R Z1071 u86 86)⟩,⟨(R Z1920 u102 102),Z5244,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2688,(R Z5898 u88 88),Z2688,Z2688⟩⟩,⟨⟨Z369,Z3861,(R Z7044 u82 82),Z369⟩,⟨(R Z1282 u90 90),Z4836,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2112,(R (R Z5466 u36 36) u100 100),Z2112,Z2112⟩,⟨(R u113 Z2955 113),Z6140,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4112 u76 76),(R (R Z7200 u82 82) u118 118),(R u15 Z630 15)⟩,⟨Z1411,(R (R Z4973 u76 76) u90 90),Z1411,Z1411⟩,⟨(R u44 Z2261 44),(R Z5599 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3136 63),Z6402,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4458,Z7350,(R u79 Z787 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5069 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2478,(R (R Z5761 u36 36) u100 100),Z2478,Z2478⟩,⟨Z3328,Z6736,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3684,(R Z6939 u70 70),Z141⟩,⟨(R u22 Z1090 22),(R Z4736 u76 76),Z7601,(R u22 Z1090 22)⟩,⟨Z1940,(R (R Z5271 u36 36) u100 100),Z1940,Z1940⟩,⟨(R Z2750 u118 118),Z5984,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3976 u76 76),(R Z7088 u88 88),(R u1 Z426 1)⟩,⟨Z1300,(R Z4879 u112 112),Z1300,Z1300⟩,⟨Z2141,(R Z5495 u112 112),Z2141,Z2141⟩,⟨Z2997,(R Z6192 u82 82),Z2997,Z2997⟩⟩,⟨⟨Z693,Z4184,(R Z7218 u82 82),Z693⟩,⟨Z1464,(R (R Z5003 u76 76) u102 102),Z1464,Z1464⟩,⟨Z2330,Z5650,Z2330,Z2330⟩,⟨Z3199,Z6472,Z3199,Z3199⟩⟩,⟨⟨Z948,Z4510,Z7425,Z948⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R Z5128 u36 36) u100 100),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2535 113),(R (R Z5781 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R Z6765 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z6818,(R u1 Z18 1)⟩,⟨Z980,(R (R Z4581 u36 36) u100 100),(R Z7501 u88 88),Z980⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5174 u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2594,(R Z5810 u102 102),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R Z6982 u70 70),(R u65 Z239 65)⟩,⟨(R u22 Z1184 22),Z4765,Z7715,(R u22 Z1184 22)⟩,⟨Z2027,Z5302,Z2027,Z2027⟩,⟨(R u127 Z2852 127),(R Z6052 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z485,Z4040,Z7133,Z485⟩,⟨Z1370,(R Z4918 u76 76),Z1370,Z1370⟩,⟨Z2179,(R (R Z5538 u90 90) u112 112),Z2179,Z2179⟩,⟨(R u127 Z3057 127),Z6260,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4252,(R Z7249 u82 82),(R u15 Z741 15)⟩,⟨(R u22 Z1505 22),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2360,(R Z5718 u102 102),Z2360,Z2360⟩,⟨(R u127 Z3255 127),Z6632,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R Z6892 u70 70),(R u1 Z36 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4644,(R (R Z7529 u88 88) u118 118),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1817,(R Z5222 u90 90),Z1817,Z1817⟩,⟨Z2647,(R Z5848 u112 112),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R (R Z7020 u70 70) u118 118),(R u79 Z331 79)⟩,⟨Z1207,Z4811,(R Z7801 u118 118),Z1207⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5441,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z6104 u82 82),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4082 u36 36) u76 76) u100 100),(R Z7177 u82 82),(R u79 Z557 79)⟩,⟨Z1399,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1399,Z1399⟩,⟨(R Z2238 u108 108),(R (R Z5558 u90 90) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3106,(R Z6354 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z758,(R Z4410 u90 90),(R (R Z7292 u82 82) u118 118),Z758⟩,⟨Z1529,(R Z5044 u76 76),Z1529,Z1529⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5748 u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3272 63),(R (R Z6717 u70 70) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R (R Z6913 u70 70) u82 82),(R u1 Z101 1)⟩,⟨(R u22 Z1077 22),(R Z4712 u112 112),(R Z7563 u88 88),(R u22 Z1077 22)⟩,⟨Z1928,(R Z5254 u112 112),Z1928,Z1928⟩,⟨(R Z2696 u100 100),(R Z5954 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z378,Z3874,(R (R Z7051 u82 82) u118 118),Z378⟩,⟨Z1287,Z4853,Z1287,Z1287⟩,⟨Z2122,(R (R Z5470 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2965,(R Z6164 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z647 79),Z4124,(R (R Z7204 u82 82) u88 88),(R u79 Z647 79)⟩,⟨Z1425,(R Z4980 u76 76),Z1425,Z1425⟩,⟨(R u44 (R Z2268 u36 36) 44),(R (R Z5610 u36 36) u100 100),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3152 127),Z6414,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4468,(R Z7395 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5093 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2522 49),(R (R Z5768 u36 36) u100 100),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3357,(R Z6748 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3697,(R (R Z6947 u70 70) u88 88),(R Z164 u36 36)⟩,⟨(R u22 Z1094 22),(R Z4740 u76 76),Z7614,(R u22 Z1094 22)⟩,⟨Z1944,(R (R Z5276 u36 36) u100 100),Z1944,Z1944⟩,⟨Z2767,Z5994,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z441 65),(R Z3994 u90 90),(R (R Z7093 u88 88) u118 118),(R u65 Z441 65)⟩,⟨Z1304,(R Z4894 u112 112),Z1304,Z1304⟩,⟨Z2146,(R Z5503 u112 112),Z2146,Z2146⟩,⟨Z3008,(R Z6200 u82 82),Z3008,Z3008⟩⟩,⟨⟨Z697,(R Z4200 u90 90),(R Z7223 u82 82),Z697⟩,⟨Z1470,(R (R Z5008 u76 76) u112 112),Z1470,Z1470⟩,⟨Z2343,(R (R (R Z5668 u36 36) u100 100) u112 112),Z2343,Z2343⟩,⟨Z3209,Z6500,Z3209,Z3209⟩⟩,⟨⟨Z961,(R Z4540 u112 112),(R Z7459 u118 118),Z961⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5145,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z5786 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z6776,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,Z6828,(R u65 Z22 65)⟩,⟨Z984,(R (R Z4588 u36 36) u100 100),(R Z7508 u88 88),Z984⟩,⟨Z1783,(R Z5179 u112 112),Z1783,Z1783⟩,⟨(R u49 Z2606 49),(R Z5814 u102 102),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3764,(R Z6993 u70 70),(R u22 Z261 22)⟩,⟨Z1189,(R (R Z4774 u36 36) u100 100),Z7729,Z1189⟩,⟨Z2032,(R Z5308 u112 112),Z2032,Z2032⟩,⟨Z2872,(R Z6064 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R Z507 u76 76),(R Z4052 u76 76),Z7148,(R Z507 u76 76)⟩,⟨Z1381,(R (R Z4923 u76 76) u90 90),Z1381,Z1381⟩,⟨(R Z2183 u108 108),(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3068,(R Z6294 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z745 79),(R Z4356 u112 112),(R (R Z7263 u82 82) u118 118),(R u79 Z745 79)⟩,⟨(R u22 Z1509 22),(R Z5030 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2364,(R Z5724 u102 102),Z2364,Z2364⟩,⟨(R u127 Z3259 127),Z6670,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R Z6900 u70 70),(R u1 Z40 1)⟩,⟨Z1023,(R Z4660 u112 112),(R Z7539 u88 88),Z1023⟩,⟨Z1885,(R Z5230 u90 90),Z1885,Z1885⟩,⟨Z2669,Z5860,Z2669,Z2669⟩⟩,⟨⟨(R u79 Z341 79),Z3831,(R (R Z7034 u70 70) u118 118),(R u79 Z341 79)⟩,⟨Z1248,(R (R (R Z4816 u36 36) u90 90) u100 100),Z1248,Z1248⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R Z5454 u36 36) u100 100),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u49 Z2929 49),Z6118,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4092 u76 76),(R (R Z7186 u82 82) u118 118),(R u44 Z580 44)⟩,⟨Z1403,(R (R Z4962 u76 76) u112 112),Z1403,Z1403⟩,⟨(R u44 Z2245 44),(R Z5569 u90 90),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6380 u88 88),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z762 15),Z4426,(R Z7311 u88 88),(R u15 Z762 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5050 u76 76),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z5753 u36 36) u100 100) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,(R Z6723 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R (R Z6918 u70 70) u88 88),(R u65 Z116 65)⟩,⟨(R u22 Z1082 22),(R Z4720 u112 112),Z7567,(R u22 Z1082 22)⟩,⟨Z1932,(R Z5259 u102 102),Z1932,Z1932⟩,⟨Z2700,(R Z5962 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3879,Z7073,(R (R Z402 u70 70) u88 88)⟩,⟨Z1292,Z4858,Z1292,Z1292⟩,⟨Z2131,(R (R Z5477 u102 102) u112 112),Z2131,Z2131⟩,⟨Z2984,(R Z6174 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z658 79),Z4142,(R (R Z7208 u82 82) u88 88),(R u79 Z658 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z4987 u76 76) u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2304,(R Z5619 u102 102),Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6428,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4484,(R Z7404 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1627,(R Z5104 u90 90),Z1627,Z1627⟩,⟨(R u113 Z2527 113),(R (R Z5772 u36 36) u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z6752 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3704,(R (R Z6952 u70 70) u88 88),(R Z188 u76 76)⟩,⟨Z1141,(R Z4744 u76 76),Z7629,Z1141⟩,⟨Z1983,(R Z5282 u102 102),Z1983,Z1983⟩,⟨Z2806,Z6018,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z4004,Z7099,(R u65 Z450 65)⟩,⟨Z1308,Z4901,Z1308,Z1308⟩,⟨(R u44 Z2151 44),Z5507,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3015 u90 90),(R Z6212 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z709,Z4208,(R Z7227 u82 82),Z709⟩,⟨Z1481,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1481,Z1481⟩,⟨Z2348,(R (R Z5676 u102 102) u112 112),Z2348,Z2348⟩,⟨(R (R Z3224 u118 118) u128 128),Z6558,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨Z967,(R (R (R Z4553 u36 36) u100 100) u102 102),Z7478,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5151 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R Z5794 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R Z6791 u118 118),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R (R Z6804 u88 88) u118 118),(R u1 Z5 1)⟩,⟨Z973,(R (R Z4564 u36 36) u100 100),(R Z7493 u88 88),Z973⟩,⟨(R Z1734 u36 36),(R Z5158 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2549 49),(R Z5800 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3737,(R Z6961 u70 70),(R (R Z193 u76 76) u100 100)⟩,⟨Z1174,(R Z4749 u76 76),Z7689,Z1174⟩,⟨Z2006,Z5290,Z2006,Z2006⟩,⟨(R u127 Z2837 127),(R Z6030 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z472,Z4018,Z7107,Z472⟩,⟨Z1343,(R Z4910 u76 76),Z1343,Z1343⟩,⟨Z2156,(R (R Z5517 u90 90) u112 112),Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R (R Z6226 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z721 u70 70),(R Z4238 u112 112),(R (R Z7236 u82 82) u118 118),(R Z721 u70 70)⟩,⟨Z1495,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1495,Z1495⟩,⟨Z2353,(R (R Z5710 u36 36) u100 100),Z2353,Z2353⟩,⟨(R u63 Z3232 63),(R Z6594 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R Z6846 u118 118),(R u65 Z27 65)⟩,⟨Z989,(R Z4616 u102 102),(R Z7515 u88 88),Z989⟩,⟨(R Z1789 u36 36),(R Z5208 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2623 113),(R Z5833 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z300,Z3774,(R (R Z7007 u70 70) u118 118),Z300⟩,⟨(R u22 Z1195 22),Z4782,(R Z7746 u118 118),(R u22 Z1195 22)⟩,⟨Z2040,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2040,Z2040⟩,⟨Z2884,(R Z6080 u70 70),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z518 15),(R Z4070 u76 76),Z7169,(R u15 Z518 15)⟩,⟨Z1392,(R Z4930 u76 76),Z1392,Z1392⟩,⟨Z2189,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2189,Z2189⟩,⟨Z3086,Z6318,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R (R Z7276 u82 82) u118 118),(R u79 Z750 79)⟩,⟨(R u22 Z1514 22),(R Z5037 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2380,Z5737,Z2380,Z2380⟩,⟨(R u63 Z3265 63),(R Z6704 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R (R Z6905 u70 70) u82 82),(R u1 Z45 1)⟩,⟨Z1065,Z4692,(R Z7549 u88 88),Z1065⟩,⟨Z1913,(R Z5238 u102 102),Z1913,Z1913⟩,⟨Z2682,Z5874,Z2682,Z2682⟩⟩,⟨⟨Z356,Z3849,(R Z7040 u82 82),Z356⟩,⟨Z1273,(R Z4823 u90 90),Z1273,Z1273⟩,⟨Z2107,Z5462,Z2107,Z2107⟩,⟨(R u113 Z2947 113),Z6132,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z618,(R (R Z4106 u76 76) u112 112),(R Z7193 u82 82),Z618⟩,⟨Z1408,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z1408,Z1408⟩,⟨(R u44 Z2254 44),(R (R Z5583 u90 90) u112 112),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3126 63),(R (R Z6396 u88 88) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4452,Z7336,(R u15 Z767 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5055 u76 76),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5758 u36 36) u100 100) u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,(R Z6731 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,(R Z6933 u70 70),(R u65 Z128 65)⟩,⟨(R u22 Z1087 22),Z4732,Z7584,(R u22 Z1087 22)⟩,⟨Z1937,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1937,Z1937⟩,⟨(R u113 Z2743 113),Z5978,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R Z7084 u88 88),(R u1 Z414 1)⟩,⟨Z1297,(R (R Z4866 u36 36) u100 100),Z1297,Z1297⟩,⟨(R u44 Z2138 44),Z5486,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2991,(R Z6186 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z688,Z4168,(R (R Z7214 u82 82) u88 88),Z688⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z4993 u76 76) u102 102),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2321,Z5636,Z2321,Z2321⟩,⟨Z3177,Z6448,Z3177,Z3177⟩⟩,⟨⟨Z937,Z4504,Z7419,Z937⟩,⟨Z1644,(R Z5112 u90 90),Z1644,Z1644⟩,⟨(R u113 Z2532 113),(R (R Z5777 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R Z6761 u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3500,Z6814,(R u1 Z10 1)⟩,⟨Z977,(R (R (R Z4574 u36 36) u100 100) u112 112),(R Z7498 u88 88),Z977⟩,⟨Z1758,(R Z5163 u102 102),Z1758,Z1758⟩,⟨(R u113 Z2570 113),(R Z5805 u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R Z6973 u70 70),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),Z4757,(R Z7703 u118 118),(R Z1180 u88 88)⟩,⟨Z2019,Z5298,Z2019,Z2019⟩,⟨(R u127 Z2847 127),(R Z6042 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z482,(R Z4034 u112 112),Z7127,Z482⟩,⟨Z1366,(R Z4915 u76 76),Z1366,Z1366⟩,⟨Z2170,(R (R (R Z5532 u36 36) u90 90) u100 100),Z2170,Z2170⟩,⟨(R u127 Z3050 127),(R Z6238 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4246,(R Z7245 u82 82),(R u15 Z728 15)⟩,⟨Z1500,(R (R Z5022 u76 76) u102 102),Z1500,Z1500⟩,⟨Z2357,(R (R Z5715 u36 36) u100 100),Z2357,Z2357⟩,⟨(R u63 Z3247 63),(R Z6622 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R (R Z6884 u70 70) u82 82),(R u65 Z32 65)⟩,⟨Z1006,(R Z4636 u112 112),(R Z7524 u88 88),Z1006⟩,⟨(R Z1813 u100 100),(R Z5218 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z5840,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3799,(R (R Z7014 u70 70) u118 118),(R u15 Z318 15)⟩,⟨Z1200,(R (R Z4803 u36 36) u100 100),Z7758,Z1200⟩,⟨Z2050,(R (R Z5433 u36 36) u100 100),Z2050,Z2050⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R Z6096 u70 70) u118 118),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4075 u76 76),(R Z7173 u82 82),(R u79 Z551 79)⟩,⟨Z1396,(R Z4935 u76 76),Z1396,Z1396⟩,⟨Z2235,(R (R Z5554 u90 90) u102 102),Z2235,Z2235⟩,⟨Z3093,Z6346,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z754 79),(R Z4400 u90 90),(R (R Z7288 u82 82) u118 118),(R u79 Z754 79)⟩,⟨(R u22 Z1518 22),(R Z5041 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5743 u112 112),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),(R Z6713 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R (R Z6909 u70 70) u82 82),Z88⟩,⟨(R Z1072 u86 86),Z4706,(R (R Z7555 u88 88) u118 118),(R Z1072 u86 86)⟩,⟨(R Z1922 u102 102),Z5245,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2691,Z5902,Z2691,Z2691⟩⟩,⟨⟨Z372,Z3866,(R Z7045 u82 82),Z372⟩,⟨(R Z1283 u90 90),(R Z4840 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2113,(R (R Z5467 u36 36) u100 100),Z2113,Z2113⟩,⟨(R u113 Z2956 113),Z6148,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4116 u76 76),(R Z7201 u82 82),(R u15 Z634 15)⟩,⟨Z1412,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1412,Z1412⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5601,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3137 63),Z6404,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4462,(R Z7351 u118 118),(R u79 Z792 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5070,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z6737,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z158,Z3686,(R (R Z6944 u70 70) u118 118),Z158⟩,⟨(R u22 Z1091 22),(R (R Z4737 u76 76) u90 90),Z7604,(R u22 Z1091 22)⟩,⟨Z1941,(R (R (R Z5273 u36 36) u100 100) u112 112),Z1941,Z1941⟩,⟨Z2755,Z5988,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z434 65),Z3980,(R Z7089 u88 88),(R u65 Z434 65)⟩,⟨Z1301,(R Z4885 u112 112),Z1301,Z1301⟩,⟨Z2142,Z5497,Z2142,Z2142⟩,⟨Z3002,(R Z6194 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z694,Z4186,(R Z7219 u82 82),Z694⟩,⟨Z1465,(R Z5004 u76 76),Z1465,Z1465⟩,⟨Z2338,(R (R Z5653 u36 36) u100 100),Z2338,Z2338⟩,⟨Z3200,(R Z6486 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z949,(R (R Z4514 u36 36) u100 100),Z7428,Z949⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R Z5138 u36 36) u100 100),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2537 113),(R (R (R Z5783 u36 36) u100 100) u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,Z6766,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z6825,(R u65 Z19 65)⟩,⟨Z981,(R (R Z4582 u36 36) u100 100),(R Z7502 u88 88),Z981⟩,⟨(R Z1762 u100 100),Z5175,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2596 49),(R (R Z5811 u102 102) u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3761,(R Z6984 u70 70),(R Z244 u70 70)⟩,⟨(R u22 Z1185 22),Z4769,(R Z7716 u118 118),(R u22 Z1185 22)⟩,⟨Z2028,(R Z5303 u112 112),Z2028,Z2028⟩,⟨Z2855,(R Z6056 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z492,Z4042,(R Z7135 u118 118),Z492⟩,⟨Z1371,(R Z4919 u76 76),Z1371,Z1371⟩,⟨Z2180,(R Z5539 u90 90),Z2180,Z2180⟩,⟨(R u127 Z3061 127),(R Z6286 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4330 u36 36) u100 100),(R Z7250 u82 82),(R u79 Z742 79)⟩,⟨Z1506,(R (R Z5026 u76 76) u102 102),Z1506,Z1506⟩,⟨Z2361,(R (R Z5721 u102 102) u112 112),Z2361,Z2361⟩,⟨(R u127 Z3256 127),Z6660,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,(R Z6895 u70 70),(R u1 Z37 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4646,(R Z7530 u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1871,(R Z5223 u90 90),Z1871,Z1871⟩,⟨Z2656,(R Z5853 u112 112),Z2656,Z2656⟩⟩,⟨⟨(R u79 Z334 79),Z3827,(R Z7026 u70 70),(R u79 Z334 79)⟩,⟨Z1235,Z4812,(R Z7813 u118 118),Z1235⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z5444 u36 36) u100 100),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2920 49),Z6108,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4084 u36 36) u76 76) u100 100),(R Z7178 u82 82),(R Z562 u76 76)⟩,⟨Z1400,(R (R Z4957 u76 76) u102 102),Z1400,Z1400⟩,⟨(R Z2240 u108 108),(R Z5566 u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3112,(R Z6362 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z759 15),(R Z4412 u90 90),Z7296,(R u15 Z759 15)⟩,⟨Z1530,(R Z5045 u76 76),Z1530,Z1530⟩,⟨(R Z2399 u102 102),(R Z5749 u112 112),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3273 63),(R Z6719 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,(R (R Z6914 u70 70) u82 82),(R u1 Z103 1)⟩,⟨(R u22 Z1079 22),(R Z4714 u112 112),(R (R Z7564 u88 88) u118 118),(R u22 Z1079 22)⟩,⟨Z1929,Z5255,Z1929,Z1929⟩,⟨(R Z2697 u100 100),(R Z5956 u70 70),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z386,Z3875,(R Z7052 u82 82),Z386⟩,⟨Z1289,(R Z4855 u112 112),Z1289,Z1289⟩,⟨Z2125,(R (R Z5471 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2977,Z6168,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z648 79),(R Z4134 u90 90),(R (R Z7205 u82 82) u88 88),(R u79 Z648 79)⟩,⟨Z1427,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1427,Z1427⟩,⟨Z2295,(R (R (R Z5613 u36 36) u100 100) u112 112),Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6416,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4470,(R Z7397 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5098 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z5769 u36 36) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z6749 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3699,(R (R Z6948 u70 70) u88 88),(R Z165 u36 36)⟩,⟨(R u22 Z1095 22),(R (R (R Z4741 u36 36) u76 76) u100 100),Z7619,(R u22 Z1095 22)⟩,⟨Z1948,(R Z5277 u102 102),Z1948,Z1948⟩,⟨(R u22 Z2768 22),Z5996,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3996 u90 90),(R Z7094 u88 88),(R u65 Z446 65)⟩,⟨Z1305,(R Z4898 u112 112),Z1305,Z1305⟩,⟨(R u44 Z2148 44),(R Z5504 u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3012,(R Z6202 u82 82),Z3012,Z3012⟩⟩,⟨⟨Z703,Z4202,(R Z7224 u82 82),Z703⟩,⟨Z1471,(R Z5009 u76 76),Z1471,Z1471⟩,⟨Z2344,(R (R Z5670 u36 36) u100 100),Z2344,Z2344⟩,⟨Z3210,Z6512,Z3210,Z3210⟩⟩,⟨⟨Z964,Z4542,Z7460,Z964⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5146,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,(R (R Z5787 u36 36) u100 100),Z2541,Z2541⟩,⟨Z3458,(R Z6777 u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,Z6835,(R u65 Z23 65)⟩,⟨Z985,(R Z4596 u102 102),(R Z7509 u88 88),Z985⟩,⟨Z1784,(R Z5183 u112 112),Z1784,Z1784⟩,⟨(R u49 Z2608 49),(R Z5816 u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z262,Z3765,(R Z6994 u70 70),Z262⟩,⟨Z1191,(R Z4775 u102 102),(R Z7730 u118 118),Z1191⟩,⟨Z2033,(R Z5309 u112 112),Z2033,Z2033⟩,⟨Z2875,(R Z6066 u70 70),Z2875,Z2875⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4056 u76 76),(R Z7150 u118 118),(R (R Z508 u76 76) u90 90)⟩,⟨Z1382,(R Z4924 u76 76),Z1382,Z1382⟩,⟨(R Z2184 u108 108),(R (R (R Z5544 u36 36) u90 90) u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3071,Z6298,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z746 79),Z4364,(R Z7264 u82 82),(R u79 Z746 79)⟩,⟨Z1510,(R (R Z5032 u76 76) u112 112),Z1510,Z1510⟩,⟨Z2365,(R Z5728 u112 112),Z2365,Z2365⟩,⟨(R u127 Z3260 127),Z6672,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R (R Z6901 u70 70) u82 82),(R u1 Z41 1)⟩,⟨(R u22 Z1025 22),Z4668,(R Z7542 u88 88),(R u22 Z1025 22)⟩,⟨Z1886,(R (R Z5231 u90 90) u112 112),Z1886,Z1886⟩,⟨(R Z2670 u36 36),Z5868,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z343 79),Z3832,(R (R Z7036 u70 70) u118 118),(R u79 Z343 79)⟩,⟨Z1251,(R (R Z4817 u90 90) u102 102),Z1251,Z1251⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z5455 u102 102),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2932 49),Z6120,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4096 u76 76),(R (R Z7188 u82 82) u88 88),(R u44 Z581 44)⟩,⟨Z1404,(R Z4963 u76 76),Z1404,Z1404⟩,⟨(R u44 Z2246 44),(R Z5571 u90 90),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3122 u108 108) u128 128),(R Z6388 u88 88),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4432 u36 36) u100 100),(R Z7313 u88 88),(R u15 Z763 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5051 u76 76) u112 112),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5754 u36 36) u100 100) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3319,(R Z6727 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R Z6920 u70 70),(R u65 Z117 65)⟩,⟨(R u22 Z1083 22),Z4722,Z7569,(R u22 Z1083 22)⟩,⟨Z1933,Z5261,Z1933,Z1933⟩,⟨(R u49 Z2706 49),(R Z5964 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3880,Z7076,(R (R Z403 u70 70) u88 88)⟩,⟨Z1293,(R (R (R Z4859 u36 36) u100 100) u102 102),Z1293,Z1293⟩,⟨Z2133,(R Z5478 u102 102),Z2133,Z2133⟩,⟨Z2986,(R (R Z6178 u82 82) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z659 79),Z4146,(R (R Z7209 u82 82) u88 88),(R u79 Z659 79)⟩,⟨(R Z1442 u90 90),(R Z4988 u76 76),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2312,(R (R Z5621 u102 102) u112 112),Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z6438,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u22 Z875 22),Z4488,(R (R Z7409 u88 88) u118 118),(R u22 Z875 22)⟩,⟨Z1628,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1628,Z1628⟩,⟨(R u113 Z2528 113),(R (R Z5773 u36 36) u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R Z6753 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3706,(R (R Z6955 u70 70) u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1153,(R Z4745 u76 76),(R Z7632 u118 118),Z1153⟩,⟨Z1998,(R Z5283 u102 102),Z1998,Z1998⟩,⟨(R u63 Z2814 63),(R Z6022 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4006,Z7100,(R u65 Z452 65)⟩,⟨Z1309,Z4902,Z1309,Z1309⟩,⟨(R u44 Z2152 44),Z5508,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3016 u90 90),(R Z6218 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z713,(R (R Z4214 u36 36) u100 100),(R Z7229 u82 82),Z713⟩,⟨Z1482,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1482,Z1482⟩,⟨Z2349,(R Z5678 u102 102),Z2349,Z2349⟩,⟨(R (R Z3225 u118 118) u128 128),(R Z6562 u118 118),(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨Z969,(R (R (R Z4554 u36 36) u100 100) u102 102),(R Z7486 u118 118),Z969⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),(R Z5796 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R Z6793 u88 88),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,Z6810,(R u1 Z6 1)⟩,⟨Z974,(R (R Z4568 u36 36) u100 100),(R Z7494 u88 88),Z974⟩,⟨(R Z1735 u36 36),(R Z5159 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2550 49),(R Z5801 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z194,Z3738,(R Z6963 u70 70),Z194⟩,⟨(R Z1176 u88 88),(R Z4750 u76 76),Z7693,(R Z1176 u88 88)⟩,⟨Z2009,Z5292,Z2009,Z2009⟩,⟨(R u127 Z2840 127),(R (R Z6034 u70 70) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z475,Z4020,(R Z7116 u118 118),Z475⟩,⟨Z1355,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1355,Z1355⟩,⟨Z2167,(R Z5518 u90 90),Z2167,Z2167⟩,⟨(R u63 Z3037 63),(R (R Z6228 u82 82) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4240 u112 112),(R Z7237 u82 82),(R Z722 u70 70)⟩,⟨Z1496,(R (R (R Z5019 u36 36) u76 76) u100 100),Z1496,Z1496⟩,⟨Z2354,(R (R Z5711 u36 36) u100 100),Z2354,Z2354⟩,⟨(R u63 Z3234 63),(R Z6596 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z6854 u118 118),(R u65 Z28 65)⟩,⟨Z990,(R Z4620 u102 102),(R Z7519 u88 88),Z990⟩,⟨Z1791,Z5211,Z1791,Z1791⟩,⟨(R u113 Z2624 113),Z5835,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,(R Z7008 u70 70),(R u15 Z308 15)⟩,⟨(R u22 Z1196 22),Z4783,Z7750,(R u22 Z1196 22)⟩,⟨Z2044,(R Z5424 u90 90),Z2044,Z2044⟩,⟨Z2885,(R Z6088 u70 70),Z2885,Z2885⟩⟩,⟨⟨(R u15 Z519 15),(R Z4071 u76 76),(R Z7170 u118 118),(R u15 Z519 15)⟩,⟨Z1393,(R Z4931 u76 76),Z1393,Z1393⟩,⟨(R u44 Z2191 44),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3087 44),Z6338,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4388 u90 90) u102 102),(R Z7277 u82 82),(R u79 Z751 79)⟩,⟨(R u22 Z1515 22),(R (R Z5038 u76 76) u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2381,(R Z5739 u112 112),Z2381,Z2381⟩,⟨(R u63 Z3266 63),Z6706,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R (R Z6906 u70 70) u82 82),(R u65 Z63 65)⟩,⟨Z1069,(R Z4696 u112 112),(R (R Z7550 u88 88) u118 118),Z1069⟩,⟨(R Z1918 u102 102),Z5240,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2684,(R Z5886 u82 82),Z2684,Z2684⟩⟩,⟨⟨Z359,Z3854,(R Z7041 u82 82),Z359⟩,⟨Z1274,(R Z4829 u102 102),Z1274,Z1274⟩,⟨Z2108,(R (R (R Z5464 u36 36) u100 100) u102 102),Z2108,Z2108⟩,⟨(R u113 Z2952 113),Z6134,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4108 u76 76) u112 112),(R Z7195 u82 82),(R u15 Z621 15)⟩,⟨Z1409,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1409,Z1409⟩,⟨(R u44 Z2255 44),(R Z5589 u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3127 63),(R Z6398 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4454 u112 112),Z7340,(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5058,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5759 u36 36) u100 100) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,Z6733,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z6934 u70 70),(R u65 Z129 65)⟩,⟨(R u22 Z1088 22),(R Z4733 u76 76),Z7587,(R u22 Z1088 22)⟩,⟨Z1938,(R (R Z5269 u36 36) u100 100),Z1938,Z1938⟩,⟨(R u113 Z2744 113),Z5980,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R Z7085 u88 88),(R u1 Z415 1)⟩,⟨Z1298,(R Z4868 u102 102),Z1298,Z1298⟩,⟨(R u44 Z2139 44),(R Z5490 u112 112),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2992,(R Z6188 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z689,Z4172,(R Z7216 u82 82),Z689⟩,⟨Z1447,(R (R Z4998 u76 76) u112 112),Z1447,Z1447⟩,⟨Z2326,Z5637,Z2326,Z2326⟩,⟨Z3194,Z6452,Z3194,Z3194⟩⟩,⟨⟨Z940,Z4506,(R Z7421 u118 118),Z940⟩,⟨(R Z1653 u88 88),(R Z5114 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2533 113),(R (R Z5778 u36 36) u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,(R (R Z6762 u82 82) u118 118),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R Z6816 u118 118),(R u1 Z12 1)⟩,⟨Z978,(R (R (R Z4575 u36 36) u100 100) u112 112),(R (R Z7499 u88 88) u118 118),Z978⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5164 u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),(R Z5806 u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R Z6976 u70 70),(R u65 Z232 65)⟩,⟨Z1181,Z4761,Z7708,Z1181⟩,⟨Z2024,(R Z5299 u112 112),Z2024,Z2024⟩,⟨(R u127 Z2849 127),(R (R Z6046 u70 70) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z483,(R Z4036 u112 112),Z7129,Z483⟩,⟨Z1367,(R Z4916 u76 76),Z1367,Z1367⟩,⟨Z2171,(R (R Z5533 u90 90) u102 102),Z2171,Z2171⟩,⟨(R u127 Z3051 127),(R Z6240 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4248,(R (R Z7246 u82 82) u118 118),(R u15 Z731 15)⟩,⟨Z1501,(R (R Z5023 u76 76) u102 102),Z1501,Z1501⟩,⟨Z2358,(R (R Z5716 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u127 Z3253 127),(R Z6624 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R (R Z6887 u70 70) u88 88),(R u65 Z34 65)⟩,⟨Z1016,Z4638,(R Z7527 u88 88),Z1016⟩,⟨(R Z1814 u100 100),Z5219,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),(R Z5843 u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3800,(R Z7015 u70 70),(R u15 Z320 15)⟩,⟨Z1201,(R Z4809 u112 112),(R Z7764 u118 118),Z1201⟩,⟨(R Z2056 u36 36),(R Z5434 u102 102),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),(R Z6100 u70 70),(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4076 u76 76),(R (R Z7174 u82 82) u88 88),(R u79 Z555 79)⟩,⟨Z1397,(R Z4954 u76 76),Z1397,Z1397⟩,⟨(R Z2236 u108 108),(R (R (R Z5555 u90 90) u102 102) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3099,(R Z6350 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4406 u90 90) u112 112),(R Z7289 u82 82),(R u79 Z755 79)⟩,⟨Z1519,(R Z5042 u76 76),Z1519,Z1519⟩,⟨(R (R Z2396 u102 102) u112 112),Z5744,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),(R (R Z6714 u70 70) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R (R Z6910 u70 70) u82 82),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),Z4708,(R Z7556 u88 88),(R Z1074 u86 86)⟩,⟨Z1925,(R (R Z5248 u36 36) u100 100),Z1925,Z1925⟩,⟨(R Z2694 u100 100),Z5906,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z375,Z3868,(R Z7046 u82 82),Z375⟩,⟨(R Z1285 u90 90),(R Z4845 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2115,(R (R Z5468 u36 36) u100 100),Z2115,Z2115⟩,⟨(R u113 Z2958 113),Z6154,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4118 u76 76),(R (R Z7202 u82 82) u88 88),(R u79 Z645 79)⟩,⟨Z1413,(R (R Z4976 u76 76) u90 90),Z1413,Z1413⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5604 u112 112),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3140 63),Z6408,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4464,Z7359,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5071,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),(R (R Z5765 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,(R Z6746 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z162,Z3688,(R Z6945 u70 70),Z162⟩,⟨(R u22 Z1092 22),(R Z4738 u76 76),Z7608,(R u22 Z1092 22)⟩,⟨Z1942,(R (R Z5274 u36 36) u100 100),Z1942,Z1942⟩,⟨Z2756,Z5990,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z437 65),Z3982,(R Z7091 u88 88),(R u65 Z437 65)⟩,⟨Z1302,(R Z4890 u112 112),Z1302,Z1302⟩,⟨Z2143,(R Z5499 u112 112),Z2143,Z2143⟩,⟨Z3003,(R Z6196 u82 82),Z3003,Z3003⟩⟩,⟨⟨Z695,Z4188,(R Z7220 u82 82),Z695⟩,⟨Z1467,(R Z5006 u76 76),Z1467,Z1467⟩,⟨Z2340,Z5656,Z2340,Z2340⟩,⟨Z3201,(R Z6488 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z950,(R (R Z4516 u36 36) u100 100),(R Z7432 u118 118),Z950⟩,⟨Z1659,Z5141,Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R (R (R Z5784 u36 36) u100 100) u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3454,Z6767,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z6826,(R u65 Z20 65)⟩,⟨Z982,(R (R Z4584 u36 36) u100 100),(R Z7504 u88 88),Z982⟩,⟨(R Z1763 u102 102),Z5177,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2597 49),(R (R Z5812 u102 102) u112 112),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z249,Z3762,(R (R Z6990 u70 70) u118 118),Z249⟩,⟨(R u22 Z1186 22),(R Z4770 u90 90),Z7727,(R u22 Z1186 22)⟩,⟨Z2029,Z5304,Z2029,Z2029⟩,⟨Z2859,(R Z6060 u70 70),Z2859,Z2859⟩⟩,⟨⟨Z503,Z4044,Z7136,Z503⟩,⟨Z1375,(R Z4920 u76 76),Z1375,Z1375⟩,⟨Z2181,(R Z5540 u90 90),Z2181,Z2181⟩,⟨(R u127 Z3062 127),(R Z6288 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4348,(R Z7254 u82 82),(R u79 Z743 79)⟩,⟨Z1507,(R (R Z5027 u76 76) u102 102),Z1507,Z1507⟩,⟨Z2362,(R Z5722 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3257 127),Z6662,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R Z6898 u70 70),(R u1 Z38 1)⟩,⟨(R Z1021 u88 88),Z4652,(R Z7532 u88 88),(R Z1021 u88 88)⟩,⟨Z1873,(R Z5224 u90 90),Z1873,Z1873⟩,⟨Z2665,(R Z5857 u112 112),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z335 79),Z3829,(R (R Z7032 u70 70) u118 118),(R u79 Z335 79)⟩,⟨Z1236,(R Z4813 u90 90),(R Z7828 u118 118),Z1236⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5450 u112 112),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u49 Z2921 49),Z6110,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4086 u76 76) u102 102),(R Z7181 u82 82),(R u44 Z578 44)⟩,⟨Z1401,(R Z4958 u76 76),Z1401,Z1401⟩,⟨Z2241,(R Z5567 u90 90),Z2241,Z2241⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z6364 u88 88),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4418 u90 90),(R Z7308 u88 88),(R u15 Z760 15)⟩,⟨Z1536,(R (R Z5047 u76 76) u112 112),Z1536,Z1536⟩,⟨(R (R Z2400 u102 102) u112 112),Z5750,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),(R Z6720 u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R (R (R Z6915 u70 70) u82 82) u118 118),(R u1 Z104 1)⟩,⟨(R u22 Z1080 22),(R Z4716 u112 112),(R Z7565 u88 88),(R u22 Z1080 22)⟩,⟨Z1930,Z5256,Z1930,Z1930⟩,⟨(R Z2698 u100 100),Z5958,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z397,Z3876,Z7055,Z397⟩,⟨Z1290,Z4856,Z1290,Z1290⟩,⟨Z2128,(R (R Z5472 u36 36) u100 100),Z2128,Z2128⟩,⟨Z2978,(R Z6170 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z656 79),(R Z4136 u90 90),(R (R Z7206 u82 82) u88 88),(R u79 Z656 79)⟩,⟨Z1429,(R (R Z4982 u76 76) u102 102),Z1429,Z1429⟩,⟨Z2300,(R (R Z5614 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6424,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4476 u36 36) u100 100),(R Z7399 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1606,Z5099,Z1606,Z1606⟩,⟨(R u113 Z2525 113),(R (R (R Z5770 u36 36) u100 100) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,(R (R Z6750 u82 82) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z173,Z3701,(R (R Z6949 u70 70) u88 88),Z173⟩,⟨(R u22 Z1096 22),(R (R Z4742 u76 76) u102 102),Z7622,(R u22 Z1096 22)⟩,⟨Z1977,(R Z5279 u102 102),Z1977,Z1977⟩,⟨(R u22 Z2769 22),Z6008,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z447 65),Z3998,Z7096,(R u65 Z447 65)⟩,⟨Z1306,(R Z4899 u112 112),Z1306,Z1306⟩,⟨(R u44 Z2149 44),(R Z5505 u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z3013 u90 90),(R Z6208 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z704,Z4204,(R (R Z7225 u82 82) u118 118),Z704⟩,⟨Z1478,(R Z5010 u76 76),Z1478,Z1478⟩,⟨Z2345,(R (R Z5671 u36 36) u100 100),Z2345,Z2345⟩,⟨Z3213,Z6532,Z3213,Z3213⟩⟩,⟨⟨Z965,Z4544,(R Z7466 u118 118),Z965⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z5788 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,Z6782,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,Z6836,(R u65 Z24 65)⟩,⟨Z986,(R Z4604 u102 102),(R (R Z7510 u88 88) u118 118),Z986⟩,⟨(R Z1786 u36 36),Z5186,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2610 49),(R Z5824 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3767,(R Z6997 u70 70),(R u22 Z263 22)⟩,⟨Z1192,Z4776,(R Z7732 u118 118),Z1192⟩,⟨Z2034,Z5310,Z2034,Z2034⟩,⟨Z2878,(R Z6068 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4064 u76 76),(R Z7161 u118 118),(R (R Z509 u76 76) u90 90)⟩,⟨Z1387,(R Z4926 u76 76),Z1387,Z1387⟩,⟨(R Z2185 u108 108),(R (R (R Z5545 u36 36) u90 90) u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u44 Z3079 44),Z6302,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4372 u90 90),(R (R Z7270 u82 82) u118 118),(R u79 Z747 79)⟩,⟨(R u22 Z1511 22),(R Z5033 u76 76),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2366,Z5732,Z2366,Z2366⟩,⟨(R u127 Z3261 127),(R Z6696 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R (R Z6902 u70 70) u82 82),(R u1 Z42 1)⟩,⟨Z1037,Z4672,(R Z7543 u88 88),Z1037⟩,⟨Z1894,(R Z5232 u90 90),Z1894,Z1894⟩,⟨(R Z2671 u36 36),(R Z5869 u112 112),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R Z7037 u82 82),(R u79 Z344 79)⟩,⟨Z1254,(R Z4819 u90 90),Z1254,Z1254⟩,⟨Z2083,Z5456,Z2083,Z2083⟩,⟨(R u113 Z2940 113),Z6124,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4098 u76 76),(R Z7189 u82 82),(R u44 Z583 44)⟩,⟨Z1405,(R Z4964 u76 76),Z1405,Z1405⟩,⟨(R u44 Z2248 44),(R (R Z5573 u90 90) u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z6390 u88 88),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z764 15),Z4438,(R Z7317 u88 88),(R u15 Z764 15)⟩,⟨(R Z1549 u90 90),(R (R Z5052 u76 76) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5755 u36 36) u100 100) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,(R Z6728 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R Z6929 u70 70),(R u65 Z118 65)⟩,⟨(R u22 Z1084 22),Z4724,Z7572,(R u22 Z1084 22)⟩,⟨Z1934,(R Z5264 u112 112),Z1934,Z1934⟩,⟨(R u49 Z2707 49),Z5968,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z404 u88 88),Z3881,(R Z7080 u118 118),(R Z404 u88 88)⟩,⟨Z1294,(R (R Z4860 u36 36) u100 100),Z1294,Z1294⟩,⟨Z2134,(R Z5479 u102 102),Z2134,Z2134⟩,⟨Z2988,(R (R Z6180 u82 82) u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4152 u36 36) u100 100),(R (R Z7211 u82 82) u88 88),(R u79 Z660 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4989 u76 76),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2317,(R Z5622 u102 102),Z2317,Z2317⟩,⟨(R u127 Z3165 127),(R Z6442 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z888,(R Z4498 u112 112),(R Z7410 u88 88),Z888⟩,⟨Z1629,(R (R Z5106 u90 90) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2529 113),(R (R Z5774 u36 36) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,(R Z6755 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3729,(R (R Z6956 u70 70) u88 88),(R Z190 u100 100)⟩,⟨Z1167,(R Z4746 u76 76),(R Z7641 u118 118),Z1167⟩,⟨Z2001,Z5286,Z2001,Z2001⟩,⟨(R u63 Z2815 63),(R Z6024 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z455,Z4008,Z7101,Z455⟩,⟨Z1310,(R Z4904 u76 76),Z1310,Z1310⟩,⟨Z2153,(R Z5510 u90 90),Z2153,Z2153⟩,⟨(R Z3017 u90 90),(R Z6220 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z716,(R Z4220 u102 102),(R Z7231 u82 82),Z716⟩,⟨Z1490,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1490,Z1490⟩,⟨Z2350,(R Z5683 u112 112),Z2350,Z2350⟩,⟨(R Z3226 u128 128),(R Z6564 u118 118),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z970,(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z7488 u118 118),Z970⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5154 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),(R Z5797 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R Z6794 u88 88),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3496,Z6811,(R u1 Z8 1)⟩,⟨Z975,(R (R Z4572 u36 36) u100 100),(R Z7495 u88 88),Z975⟩,⟨(R Z1736 u36 36),(R Z5160 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2551 49),(R Z5802 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R (R Z6969 u70 70) u118 118),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),Z4753,(R Z7695 u118 118),(R Z1177 u88 88)⟩,⟨Z2013,Z5296,Z2013,Z2013⟩,⟨(R u127 Z2841 127),(R (R Z6036 u70 70) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z478,Z4024,Z7117,Z478⟩,⟨Z1356,(R (R Z4912 u76 76) u102 102),Z1356,Z1356⟩,⟨Z2168,(R Z5519 u90 90),Z2168,Z2168⟩,⟨(R u127 Z3045 127),(R Z6230 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z723 u70 70),Z4242,(R Z7239 u82 82),(R Z723 u70 70)⟩,⟨Z1497,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1497,Z1497⟩,⟨Z2355,(R (R (R Z5713 u36 36) u100 100) u112 112),Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z6598,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R Z6881 u118 118),(R u65 Z30 65)⟩,⟨Z1004,Z4630,(R (R Z7520 u88 88) u118 118),Z1004⟩,⟨Z1808,(R (R Z5212 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z5838,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,(R Z7009 u70 70),(R u15 Z309 15)⟩,⟨(R u22 Z1197 22),(R Z4799 u90 90),(R Z7752 u118 118),(R u22 Z1197 22)⟩,⟨Z2045,(R (R Z5427 u90 90) u112 112),Z2045,Z2045⟩,⟨Z2891,(R Z6090 u70 70),Z2891,Z2891⟩⟩,⟨⟨(R u15 Z531 15),(R Z4072 u76 76),Z7171,(R u15 Z531 15)⟩,⟨Z1394,(R (R Z4933 u76 76) u112 112),Z1394,Z1394⟩,⟨(R u44 Z2198 44),(R (R Z5552 u90 90) u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3088 44),(R Z6342 u118 118),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4392 u90 90),(R (R Z7281 u82 82) u118 118),(R u79 Z752 79)⟩,⟨Z1516,(R Z5039 u76 76),Z1516,Z1516⟩,⟨Z2384,Z5740,Z2384,Z2384⟩,⟨(R u63 Z3267 63),(R Z6710 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R (R Z6907 u70 70) u82 82),(R u65 Z65 65)⟩,⟨(R Z1070 u86 86),Z4698,(R Z7551 u88 88),(R Z1070 u86 86)⟩,⟨(R Z1919 u102 102),(R Z5243 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2686,Z5890,Z2686,Z2686⟩⟩,⟨⟨Z365,Z3860,(R Z7042 u82 82),Z365⟩,⟨Z1280,(R Z4834 u112 112),Z1280,Z1280⟩,⟨Z2110,(R (R Z5465 u36 36) u100 100),Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z6136,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4110 u76 76),(R Z7196 u82 82),(R u15 Z622 15)⟩,⟨Z1410,(R (R Z4972 u76 76) u90 90),Z1410,Z1410⟩,⟨(R u44 Z2258 44),(R (R Z5598 u36 36) u100 100),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3128 63),(R Z6400 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4456 u112 112),(R Z7341 u118 118),(R u79 Z786 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5063 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u44 Z2465 44),(R (R (R Z5760 u36 36) u100 100) u102 102),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3327,Z6735,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R Z6935 u70 70),(R u65 Z130 65)⟩,⟨(R u22 Z1089 22),(R Z4734 u76 76),Z7589,(R u22 Z1089 22)⟩,⟨Z1939,(R (R Z5270 u36 36) u100 100),Z1939,Z1939⟩,⟨(R u113 Z2745 113),Z5982,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3974 u76 76),(R Z7087 u88 88),(R u1 Z424 1)⟩,⟨Z1299,(R (R Z4872 u102 102) u112 112),Z1299,Z1299⟩,⟨(R u44 Z2140 44),Z5492,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2994,(R Z6190 u82 82),Z2994,Z2994⟩⟩,⟨⟨Z692,(R Z4176 u112 112),(R Z7217 u82 82),Z692⟩,⟨Z1452,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1452,Z1452⟩,⟨Z2329,(R Z5647 u112 112),Z2329,Z2329⟩,⟨Z3195,Z6468,Z3195,Z3195⟩⟩,⟨⟨Z941,Z4508,Z7423,Z941⟩,⟨(R (R Z1654 u88 88) u128 128),Z5120,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2534 113),(R (R (R Z5779 u36 36) u100 100) u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R Z6763 u82 82),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,Z6817,(R u1 Z15 1)⟩,⟨Z979,(R (R (R Z4576 u36 36) u100 100) u112 112),(R Z7500 u88 88),Z979⟩,⟨(R (R Z1760 u100 100) u102 102),Z5173,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z5807 u102 102) u112 112),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R (R Z6980 u70 70) u118 118),(R u65 Z237 65)⟩,⟨(R u22 Z1183 22),(R Z4764 u112 112),(R Z7710 u118 118),(R u22 Z1183 22)⟩,⟨Z2025,Z5301,Z2025,Z2025⟩,⟨(R u127 Z2850 127),(R Z6050 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z484,Z4038,Z7131,Z484⟩,⟨Z1369,(R (R Z4917 u76 76) u112 112),Z1369,Z1369⟩,⟨Z2172,(R Z5535 u90 90),Z2172,Z2172⟩,⟨(R u127 Z3056 127),Z6256,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4250,(R Z7247 u82 82),(R u15 Z732 15)⟩,⟨(R u22 Z1502 22),(R (R Z5024 u76 76) u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2359,(R Z5717 u102 102),Z2359,Z2359⟩,⟨(R u127 Z3254 127),Z6628,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z6890 u70 70),Z35⟩,⟨(R (R Z1017 u82 82) u88 88),Z4640,(R Z7528 u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1815 u100 100),Z5220,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),(R Z5847 u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R Z7018 u70 70),(R u79 Z328 79)⟩,⟨Z1202,Z4810,(R Z7766 u118 118),Z1202⟩,⟨Z2066,(R Z5439 u112 112),Z2066,Z2066⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6102 u82 82),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z7176 u82 82),(R u79 Z556 79)⟩,⟨Z1398,(R Z4955 u76 76),Z1398,Z1398⟩,⟨(R Z2237 u108 108),(R (R Z5556 u90 90) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3101,(R Z6352 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4408 u90 90) u112 112),(R (R Z7290 u82 82) u118 118),(R u79 Z757 79)⟩,⟨(R u22 Z1520 22),(R (R Z5043 u76 76) u112 112),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2397 u112 112),(R Z5747 u112 112),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3271 63),(R Z6716 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R (R Z6911 u70 70) u82 82),(R u1 Z92 1)⟩,⟨Z1075,(R Z4710 u112 112),(R (R Z7562 u88 88) u118 118),Z1075⟩,⟨Z1927,Z5253,Z1927,Z1927⟩,⟨Z2695,Z5930,Z2695,Z2695⟩⟩,⟨⟨Z377,Z3873,(R Z7050 u82 82),Z377⟩,⟨(R Z1286 u90 90),(R (R Z4849 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2116,(R (R (R Z5469 u36 36) u100 100) u112 112),Z2116,Z2116⟩,⟨Z2961,Z6158,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z646 79),(R Z4120 u76 76),(R (R Z7203 u82 82) u88 88),(R u79 Z646 79)⟩,⟨Z1414,(R (R Z4977 u76 76) u90 90),Z1414,Z1414⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5606,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3151 127),Z6412,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4466,Z7380,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5092 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),(R (R Z5766 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,Z6747,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3690,(R (R Z6946 u70 70) u88 88),(R Z163 u36 36)⟩,⟨(R u22 Z1093 22),(R Z4739 u76 76),Z7611,(R u22 Z1093 22)⟩,⟨Z1943,(R (R Z5275 u36 36) u100 100),Z1943,Z1943⟩,⟨(R u22 Z2762 22),Z5992,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3984,(R Z7092 u88 88),(R u65 Z440 65)⟩,⟨Z1303,Z4892,Z1303,Z1303⟩,⟨Z2145,Z5501,Z2145,Z2145⟩,⟨Z3005,(R Z6198 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z696,(R Z4198 u90 90),(R Z7221 u82 82),Z696⟩,⟨Z1468,(R Z5007 u76 76),Z1468,Z1468⟩,⟨Z2342,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2342,Z2342⟩,⟨Z3203,Z6496,Z3203,Z3203⟩⟩,⟨⟨Z960,(R Z4538 u112 112),Z7443,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5144 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),(R (R (R Z5785 u36 36) u100 100) u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3455,Z6768,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R Z6827 u118 118),(R u65 Z21 65)⟩,⟨Z983,(R (R Z4586 u36 36) u100 100),(R Z7505 u88 88),Z983⟩,⟨Z1765,Z5178,Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R (R Z5813 u102 102) u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z256,Z3763,(R Z6991 u70 70),Z256⟩,⟨Z1187,Z4773,(R Z7728 u118 118),Z1187⟩,⟨Z2030,(R Z5307 u112 112),Z2030,Z2030⟩,⟨Z2871,(R Z6062 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4048,(R Z7143 u118 118),(R (R Z506 u76 76) u90 90)⟩,⟨Z1376,(R Z4922 u76 76),Z1376,Z1376⟩,⟨Z2182,(R Z5541 u90 90),Z2182,Z2182⟩,⟨(R u127 Z3063 127),Z6292,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4354 u112 112),(R (R Z7255 u82 82) u118 118),(R u79 Z744 79)⟩,⟨(R u22 Z1508 22),(R (R Z5028 u76 76) u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2363,(R Z5723 u102 102),Z2363,Z2363⟩,⟨(R u127 Z3258 127),(R Z6668 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R (R Z6899 u70 70) u118 118),(R u1 Z39 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4656,(R (R Z7537 u88 88) u118 118),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1874,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1874,Z1874⟩,⟨(R Z2668 u36 36),(R Z5858 u112 112),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3830,(R Z7033 u70 70),(R u79 Z340 79)⟩,⟨Z1238,(R Z4815 u90 90),(R Z7851 u118 118),Z1238⟩,⟨(R (R Z2080 u102 102) u112 112),Z5452,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u49 Z2926 49),(R Z6116 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z579,(R (R Z4088 u76 76) u102 102),(R Z7185 u82 82),Z579⟩,⟨Z1402,(R Z4961 u76 76),Z1402,Z1402⟩,⟨(R u44 Z2243 44),(R (R Z5568 u90 90) u112 112),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3119 u128 128),(R Z6368 u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4420 u90 90),(R Z7309 u88 88),(R u15 Z761 15)⟩,⟨Z1542,(R Z5049 u76 76),Z1542,Z1542⟩,⟨Z2401,Z5751,Z2401,Z2401⟩,⟨Z3317,(R Z6722 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R (R Z6916 u70 70) u82 82),(R u65 Z115 65)⟩,⟨(R u22 Z1081 22),(R Z4718 u112 112),(R (R Z7566 u88 88) u118 118),(R u22 Z1081 22)⟩,⟨Z1931,(R (R Z5258 u36 36) u100 100),Z1931,Z1931⟩,⟨(R Z2699 u100 100),Z5960,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3878,Z7057,(R (R Z400 u70 70) u88 88)⟩,⟨Z1291,Z4857,Z1291,Z1291⟩,⟨Z2130,(R Z5473 u102 102),Z2130,Z2130⟩,⟨Z2981,(R Z6172 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z657 79),Z4140,(R (R Z7207 u82 82) u88 88),(R u79 Z657 79)⟩,⟨Z1438,(R Z4984 u76 76),Z1438,Z1438⟩,⟨Z2303,(R (R Z5615 u36 36) u100 100),Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z6426,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4482,(R Z7400 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1617,Z5100,Z1617,Z1617⟩,⟨(R u113 Z2526 113),(R (R Z5771 u36 36) u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z6751 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z179,Z3703,(R (R Z6951 u70 70) u88 88),Z179⟩,⟨Z1129,(R Z4743 u76 76),Z7627,Z1129⟩,⟨Z1978,(R (R Z5281 u102 102) u112 112),Z1978,Z1978⟩,⟨(R u22 Z2773 22),Z6016,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z449 65),Z4002,Z7098,(R u65 Z449 65)⟩,⟨Z1307,(R Z4900 u112 112),Z1307,Z1307⟩,⟨(R u44 Z2150 44),Z5506,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3014 u90 90),(R Z6210 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z707,Z4206,(R Z7226 u82 82),Z707⟩,⟨Z1479,(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102),Z1479,Z1479⟩,⟨Z2347,(R Z5674 u102 102),Z2347,Z2347⟩,⟨Z3222,Z6548,Z3222,Z3222⟩⟩,⟨⟨Z966,Z4550,(R Z7472 u118 118),Z966⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5150 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),(R Z5789 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3462,Z6783,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R Z6837 u118 118),(R u65 Z25 65)⟩,⟨Z987,(R (R Z4608 u102 102) u112 112),(R Z7511 u88 88),Z987⟩,⟨(R Z1787 u36 36),(R Z5187 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2621 113),Z5826,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3771,(R (R Z6999 u70 70) u118 118),(R u22 Z267 22)⟩,⟨(R u22 Z1193 22),(R Z4780 u112 112),Z7741,(R u22 Z1193 22)⟩,⟨Z2038,Z5311,Z2038,Z2038⟩,⟨Z2882,(R Z6070 u70 70),Z2882,Z2882⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4066 u76 76) u90 90),Z7162,(R (R Z511 u76 76) u90 90)⟩,⟨Z1389,(R (R (R Z4927 u36 36) u76 76) u100 100),Z1389,Z1389⟩,⟨(R Z2186 u108 108),(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u44 Z3083 44),Z6310,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4374 u90 90),(R Z7271 u82 82),(R u79 Z748 79)⟩,⟨Z1512,(R Z5034 u76 76),Z1512,Z1512⟩,⟨Z2367,(R Z5734 u112 112),Z2367,Z2367⟩,⟨(R u127 Z3262 127),Z6700,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R (R (R Z6903 u70 70) u82 82) u88 88),(R u1 Z43 1)⟩,⟨Z1063,Z4676,(R (R Z7544 u88 88) u118 118),Z1063⟩,⟨Z1911,Z5236,Z1911,Z1911⟩,⟨Z2678,(R Z5870 u112 112),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R Z7038 u82 82),(R u79 Z346 79)⟩,⟨Z1259,(R Z4820 u90 90),Z1259,Z1259⟩,⟨Z2104,(R Z5460 u112 112),Z2104,Z2104⟩,⟨(R u113 Z2943 113),Z6128,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4100 u76 76),(R Z7190 u82 82),(R u44 Z585 44)⟩,⟨Z1406,(R (R Z4966 u76 76) u90 90),Z1406,Z1406⟩,⟨(R u44 Z2249 44),(R (R Z5577 u90 90) u112 112),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3124,(R Z6392 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z765 15),Z4444,(R (R Z7318 u88 88) u118 118),(R u15 Z765 15)⟩,⟨(R Z1550 u86 86),(R (R Z5053 u76 76) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5756 u36 36) u100 100) u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,(R (R Z6729 u70 70) u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3665,(R (R Z6930 u70 70) u118 118),(R u65 Z126 65)⟩,⟨(R u22 Z1085 22),Z4728,(R Z7576 u118 118),(R u22 Z1085 22)⟩,⟨Z1935,Z5265,Z1935,Z1935⟩,⟨(R u113 Z2738 113),Z5970,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3882,(R Z7082 u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1295,(R (R (R Z4864 u36 36) u100 100) u112 112),Z1295,Z1295⟩,⟨Z2135,(R Z5484 u112 112),Z2135,Z2135⟩,⟨Z2989,(R Z6182 u82 82),Z2989,Z2989⟩⟩,⟨⟨Z669,(R Z4156 u102 102),(R (R Z7212 u82 82) u88 88),Z669⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4990 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2318,(R Z5623 u102 102),Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R Z6444 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z917,(R Z4500 u112 112),Z7412,Z917⟩,⟨Z1630,(R Z5108 u90 90),Z1630,Z1630⟩,⟨(R u113 Z2530 113),(R (R (R Z5775 u36 36) u100 100) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3413,(R Z6756 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3733,(R (R (R Z6957 u70 70) u88 88) u118 118),(R (R Z191 u76 76) u100 100)⟩,⟨Z1168,(R (R Z4747 u76 76) u112 112),Z7642,Z1168⟩,⟨Z2002,(R Z5288 u112 112),Z2002,Z2002⟩,⟨(R u63 Z2826 63),Z6026,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,(R (R Z4010 u36 36) u100 100),(R Z7105 u118 118),Z459⟩,⟨Z1311,(R Z4906 u76 76),Z1311,Z1311⟩,⟨Z2154,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2154,Z2154⟩,⟨Z3018,(R Z6222 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z718 u70 70),Z4232,(R Z7232 u82 82),(R Z718 u70 70)⟩,⟨Z1493,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1493,Z1493⟩,⟨Z2351,(R Z5702 u112 112),Z2351,Z2351⟩,⟨(R (R Z3227 u118 118) u128 128),Z6568,(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩,⟨⟨Z971,(R (R Z4560 u36 36) u100 100),(R Z7489 u88 88),Z971⟩,⟨Z1712,(R (R Z5155 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2547 49),(R (R Z5798 u102 102) u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R Z6799 u88 88),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28709 ok28709)
