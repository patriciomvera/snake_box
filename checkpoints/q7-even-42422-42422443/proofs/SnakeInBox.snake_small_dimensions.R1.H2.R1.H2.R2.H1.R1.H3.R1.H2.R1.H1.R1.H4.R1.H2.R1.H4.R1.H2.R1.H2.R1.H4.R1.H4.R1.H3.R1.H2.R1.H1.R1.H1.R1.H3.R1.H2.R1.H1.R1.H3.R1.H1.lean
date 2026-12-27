import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s35660 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 57349) (lf 57349)) (node (lf 8486322024707362447522) (lf 954855485616750608) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920481182758551566) (lf 113254932774964) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911023) (lf 120960238452816) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 116561319460880) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 6862963500321660567580) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330785989) (lf 954876376337989708) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 134153707094086) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 981891932693938220) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622825) (lf 837761893560385576) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 120955675049996) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007735) (lf 8707773033276978577468) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 123158188548160) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940565911115702338) (lf 7822257251347178405932) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13282196222757368004648) (lf 8707773011286746021908) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326247))) (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 954858784151683088) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 131956428636212) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 101166210285606) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 95118293049483) (lf 878307490923020316) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325524299827) (lf 954848888547082268) (lf 64325524299827) (lf 64325524299827)) (node (lf 5839151175) (lf 1117024657037197388) (lf 5839151175) (lf 5839151175)) (node (lf 141303956283577) (lf 129757942218856) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 123158389964846) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486450858) (lf 7600923341861002149928) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925349) (lf 7453367388276404027404) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 8707809066472044118084) (lf 2105585) (lf 2105585))) (node (node (lf 270363) (lf 15033720908) (lf 270363) (lf 270363)) (node (lf 13893165191) (lf 8855364991469339918380) (lf 13893165191) (lf 13893165191)) (node (lf 16175145129) (lf 1458226) (lf 16175145129) (lf 16175145129)) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 954865381221548048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020455122562727954) (lf 8855392018564662329398) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 120958225186866) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 774711497837576227) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 927827290380402716) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 1117015867520909402) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056427) (lf 9002956961756329164850) (lf 2056427) (lf 2056427))) (node (node (lf 6107144219) (lf 136350381572148) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187741) (lf 1008922876038512680) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315726437) (lf 8707809035685718540300) (lf 7315726437) (lf 7315726437)) (lf 3326211)) (node (node (lf 4362346513) (lf 1080977171206242382) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 7822257252446690033710) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 111062620389426) (lf 16846250155) (lf 16846250155)) (lf 3522881))) (node (node (node (lf 145136608657412) (lf 107212852920336) (lf 145136608657412) (lf 145136608657412)) (node (lf 1062952877763674252) (lf 1080980466318344208) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7852433491) (lf 954868679756578880) (lf 7852433491) (lf 7852433491)) (node (lf 16712114419) (lf 114361826410556) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659219) (lf 1116985077504344104) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 7084324435803647606824) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 115458116829196) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248985277) (lf 8560181064089500958776) (lf 17248985277) (lf 17248985277))) (node (node (lf 33537050976269) (lf 102265520750650) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557171361) (lf 837764092583641132) (lf 106115557171361) (lf 106115557171361)) (node (lf 6912794663) (lf 103364025614356) (lf 6912794663) (lf 6912794663)) (lf 3178773)) (node (node (lf 56628003282983) (lf 1117012567442522202) (lf 56628003282983) (lf 56628003282983)) (node (lf 59929625469003) (lf 100060658843700) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177901) (lf 120958896275516) (lf 16175177901) (lf 16175177901)) (lf 3293515)))) (node (node (node (node (lf 90119) (lf 3359067) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1116985074618007568) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 131948912148532) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 120960372670546) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624500363) (lf 15033720848) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 7822194192156302082076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 117112149942421) (lf 963886874261880908) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 127556905664586) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 95668450787374) (lf 10537312389) (lf 10537312389)) (node (lf 67624059232283) (lf 954855485616848936) (lf 67624059232283) (lf 67624059232283)) (node (lf 123709823778976) (lf 7305712370893166362636) (lf 123709823778976) (lf 123709823778976)) (node (lf 2105595) (lf 7453376426261984362564) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682637) (lf 113254932774947) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943859833552900) (lf 1008911881190506540) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145191) (lf 101166210285606) (lf 16175145191) (lf 16175145191)) (lf 3195179))) (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 105557411659792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418129) (lf 8043618185729653817398) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731837136) (lf 101166478721066) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 94567463469188) (lf 927848736091652124) (lf 94567463469188) (lf 94567463469188)) (node (lf 64325255864341) (lf 819740899189112860) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164759) (lf 1080987069696573518) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360888) (lf 7305793456577180106802) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429905047) (lf 102265520603188) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 8855301938875533361192) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 8707745985290935238668) (lf 1925351) (lf 1925351)) (node (lf 17249018081) (lf 9003074065242245660740) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 131948912148547) (lf 188431) (lf 188431)) (node (lf 15637995717) (lf 9150539918246993887276) (lf 15637995717) (lf 15637995717)) (node (lf 7449976939) (lf 1622086) (lf 7449976939) (lf 7449976939)) (lf 3424567))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (node (lf 33538124898317) (lf 1116998268757737488) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361361107) (lf 7822284280641524072506) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 107764488110136) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 864783498371137576) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669463) (lf 1080949679992700956) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765696388745191374874) (lf 7231790286609372577804) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846315707) (lf 7674692312553558081592) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 100066497495094) (lf 10537361547) (lf 10537361547)) (node (lf 12685107357) (lf 8855401018067335692328) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 1212436) (lf 7315693637) (lf 7315693637)) (lf 3227913)) (node (node (lf 1581217) (lf 123159530987604) (lf 1581217) (lf 1581217)) (node (lf 129206509461643) (lf 954858784151928878) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129722466349) (lf 127555295051826) (lf 62129722466349) (lf 62129722466349)) (lf 3227973))) (node (node (node (lf 145138219352068) (lf 95668450738192) (lf 145138219352068) (lf 145138219352068)) (node (lf 1360147563759878158) (lf 1117024657037197328) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 46734814781461) (lf 1080969471202000960) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114389) (lf 129754989428796) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013723795) (lf 107213926858796) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542185) (lf 7895981175048344272936) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398229021) (lf 134149814779916) (lf 51133398229021) (lf 51133398229021)) (node (lf 16443613405) (lf 8707800052675719594040) (lf 16443613405) (lf 16443613405))) (node (node (lf 85835946946058649289785356) (lf 123157785894970) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620096901280) (lf 963864884029063212) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15638257831) (lf 114359142055956) (lf 15638257831) (lf 15638257831)) (lf 3375389)) (node (node (lf 88859811084653856798556166) (lf 756690501989793808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 102259682132020) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211051) (lf 111063828348996) (lf 7584211051) (lf 7584211051)) (lf 3408207)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 1333122668064743462) (lf 94563100622864) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 131405532717255) (lf 1080977167783411764) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 127558113624156) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 15944059559941) (lf 878294296783290396) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213598867) (lf 8855211860285916020764) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206549) (lf 1117009263874179148) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528306077753) (lf 120960238452816) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 954848892909928580) (lf 878307492130979886) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648939) (lf 7822239234749645635624) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 7674674273965792755724) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 7748542345840383574084) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730837) (lf 116553870311459) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026937276495052932) (lf 954857684640301100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257833) (lf 1392682) (lf 15638257833) (lf 15638257833)) (lf 3457325))) (node (node (node (lf 106501) (lf 3441009) (lf 106501) (lf 106501)) (node (lf 129204361732267) (lf 119852807651344) (lf 129204361732267) (lf 129204361732267)) (node (lf 132506252353743) (lf 9150449851752004452406) (lf 132506252353743) (lf 132506252353743)) (node (lf 8255348851) (lf 8117504234619358806058) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171471) (lf 963877533110681628) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 7822257242551085383708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135254360342678) (lf 8855401042256591503444) (lf 135254360342678) (lf 135254360342678)) (node (lf 1153058410180968632) (lf 7674755359649806499890) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10738647188) (lf 13086851124) (lf 10738647188) (lf 10738647188)) (node (lf 33539064504365) (lf 963862685006004264) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990891) (lf 7674755338759085572108) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 8707809069770579001418) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 954876381639639118) (lf 1319055) (lf 1319055)) (node (lf 13960265924) (lf 8855419034664868462636) (lf 13960265924) (lf 13960265924)) (node (lf 7181262891) (lf 1802332) (lf 7181262891) (lf 7181262891)) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3342715) (lf 11208351879) (lf 11208351879)) (node (lf 1351139265865949196) (lf 15033008144) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 8929206034056162730178) (lf 954865381221695546) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306159701) (lf 115461069619256) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2214731789) (lf 954855490918711336) (lf 2214731789) (lf 2214731789)) (node (lf 828762948696850582) (lf 8855392004271011168284) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439131) (lf 1146892) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846332141) (lf 7305793459875714990136) (lf 16846332141) (lf 16846332141))) (node (node (lf 14698111123) (lf 963877534855512118) (lf 14698111123) (lf 14698111123)) (node (lf 12684992669) (lf 9150566937645734903848) (lf 12684992669) (lf 12684992669)) (node (lf 15638241477) (lf 108861583835156) (lf 15638241477) (lf 15638241477)) (lf 3244301)) (node (node (lf 319523) (lf 123159665205334) (lf 319523) (lf 319523)) (node (lf 1053962173196812426) (lf 7896161322331974303790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429734148749316948012) (lf 114361557975096) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3162439))) (node (node (node (lf 2885787659) (lf 105564055535632) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 7084306414808068325404) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241820693) (lf 7896161332227578953792) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 114362363281476) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 94568939356204) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719529) (lf 783718697629237288) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709890977949) (lf 97865930522636) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058959936815324) (lf 8707854095871248138296) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 85837127663780156267462668) (lf 105558217089088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 581699) (lf 7084369473998944649260) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 134150351650836) (lf 16577781927) (lf 16577781927)) (lf 3408159)) (node (node (lf 127005338443943) (lf 954848888546885648) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162573) (lf 1116994970222805044) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449731119) (lf 129755526299716) (lf 7449731119) (lf 7449731119)) (lf 3539279)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 15570641062) (lf 1080958476085461008) (lf 15570641062) (lf 15570641062)) (node (lf 936862535504150670) (lf 1080980466318344244) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192074449) (lf 134155988795496) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 42334217707533) (lf 89620667072540) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089973376418857106) (lf 1008901984511967260) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364884) (lf 123159932780620) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554793) (lf 127557442535506) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237139) (lf 963877534318641198) (lf 1237139) (lf 1237139)) (node (lf 138001394393259) (lf 837761894768394280) (lf 138001394393259) (lf 138001394393259)) (node (lf 942187) (lf 7453331359479384997900) (lf 942187) (lf 942187)) (node (lf 8658034801) (lf 8117504248913009967172) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615939732) (lf 117658683621452) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106338197510) (lf 1080958476085723180) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016101) (lf 114360618450986) (lf 16712016101) (lf 16712016101)) (lf 3522863))) (node (node (node (lf 4630618117) (lf 3539313) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 864791188308672528) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 1080963973643862070) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 107764085456946) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 123158389817372) (lf 5301739535) (lf 5301739535)) (node (lf 11437512781245968695334) (lf 864776895462899740) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 23086153812) (lf 1117015867118256212) (lf 23086153812) (lf 23086153812)) (node (lf 8255266907) (lf 8117504239017405317170) (lf 8255266907) (lf 8255266907))) (node (node (lf 12349341844) (lf 15033720884) (lf 12349341844) (lf 12349341844)) (node (lf 35738221977629) (lf 1116985074618302504) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990819) (lf 9002920912068589207564) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 8117513262709334491216) (lf 3219847) (lf 3219847))) (node (node (lf 87971266216078) (lf 981897979403911246) (lf 87971266216078) (lf 87971266216078)) (node (lf 15570960580) (lf 954858784151732270) (lf 15570960580) (lf 15570960580)) (node (lf 15906726059) (lf 101167015591986) (lf 15906726059) (lf 15906726059)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 123159127375888) (lf 130304812884109) (lf 130304812884109)) (node (lf 8929206034056095482002) (lf 7822347331036307374138) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316500) (lf 134152767569976) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 123156577935400) (lf 3422724115) (lf 3422724115)) (node (lf 1107986125593821334) (lf 6420241649148895789096) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126020867820241098) (lf 107761535320076) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16846266557) (lf 8117450199120411656248) (lf 16846266557) (lf 16846266557))) (node (node (lf 8043618171440365453450) (lf 1080963977066709046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441222253865304120) (lf 7084333445201925619756) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1099008067021611204) (lf 127553281785876) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3408145)) (node (node (lf 1400995) (lf 123159933378650) (lf 1400995) (lf 1400995)) (node (lf 44535388921869) (lf 9150539919346505515054) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057873069) (lf 134152767569976) (lf 132507057873069) (lf 132507057873069)) (lf 3342663))) (node (node (node (lf 9597722763) (lf 13086851088) (lf 9597722763) (lf 9597722763)) (node (lf 130853629149326) (lf 1008898685977034780) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327672045637) (lf 9150539929242110165056) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 129755526299716) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004465157) (lf 954857689941966892) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622839) (lf 8043564134837543878696) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 108861046964236) (lf 15101305045) (lf 15101305045)) (node (lf 1126034063100707004) (lf 8707746011679214305340) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 121506572230805) (lf 954868685058244672) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 8855256905078282829868) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 9002857866071852417044) (lf 66528037642343) (lf 66528037642343)) (lf 3522847)) (node (node (lf 100617059360903) (lf 774711497837576208) (lf 100617059360903) (lf 100617059360903)) (node (lf 59929625468941) (lf 981890277923356724) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 134153707094086) (lf 16175194287) (lf 16175194287)) (lf 3227987))))) (node (node (node (node (node (lf 90117) (lf 3178841) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 981877083783626768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920481182758518798) (lf 116553870311476) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16040714415) (lf 127557308317776) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 117660831105040) (lf 13624270987) (lf 13624270987)) (node (lf 30240126951443) (lf 7084324429206577840156) (lf 30240126951443) (lf 30240126951443)) (node (lf 134705007206611) (lf 123159127375948) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 114362765934666) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 123156846370860) (lf 10537312403) (lf 10537312403)) (node (lf 1116998273120780456) (lf 864783491727261736) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 141302345474257) (lf 127552744914956) (lf 141302345474257) (lf 141302345474257)) (node (lf 1007727) (lf 8117504244514963456060) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638229) (lf 123158390112320) (lf 103914654638229) (lf 103914654638229)) (node (lf 11953868503918561476612) (lf 1008908582655574060) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196226605860044840) (lf 8117513229723985657876) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3424553))) (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 32438747504683) (lf 123156979630096) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434573) (lf 136354475212852) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014928) (lf 103365233573926) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 95118293049477) (lf 89620667269148) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412501) (lf 123155771719708) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839151127) (lf 1008922878588649550) (lf 5839151127) (lf 5839151127)) (node (lf 136905641238713) (lf 134155988795496) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 1080959579020197934) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 7822284270745919422504) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990885) (lf 7674728317161321299980) (lf 1990885) (lf 1990885)) (node (lf 2105569) (lf 9002956971651933814852) (lf 2105569) (lf 2105569))) (node (node (lf 270351) (lf 15033983052) (lf 270351) (lf 270351)) (node (lf 15503909063) (lf 8043735273822407524396) (lf 15503909063) (lf 15503909063)) (node (lf 16712016041) (lf 1507384) (lf 16712016041) (lf 16712016041)) (lf 3391797))) (node (node (node (lf 107762072780933) (lf 3408249) (lf 107762072780933) (lf 107762072780933)) (node (lf 8633913990596238000266) (lf 105558217064464) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953392339) (lf 9150539923744552026166) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 127555295051826) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 774711505823563816) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 954848888547278876) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 1117024664016584816) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056411) (lf 8560280139982768406578) (lf 2056411) (lf 2056411))) (node (node (lf 3959644179) (lf 136352529055796) (lf 3959644179) (lf 3959644179)) (node (lf 12953559227) (lf 8855392010868080934952) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 9002956940865608237068) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 1319069) (lf 1080977173353726030) (lf 1319069) (lf 1319069)) (node (lf 99740291233316286277107722) (lf 864786791067549742) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 114361155321906) (lf 15772246187) (lf 15772246187)) (lf 3547567))) (node (node (node (lf 1188972292932157444) (lf 92369915805712) (lf 1188972292932157444) (lf 1188972292932157444)) (node (lf 1062952877763674252) (lf 123159664312336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5704933397) (lf 963875879145537600) (lf 5704933397) (lf 5704933397)) (node (lf 136905641320661) (lf 115461338054716) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403094675) (lf 1116999921246863400) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 774711499985092648) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 120955675049996) (lf 1810525) (lf 1810525)) (node (lf 17248919773) (lf 7674755362948341383224) (lf 17248919773) (lf 17248919773))) (node (node (lf 51129237020685) (lf 927843788759089210) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197728441) (lf 864785690750517292) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040927463) (lf 107762072190996) (lf 16040927463) (lf 16040927463)) (lf 3277077)) (node (node (lf 30239724199943) (lf 131956429054064) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688525) (lf 954863182198259764) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906676909) (lf 127555966140476) (lf 15906676909) (lf 15906676909)) (lf 3375437)))) (node (node (node (node (lf 155655) (lf 3391835) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 94561490010128) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967751) (lf 136347495530548) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323242088) (lf 127557442535506) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 15033982992) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 7895981168451274506268) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319253) (lf 981901273039798348) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 129755928952906) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295474325) (lf 819750800632234030) (lf 14295474325) (lf 14295474325)) (node (lf 11584825526706189451290) (lf 123156577026088) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 140752589652128) (lf 6936804511016068513804) (lf 140752589652128) (lf 140752589652128)) (node (lf 2105591) (lf 8707755023276515573828) (lf 2105591) (lf 2105591))) (node (node (lf 121508719763613) (lf 113260637044812) (lf 121508719763613) (lf 121508719763613)) (node (lf 15369674949) (lf 8855301941074556616748) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404841) (lf 103365233573926) (lf 132506789404841) (lf 132506789404841)) (lf 3244331))) (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 5100699664) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12396716465226540220432) (lf 864791189114060854) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1153054011731804368) (lf 114360618450986) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 94568470126730) (lf 954852741669879836) (lf 94568470126730) (lf 94568470126730)) (node (lf 64325524299797) (lf 7822239228152575868956) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116066455) (lf 1117015866715603022) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 7748515314347014651954) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12416376981) (lf 105564055535668) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026805) (lf 9150449844055423057960) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 9002893890470824935436) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 8707773038774536716358) (lf 17249018049) (lf 17249018049))) (node (node (lf 1288047087359016974) (lf 131954482479180) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 15638077639) (lf 1008923975818592300) (lf 15638077639) (lf 15638077639)) (node (lf 8255283307) (lf 1654858) (lf 8255283307) (lf 8255283307)) (lf 3506487))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (node (lf 59927477723179) (lf 113254932774928) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410819158163) (lf 1008911882130030650) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 108863999754296) (lf 16309182643) (lf 16309182643))) (node (node (lf 927837190347636870) (lf 92364077334563) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 100617327796375) (lf 1116978477548535836) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696388745191309338) (lf 7453151215494289850380) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250203) (lf 8560136028093227171896) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 107214598144054) (lf 12550643867) (lf 12550643867)) (node (lf 106115557073053) (lf 9150548923247225389096) (lf 106115557073053) (lf 106115557073053)) (node (lf 7852564549) (lf 97866467393556) (lf 7852564549) (lf 7852564549)) (lf 3293449)) (node (node (lf 1843361) (lf 1080980471888609364) (lf 1843361) (lf 1843361)) (node (lf 1053962173398212802) (lf 123156979875886) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429734148749317144652) (lf 134152364916786) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3260741))) (node (node (node (lf 1138699) (lf 10939170832) (lf 1138699) (lf 1138699)) (node (lf 1360147563759845390) (lf 6346436651858344083484) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 64327135158293) (lf 1116998268757835840) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205973) (lf 134153036005436) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161207443) (lf 819749701120606252) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 1008900885805629480) (lf 66524816023605) (lf 66524816023605)) (node (lf 51132995575837) (lf 91268860657676) (lf 51132995575837) (lf 51132995575837)) (node (lf 16443613373) (lf 8117513249515194957880) (lf 16443613373) (lf 16443613373))) (node (node (lf 85837127537679366701088780) (lf 123158390063162) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140750441906336) (lf 123156845461548) (lf 140750441906336) (lf 140750441906336)) (node (lf 16040911047) (lf 120956211920916) (lf 16040911047) (lf 16040911047)) (lf 3391773)) (node (node (lf 88859811120682653817520134) (lf 774704900767711248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 954865381221548084) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 115461874925636) (lf 7584211047) (lf 7584211047)) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 927836086473162768) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 1117005965339246644) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132188991568) (lf 129757136912476) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 42332338626565) (lf 774708756574732316) (lf 42332338626565) (lf 42332338626565)) (node (lf 837769598262853778) (lf 9150359765465805717532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 123159664312396) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131065) (lf 129756331606096) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237015) (lf 95668450983982) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 1008906383363850280) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 8707691942095406694412) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 8117477227315245695044) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730829) (lf 116559171977292) (lf 121508719730829) (lf 121508719730829)) (node (lf 1630279) (lf 963864884029259820) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 103365502009386) (lf 136905372803301) (lf 136905372803301)) (lf 3359023))) (node (node (node (lf 172037) (lf 3457393) (lf 172037) (lf 172037)) (node (lf 102815948431499) (lf 15032811536) (lf 102815948431499) (lf 102815948431499)) (node (lf 16175079633) (lf 927841584031563830) (lf 16175079633) (lf 16175079633)) (node (lf 7852679251) (lf 9002956957358282653738) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973579) (lf 981874339434151964) (lf 1140973579) (lf 1140973579)) (node (lf 11363716799950966136852) (lf 1008908581581832220) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135254360244374) (lf 1008926177526235220) (lf 135254360244374) (lf 135254360244374)) (node (lf 2056315) (lf 7748542335944778924082) (lf 2056315) (lf 2056315))) (node (node (lf 101165808402580) (lf 116561319460916) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064504349) (lf 981877083783921704) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 7748542315054057996300) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 9002956974950468698186) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 954876383787122766) (lf 1269911) (lf 1269911)) (node (lf 127557309087940) (lf 1080987067414872108) (lf 127557309087940) (lf 127557309087940)) (node (lf 16040960235) (lf 1900648) (lf 16040960235) (lf 16040960235)) (lf 3506491))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059277) (lf 131948912148496) (lf 103915460059277) (lf 103915460059277)) (node (lf 8043744303020015894674) (lf 981886979388571706) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306159669) (lf 120958627840056) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5435957261) (lf 954870334661230632) (lf 5435957261) (lf 5435957261)) (node (lf 1107986675685277862) (lf 1008926173768138780) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139083) (lf 97865930522636) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846332125) (lf 7453367412465659838520) (lf 16846332125) (lf 16846332125))) (node (node (lf 12550627467) (lf 981891933365026870) (lf 12550627467) (lf 12550627467)) (node (lf 864795044787617948) (lf 1080987067146436648) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443613413) (lf 111060607123476) (lf 16443613413) (lf 16443613413)) (lf 3293453)) (node (node (lf 352291) (lf 1080981569252753494) (lf 352291) (lf 352291)) (node (lf 44535388921925) (lf 8043735274921919152174) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429720636300764741676) (lf 115461069619256) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3211591))) (node (node (node (lf 5033271307) (lf 107215269134352) (lf 5033271307) (lf 5033271307)) (node (lf 131403384938639) (lf 756690504405811228) (lf 131403384938639) (lf 131403384938639)) (node (lf 7852433477) (lf 8043735284817523802176) (lf 7852433477) (lf 7852433477)) (node (lf 8121147479) (lf 115461874925636) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 107213927055404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7084333443002902364200) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 101164465455116) (lf 14832853205) (lf 14832853205)) (node (lf 1153058959936815292) (lf 7305793462074738245692) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 85837127663781805736230924) (lf 107215269232704) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 614467) (lf 819749695282135084) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 7674647256766074994708) (lf 15503777959) (lf 15503777959)) (lf 3440927)) (node (node (lf 100616656707719) (lf 123155771523088) (lf 100616656707719) (lf 100616656707719)) (node (lf 59929625468997) (lf 105558217064500) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 134153572876356) (lf 16175194347) (lf 16175194347)) (lf 3342673)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 127555698237606) (lf 1116987273641295888) (lf 127555698237606) (lf 127555698237606)) (node (lf 1071971074416656526) (lf 123159664312372) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141303419347177) (lf 134156257230956) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 42334217805837) (lf 878301993364799516) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286643) (lf 837755296490618908) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098995421161226388) (lf 1080983764853276748) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554745) (lf 134154512400466) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237127) (lf 123156979630115) (lf 1237127) (lf 1237127)) (node (lf 102816351084699) (lf 1008908582387138600) (lf 102816351084699) (lf 102816351084699)) (node (lf 942115) (lf 7748479264659274694668) (lf 942115) (lf 942115)) (node (lf 8658034753) (lf 8707800059272789360708) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939724) (lf 117660831105100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504384708614) (lf 1116987273641558060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241449) (lf 115460130095146) (lf 15638241449) (lf 15638241449)) (lf 3162419))) (node (node (node (lf 4630683653) (lf 3178869) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 100060658843664) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222141603906) (lf 1116992771199696950) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 108863597101106) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 1080953531236483100) (lf 5301723147) (lf 5301723147)) (node (lf 11437512781245968695318) (lf 7822284264148849655836) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 189124053745748) (lf 9150666041026793046100) (lf 189124053745748) (lf 189124053745748)) (node (lf 8255135803) (lf 8560226096787239862322) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 15032934452) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 1008919577503580200) (lf 35738221912093) (lf 35738221912093)) (node (lf 1597603) (lf 7748569336651822268428) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 8707854109065387671632) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 981897981551394894) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 123156979679278) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 103366038880306) (lf 16040943819) (lf 16040943819)) (lf 3440961))) (node (node (node (lf 891803995751956615) (lf 3473791) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 103365704237196) (lf 1117005965339246608) (lf 103365704237196) (lf 103365704237196)) (node (lf 1744981) (lf 1008922877246472250) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 107764756545596) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 123156577148968) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 774711498374479912) (lf 1515577) (lf 1515577)) (node (lf 990912328639266970) (lf 108861046964236) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16846135485) (lf 8707746009480191049784) (lf 16846135485) (lf 16846135485))) (node (node (lf 1286173) (lf 1116992774085738550) (lf 1286173) (lf 1286173)) (node (lf 11806492703664571351072) (lf 7822203208151649861676) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 1892455) (lf 129752305074196) (lf 1892455) (lf 1892455)) (lf 3457297)) (node (node (lf 1466531) (lf 123159933640794) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 1080987067549089838) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726061) (lf 107764756545596) (lf 15906726061) (lf 15906726061)) (lf 3162443))) (node (node (node (lf 10403029131) (lf 113260637044752) (lf 10403029131) (lf 10403029131)) (node (lf 130853629116558) (lf 8855193845887406506012) (lf 130853629116558) (lf 130853629116558)) (node (lf 51132995510293) (lf 1008923977160769600) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 134153572876356) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 954870334929666092) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526441) (lf 1008901985317273640) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 111060070252556) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153055660864929980) (lf 9002893916859104002108) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 103914386186381) (lf 954870336271843392) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 9150404810258172526636) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 7453367392674450538516) (lf 66528037642341) (lf 66528037642341)) (lf 3162407)) (node (node (lf 127005875364007) (lf 92362466721808) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344237589254090412032012) (lf 123158187737140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943823) (lf 114362765934666) (lf 16040943823) (lf 16040943823)) (lf 3277139))))) (node (node (node (node (node (lf 286725) (lf 3211609) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 123156576927760) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912858300615) (lf 119852807847988) (lf 114912858300615) (lf 114912858300615)) (node (lf 8855513644349823500462) (lf 129756331606096) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 119857706909712) (lf 11476885643) (lf 11476885643)) (node (lf 63225878454323) (lf 774704902915325980) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510330785941) (lf 1080977167783411788) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 115462277578826) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 123158389948460) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 92364077432872) (lf 1531963) (lf 1531963)) (node (lf 123709890896033) (lf 129751768203276) (lf 123709890896033) (lf 123709890896033)) (node (lf 974959) (lf 9002956967253887303740) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 1080969474624847936) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940561512599404548) (lf 864785691555921964) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860028456) (lf 1359910) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3506473))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 32438747488267) (lf 100059182432272) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523155985) (lf 1117024657037197364) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153054011731837160) (lf 108862791794726) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 774704907278172292) (lf 107212853313564) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538930286613) (lf 1080949679992504348) (lf 33538930286613) (lf 33538930286613)) (node (lf 12618104419007622332438) (lf 8855392031758801862734) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141303956185273) (lf 8117396152626348228658) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159239) (lf 1116988376039227438) (lf 12282159239) (lf 12282159239)) (node (lf 1126003273486385306) (lf 8043645199630836695080) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876163) (lf 7748515293456293724172) (lf 1876163) (lf 1876163)) (node (lf 2105537) (lf 8707854102468317904964) (lf 2105537) (lf 2105537))) (node (node (lf 221207) (lf 131948912148515) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 1008922876306948140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579048063144) (lf 1540156) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 954868679756480528) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 1117015865104990262) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880243) (lf 129754318340146) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 774711499381112872) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 963856087936237596) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694811) (lf 81373255860236) (lf 67626072694811) (lf 67626072694811)) (node (lf 2056379) (lf 9003001997752602951730) (lf 2056379) (lf 2056379))) (node (node (lf 6107389979) (lf 878304194132918326) (lf 6107389979) (lf 6107389979)) (node (lf 103916399599773) (lf 9150539916047970631720) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258181) (lf 8707854071681992327180) (lf 7047258181) (lf 7047258181)) (lf 3178761)) (node (node (lf 12953329821) (lf 963886881576763476) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 7822284274044454305838) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 115460666966066) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178821))) (node (node (node (lf 145138219270148) (lf 94568939094032) (lf 145138219270148) (lf 145138219270148)) (node (lf 129754989961356) (lf 131956428636176) (lf 129754989961356) (lf 129754989961356)) (node (lf 64327672045651) (lf 981890277923455040) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662549) (lf 120958896275516) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 783720904101576748) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 7600833269868454576168) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294605) (lf 127552744914956) (lf 51133398294605) (lf 51133398294605)) (node (lf 17248919741) (lf 8707773031077955321912) (lf 17248919741) (lf 17248919741))) (node (node (lf 51131384569877) (lf 963872585778118714) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115490054304) (lf 94563100688428) (lf 106115490054304) (lf 106115490054304)) (node (lf 16577798375) (lf 108861583835156) (lf 16577798375) (lf 16577798375)) (lf 3293461)) (node (node (lf 56628540203047) (lf 131956429316208) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551710733) (lf 123157516566580) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218402152620) (lf 129754989428796) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 837764092583575568) (lf 7046766631) (lf 7046766631)) (node (lf 114912858267791) (lf 954876376337989684) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 129756465823826) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 131952334995472) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 8043555121041219354652) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206597) (lf 123159530078284) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 134153975529546) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 837765199141748782) (lf 14295408773) (lf 14295408773)) (node (lf 11585104750433446281242) (lf 1080956277062271016) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1153045214430625952) (lf 7231952416195958210572) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 2105583) (lf 9002902928456405270596) (lf 2105583) (lf 2105583))) (node (node (lf 103914386137229) (lf 113254932774979) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295801989) (lf 9150449846254446313516) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 127554489745446) (lf 16712016103) (lf 16712016103)) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 113254932578320) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101206735) (lf 7822284278442500816950) (lf 15101206735) (lf 15101206735)) (node (lf 1153054011597586640) (lf 127554758180906) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 774704907278172292) (lf 954870333855924252) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11363464596172608782356) (lf 7084387479601361141788) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 135254360342726) (lf 9150666037728258162766) (lf 135254360342726) (lf 135254360342726)) (node (lf 1121531563521933496) (lf 7453376416366379712562) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416458901) (lf 107215269134388) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026797) (lf 927833887450169384) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 7453376395475658784780) (lf 1892547) (lf 1892547)) (node (lf 17248952545) (lf 8117504252211544850506) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 136347495530531) (lf 1319067) (lf 1319067)) (node (lf 15638077637) (lf 8855401020266358947884) (lf 15638077637) (lf 15638077637)) (node (lf 7315742795) (lf 1704016) (lf 7315742795) (lf 7315742795)) (lf 3359035))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (node (lf 59926403964941) (lf 116553870311440) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 8855301948771138011194) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 111063023042616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973581) (lf 92369916100648) (lf 1140973581) (lf 1140973581)) (node (lf 135801968418983) (lf 7822347314543632957468) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 8707529812508821061644) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 8707709980683172020280) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 927841589735833654) (lf 14698127515) (lf 14698127515)) (node (lf 12953559213) (lf 1008926174573445160) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 103364025614356) (lf 15906709733) (lf 15906709733)) (lf 3326217)) (node (node (lf 15101075617) (lf 1117009268907638868) (lf 15101075617) (lf 15101075617)) (node (lf 981897982089117834) (lf 1080959575597350958) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429734148749317144620) (lf 103366441533496) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293509))) (node (node (node (lf 1006739467) (lf 100066497314832) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 756690502795198492) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820741) (lf 7822347334334842257472) (lf 6241820741) (lf 6241820741)) (node (lf 16443547861) (lf 108864805060676) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013756563) (lf 837764099630121004) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 8855211866882985787432) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709890978005) (lf 6567788564747913576460) (lf 123709890978005) (lf 123709890978005)) (node (lf 16443482301) (lf 9002956965054864048184) (lf 16443482301) (lf 16443482301))) (node (node (lf 85837127663781805736280084) (lf 1116999922454822970) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750441873568) (lf 1080958476085526572) (lf 140750441873568) (lf 140750441873568)) (node (lf 16040911015) (lf 127553281785876) (lf 16040911015) (lf 16040911015)) (lf 3473693)) (node (node (lf 100617059377319) (lf 85765396856848) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625501773) (lf 123157785034804) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211023) (lf 120959433146436) (lf 7584211023) (lf 7584211023)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 12349415590) (lf 954857684640038928) (lf 12349415590) (lf 12349415590)) (node (lf 131405532684431) (lf 981901273039798324) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192107241) (lf 134155183489116) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 24740957921293) (lf 878296495806578716) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620322978) (lf 783712102170083356) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1098999269653364932) (lf 1080981565829988428) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121032761) (lf 134154378182736) (lf 8121032761) (lf 8121032761))) (node (node (lf 3691175955) (lf 107214061273134) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393267) (lf 9150404808059149271080) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 7231970430594467725324) (lf 876647) (lf 876647)) (node (lf 140754267586798) (lf 8707773037675025088580) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 6936696433977169445004) (lf 116553870311491) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736550504854511682) (lf 981879282807177260) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175145189) (lf 108863060230186) (lf 16175145189) (lf 16175145189)) (lf 3408175))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 129205167038635) (lf 131948911951888) (lf 129205167038635) (lf 129205167038635)) (node (lf 131956429430990) (lf 954863182198439990) (lf 131956429430990) (lf 131956429430990)) (node (lf 7852679219) (lf 101167015591986) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 981891931620196380) (lf 1140973575) (lf 1140973575)) (node (lf 1499191) (lf 8855274910680699322396) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 8855419056655101018196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255332443) (lf 9002920932959310135346) (lf 8255332443) (lf 8255332443))) (node (node (lf 12349259924) (lf 117660831105076) (lf 12349259924) (lf 12349259924)) (node (lf 33539064438813) (lf 123156577222696) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 8117477196528920117260) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 8707854105766852788298) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 963883580894396494) (lf 1269903) (lf 1269903)) (node (lf 15570878660) (lf 1117015864433901612) (lf 15570878660) (lf 15570878660)) (node (lf 16846266603) (lf 1933420) (lf 16846266603) (lf 16846266603)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884139) (lf 136347495530512) (lf 130304812884139) (lf 130304812884139)) (node (lf 8929188018558074372242) (lf 123157785182266) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306044981) (lf 127555697705016) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10035389081661512728588) (lf 963877533915988008) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1107986675685277846) (lf 1080987066341130268) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733373595) (lf 101164465455116) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846332093) (lf 7674728341350577111096) (lf 16846332093) (lf 16846332093))) (node (node (lf 14698111115) (lf 123157517459510) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 1117015864165466152) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 114359142055956) (lf 15906676933) (lf 15906676933)) (lf 3326221)) (node (node (lf 417827) (lf 1080981571400237142) (lf 417827) (lf 417827)) (node (lf 51132727140427) (lf 1008922876441165870) (lf 51132727140427) (lf 51132727140427)) (node (lf 13429734148748914294828) (lf 127555697705016) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3260743))) (node (node (node (lf 2885902347) (lf 5100560400) (lf 2885902347) (lf 2885902347)) (node (lf 96218677297294) (lf 7600815248872875294748) (lf 96218677297294) (lf 96218677297294)) (node (lf 5704818709) (lf 1008922877649125440) (lf 5704818709) (lf 5704818709)) (node (lf 8121147447) (lf 120959433146436) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 927836092177694764) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 783718699239850024) (lf 12416639145) (lf 12416639145)) (node (lf 121510733455517) (lf 103363488743436) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058959936684220) (lf 7453367414664683094076) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 86322065875085) (lf 927847087293972544) (lf 86322065875085) (lf 86322065875085)) (node (lf 680003) (lf 7822239236948668891180) (lf 680003) (lf 680003)) (node (lf 9076870068535266164902) (lf 7231970434992514236436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473695)) (node (node (lf 127005875314855) (lf 1080949679992307728) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458639373) (lf 927847081589604404) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 127556637229126) (lf 16175194343) (lf 16175194343)) (lf 3162451)))) (node (node (node (node (lf 1204359) (lf 3228009) (lf 1204359) (lf 1204359)) (node (lf 127555698237606) (lf 95661001654288) (lf 127555698237606) (lf 127555698237606)) (node (lf 1071971074416623758) (lf 123159932780596) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507057856721) (lf 93469628776486) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 81000834017446539126980612) (lf 837759151358033948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864371) (lf 864776894657495068) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098999269653250196) (lf 131956428636236) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775456441) (lf 129757136912476) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1499287) (lf 123156980588590) (lf 1499287) (lf 1499287)) (node (lf 138001260109979) (lf 9150422822457658785832) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 8707709956493916209164) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969217) (lf 9002947964452679057476) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414155484147122316) (lf 119857706909772) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430101703) (lf 7822347323339725979692) (lf 14430101703) (lf 14430101703)) (node (lf 16712081641) (lf 120957688315946) (lf 16712081641) (lf 16712081641)) (lf 3227955))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 6862972516324592599178) (lf 954863182198259728) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102157552558725185994768402) (lf 8043735279319965663286) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 111062620389426) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723143) (lf 1080971123422527516) (lf 5301723143) (lf 5301723143)) (node (lf 11437512781245968597014) (lf 1008911880116764700) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 23086432340) (lf 1008926177660452950) (lf 23086432340) (lf 23086432340)) (node (lf 13946292525157864652858) (lf 9002947954557074407474) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 1946378259) (lf 15033983028) (lf 1946378259) (lf 1946378259)) (node (lf 33538661785629) (lf 8855364989270316662824) (lf 33538661785629) (lf 33538661785629)) (node (lf 8929278100447367282850) (lf 8117504218126684389388) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 9003002015344788996178) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 123159128072270) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 1116988373152989230) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943787) (lf 107764085456946) (lf 16040943787) (lf 16040943787)) (lf 3473729))) (node (node (node (lf 2751602695) (lf 10939293712) (lf 2751602695) (lf 2751602695)) (node (lf 129754989961386) (lf 963886874261880848) (lf 129754989961386) (lf 129754989961386)) (node (lf 6241820755) (lf 8855392020763685584954) (lf 6241820755) (lf 6241820755)) (node (lf 13724904574675183108148) (lf 108864268189756) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5570256915) (lf 123158389915688) (lf 5570256915) (lf 5570256915)) (node (lf 35737953558581) (lf 6715389554328785485864) (lf 35737953558581) (lf 35737953558581)) (node (lf 1126020867820241050) (lf 111060070252556) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17248985325) (lf 9002893914660080746552) (lf 17248985325) (lf 17248985325))) (node (node (lf 51129237069845) (lf 1116999922186387510) (lf 51129237069845) (lf 51129237069845)) (node (lf 1441222253865304096) (lf 1008901985585709100) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7047274567) (lf 134150351650836) (lf 7047274567) (lf 7047274567)) (lf 3490065)) (node (node (lf 1368103) (lf 1080983768276009050) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 1117015864568119342) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177957) (lf 111063291478076) (lf 16175177957) (lf 16175177957)) (lf 3195211))) (node (node (node (lf 11476770955) (lf 113262784528400) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 9150341751067296202780) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672045589) (lf 1080987068757049408) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 114362497499206) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 963877534184423468) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184553) (lf 9150368779262130241576) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101304989) (lf 114358605185036) (lf 15101304989) (lf 15101304989)) (node (lf 1056891) (lf 7453376421863937851452) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230797) (lf 981890282822516800) (lf 121506572230797) (lf 121506572230797)) (node (lf 1728707) (lf 7084387488397454164012) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 7748515297854340235284) (lf 66528037642281) (lf 66528037642281)) (lf 3211559)) (node (node (lf 127005875298439) (lf 864783491727163408) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 1080969471201902644) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 120959835799626) (lf 16040943791) (lf 16040943791)) (lf 3293523))))) (node (node (node (node (node (lf 548869) (lf 3277145) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 1080956277062172688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405666967755) (lf 15033008180) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 134154378182736) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 119859854393360) (lf 13624369291) (lf 13624369291)) (node (lf 63225878437907) (lf 7600833263271384809500) (lf 63225878437907) (lf 63225878437907)) (node (lf 134704470319301) (lf 1117005965339246668) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 120959835799626) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 1080958479508570156) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 927833887449972776) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589652176) (lf 134149814779916) (lf 140752589652176) (lf 140752589652176)) (node (lf 1720445434587955310) (lf 9003056046445689634876) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 103914654638221) (lf 1080971125838446656) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565910645915652) (lf 7822284272944942678060) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 97867675353126) (lf 136905372803303) (lf 136905372803303)) (lf 3162411))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 102258474123280) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62127843434513) (lf 7822257256844736544822) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367919587536) (lf 114360350015526) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85771370446980) (lf 927831143905607708) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524332597) (lf 1116978477548339228) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 1008923978100293710) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 9002839868166017318962) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429642887) (lf 1116999921649516590) (lf 14429642887) (lf 14429642887)) (node (lf 1126002723126591642) (lf 1008911880922071080) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876131) (lf 8117450174931155845132) (lf 1876131) (lf 1876131)) (node (lf 17249018097) (lf 9003002007648207601732) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 131952334995532) (lf 221199) (lf 221199)) (node (lf 14027382981) (lf 8855392013067104190508) (lf 14027382981) (lf 14027382981)) (node (lf 1925227) (lf 1605700) (lf 1925227) (lf 1925227)) (lf 3359031))) (node (node (node (lf 122887) (lf 3449251) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 123158187737104) (lf 1417261) (lf 1417261)) (node (lf 118211795902611) (lf 864793388137316410) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 103366441533496) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 819747502097350696) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 123155771916316) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765561280206010400794) (lf 81373255860236) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846315739) (lf 7231970454783723536440) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 864791194952532022) (lf 10537361555) (lf 10537361555)) (node (lf 12685107373) (lf 1008923975550156840) (lf 12685107373) (lf 12685107373)) (node (lf 7852630117) (lf 9003074034455920082956) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 15100813469) (lf 981901280086278228) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 1008911881324724270) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 120958225186866) (lf 1941613) (lf 1941613)) (lf 3195205))) (node (node (node (lf 145138219352070) (lf 107213926793232) (lf 145138219352070) (lf 145138219352070)) (node (lf 1433647) (lf 136354475212816) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 123158187835456) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114405) (lf 127555966140476) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 94568939159596) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136297) (lf 7822194198753371848744) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 129751768203276) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248788669) (lf 8117504242315940200504) (lf 17248788669) (lf 17248788669))) (node (node (lf 51131384569869) (lf 963877535123947578) (lf 51131384569869) (lf 51131384569869)) (node (lf 140750441906360) (lf 954857684640104492) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638257863) (lf 111060607123476) (lf 15638257863) (lf 15638257863)) (lf 3326229)) (node (node (lf 56628540137479) (lf 136354475827320) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132727140421) (lf 864793387331960884) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 134153036005436) (lf 1957999) (lf 1957999)) (lf 3359055)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 864785690750451728) (lf 7046897705) (lf 7046897705)) (node (lf 131405666967695) (lf 123159127375924) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323242064) (lf 134154512400466) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 15944059559947) (lf 136350381572112) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213631667) (lf 1008900885000323100) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330671253) (lf 1080980466318344268) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131113) (lf 115462680232016) (lf 8121131113) (lf 8121131113))) (node (node (lf 117108525670533) (lf 864786796906020910) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104750433446215706) (lf 7084369471799921393704) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140752589553824) (lf 7453313345080875483148) (lf 140752589553824) (lf 140752589553824)) (node (lf 2056439) (lf 7674755369545411149892) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 113262784528460) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369543813) (lf 927836086473424940) (lf 15369543813) (lf 15369543813)) (node (lf 136904835915945) (lf 134151559610406) (lf 136904835915945) (lf 136904835915945)) (lf 3391789))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 96218878664843) (lf 116553870114832) (lf 96218878664843) (lf 96218878664843)) (node (lf 16174948559) (lf 1008911881861595190) (lf 16174948559) (lf 16174948559)) (node (lf 1990771) (lf 129753781469226) (lf 1990771) (lf 1990771))) (node (node (lf 94568470126724) (lf 963859940924637212) (lf 94568470126724) (lf 94568470126724)) (node (lf 11363716799950966136882) (lf 837755297698627612) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 118211594469526) (lf 1008923978502946900) (lf 118211594469526) (lf 118211594469526)) (node (lf 1153058410315186360) (lf 9002902918560800620594) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101165808402580) (lf 10939367476) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738222026781) (lf 954855485617045544) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 8707754992490189996044) (lf 1892515) (lf 1892515)) (node (lf 17248952513) (lf 8707800062571324244042) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 136352529055820) (lf 1319063) (lf 1319063)) (node (lf 127557309087940) (lf 1008926174841880620) (lf 127557309087940) (lf 127557309087940)) (node (lf 7315742763) (lf 1720402) (lf 7315742763) (lf 7315742763)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723149) (lf 119852807847952) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361344659) (lf 927843783054819386) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 114361557975096) (lf 2007157) (lf 2007157))) (node (node (lf 5435957263) (lf 92364077555752) (lf 5435957263) (lf 5435957263)) (node (lf 135801968320663) (lf 1008922875233206300) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139091) (lf 91268860657676) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 9002857885863061717048) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 954863187500105782) (lf 12550627475) (lf 12550627475)) (node (lf 12953559197) (lf 8855419032465845207080) (lf 12953559197) (lf 12953559197)) (node (lf 16443580645) (lf 107762072190996) (lf 16443580645) (lf 16443580645)) (lf 3178765)) (node (node (lf 1335331) (lf 981902379597906006) (lf 1335331) (lf 1335331)) (node (lf 1053955576127045770) (lf 7822347324439237607470) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016382146554406048989228) (lf 108863999754296) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342661))) (node (node (node (lf 1812045835) (lf 102265520603152) (lf 1812045835) (lf 1812045835)) (node (lf 131403384971431) (lf 6862945485923151052828) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852499029) (lf 1008919579114192960) (lf 7852499029) (lf 7852499029)) (node (lf 1117027414004498644) (lf 111063828348996) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161240211) (lf 864785697394393132) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023593) (lf 9150359772062875484200) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101305051) (lf 93467883945996) (lf 15101305051) (lf 15101305051)) (node (lf 15906611389) (lf 8560280143281303289912) (lf 15906611389) (lf 15906611389))) (node (node (lf 85837127663781805736280076) (lf 105558217064483) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 565315) (lf 1116987273641361452) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 129752305074196) (lf 16577781959) (lf 16577781959)) (lf 3490077)) (node (node (lf 96218610196615) (lf 85767007469584) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132727140365) (lf 1080966172666970164) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584210991) (lf 127556503011396) (lf 7584210991) (lf 7584210991)) (lf 3490127)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 127555698237606) (lf 123156845395984) (lf 127555698237606) (lf 127555698237606)) (node (lf 1071971074416656582) (lf 123159530078260) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 132507192107217) (lf 129757942218856) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 42333143965709) (lf 783715955829489692) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089971177395601554) (lf 7822203199355556839452) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 990909030104334484) (lf 1117010363385823308) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950943288) (lf 120960372670546) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 954858789453594670) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 7084387486198430908456) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 7305757406889440149516) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 9002920942854914785348) (lf 2105473) (lf 2105473))) (node (node (lf 8117288054694580748428) (lf 116561319460940) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027664488512300269574) (lf 123156845658156) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789388457) (lf 111062083518506) (lf 132506789388457) (lf 132506789388457)) (lf 3506479))) (node (node (node (lf 1409392645) (lf 3506545) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498123) (lf 136347495333904) (lf 129204227498123) (lf 129204227498123)) (node (lf 1728595) (lf 963870381587398710) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 103366038880306) (lf 8255332435) (lf 8255332435))) (node (node (lf 3154255887) (lf 123156242333724) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 9150422815860589019164) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120885333) (lf 1080987070099226708) (lf 8120885333) (lf 8120885333)) (node (lf 8255332411) (lf 7748569357542543196210) (lf 8255332411) (lf 8255332411))) (node (node (lf 12349341846) (lf 15032811555) (lf 12349341846) (lf 12349341846)) (node (lf 35738221977645) (lf 1080956277062467624) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990851) (lf 8707773006888699510796) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 9003074068540780544074) (lf 3195139) (lf 3195139))) (node (node (lf 1237135) (lf 963883583041880142) (lf 1237135) (lf 1237135)) (node (lf 15570960582) (lf 9150666019036560490540) (lf 15570960582) (lf 15570960582)) (node (lf 15906726091) (lf 1998964) (lf 15906726091) (lf 15906726091)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 954876376337989648) (lf 130303739125901) (lf 130303739125901)) (node (lf 8929206032956583854226) (lf 1080966172667117626) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528305913909) (lf 129754720993336) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1543675923) (lf 123156576927779) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675685179542) (lf 1117015863360159772) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 103363488743436) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846266589) (lf 7748515317645549535288) (lf 16846266589) (lf 16846266589))) (node (node (lf 14698373275) (lf 123158390030390) (lf 14698373275) (lf 14698373275)) (node (lf 1441187618913452064) (lf 9150666016837537234984) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 16443547845) (lf 115458653700116) (lf 16443547845) (lf 16443547845)) (lf 3375377)) (node (node (lf 1368227) (lf 1117010368419266646) (lf 1368227) (lf 1368227)) (node (lf 59928820162635) (lf 8855392014166615818286) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175177963) (lf 129754720993336) (lf 16175177963) (lf 16175177963)) (lf 3293511))) (node (node (node (lf 5033517067) (lf 10939367440) (lf 5033517067) (lf 5033517067)) (node (lf 130853629149350) (lf 8043537106642709839900) (lf 130853629149350) (lf 130853629149350)) (node (lf 7852433429) (lf 8855392024062220468288) (lf 7852433429) (lf 7852433429)) (node (lf 7986667575) (lf 127556503011396) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 927848737165393964) (lf 29139004465171) (lf 29139004465171)) (node (lf 136901614297257) (lf 7822203205952626606120) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832853149) (lf 107761535320076) (lf 14832853149) (lf 14832853149)) (node (lf 1153058959399813308) (lf 7748515319844572790844) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 103914386186389) (lf 927848738507571264) (lf 103914386186389) (lf 103914386186389)) (node (lf 1614019) (lf 1008906383632285740) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 7748479269057321205780) (lf 1908841) (lf 1908841)) (lf 3490079)) (node (node (lf 127004935774343) (lf 1116978477548142608) (lf 127004935774343) (lf 127004935774343)) (node (lf 59928551661581) (lf 954868679756480564) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 129755660517446) (lf 16175194319) (lf 16175194319)) (lf 3195219)))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 1335431) (lf 1335431)) (node (lf 15570763945) (lf 95662612267024) (lf 15570763945) (lf 15570763945)) (node (lf 1071970524325265550) (lf 1117012562409111604) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419347153) (lf 97867675353126) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 81000834017453136196747268) (lf 864780749122306076) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538661834773) (lf 85767007666204) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 136354475212876) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 134155183489116) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1761431) (lf 123156979802158) (lf 1761431) (lf 1761431)) (node (lf 846779546229620890) (lf 864783492532666408) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892581) (lf 7305793435686459179020) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 8117513256112264724548) (lf 2105593) (lf 2105593))) (node (node (lf 8117414157133615890572) (lf 119859854393420) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15503843527) (lf 1008919577772015660) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803241) (lf 134151828045866) (lf 136905372803241) (lf 136905372803241)) (lf 3309875))) (node (node (node (lf 13221601413) (lf 3309941) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695816810658) (lf 1116992771199516688) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438002440724053245970) (lf 1008922876978036790) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 114361155321906) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 1116999920441557020) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 8855301932278463594524) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1080987070233444438) (lf 1794139) (lf 1794139)) (node (lf 2056435) (lf 8117513246216660074546) (lf 2056435) (lf 2056435))) (node (node (lf 3959660571) (lf 131952334995508) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187757) (lf 9150512894450206359592) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 8707800028486463782924) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 9003074072938827055186) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 123159128334414) (lf 4362346525) (lf 4362346525)) (node (lf 99740291233317385855918146) (lf 7822239238048180518958) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250187) (lf 108863597101106) (lf 16846250187) (lf 16846250187)) (lf 3506497))) (node (node (node (lf 2751602693) (lf 89620666875920) (lf 2751602693) (lf 2751602693)) (node (lf 129753983303820) (lf 123159530078224) (lf 129753983303820) (lf 129753983303820)) (node (lf 5704933445) (lf 927847081589702720) (lf 5704933445) (lf 5704933445)) (node (lf 13724918087123332661300) (lf 111063291478076) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 5570453523) (lf 1080956280485314600) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813353) (lf 6862963506918730334248) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020867820175514) (lf 114358605185036) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17248985309) (lf 8117459206319666413624) (lf 17248985309) (lf 17248985309))) (node (node (lf 51129505521685) (lf 864793393975787578) (lf 51129505521685) (lf 51129505521685)) (node (lf 1441222253865271328) (lf 819749693805723692) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 7047274535) (lf 101165002326036) (lf 7047274535) (lf 7047274535)) (lf 3522833)) (node (node (lf 30239724216359) (lf 1080983770423492698) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 864791188308672564) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 114361826410556) (lf 132507057823917) (lf 132507057823917)) (lf 3244363))) (node (node (node (lf 13624254603) (lf 116559171977232) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 774704901304713244) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1117015865776078912) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 127556637229126) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981059645083369476) (lf 981879287706239020) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 819747494782468136) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 115458116829196) (lf 14832803997) (lf 14832803997)) (node (lf 1056879) (lf 7748542341442337062972) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730843) (lf 981891934036115520) (lf 121508719730843) (lf 121508719730843)) (node (lf 1613893) (lf 837764093791649836) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 8707745989688981749780) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3309863)) (node (node (lf 6715398561535624495238) (lf 92364077334544) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535523139655) (lf 1116998268757737524) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 129755928952906) (lf 16040911055) (lf 16040911055)) (lf 3342675))))))
set_option maxRecDepth 524288 in
private def p35660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x414e05b826aa0a31b14192504f8296066a826c5c30112090a825ccef19ea092c682504984ee411e30085fd0a7912ee25084ba87070dbc1c1504588661cb4287504387720ed420583a4a0570934815503f8e620db281ed03d207e349c1ee8d44a07f40f481f83db1a5141062a28386a07f0f8481ecd371a6a0fcc690503b87de0fac1ec8f12a073034c67950378e1e1c243575035823e12c2819c3e307be3c92818c1ad036604c2817c1d300ee08aa816c549071140ae1fb85490b5e0dbc0e98071007208ac3c383888f9b20443e65029835a06cc09b476590221d92813c7cf0ecf1ed43b34f2f8ae63cba812c0fb02d9408e2a685691fd10da639881cd06d1408639286f6a03f1cc480ec1cd06d5406e2f780b704d140661a7872506d51bee05086fb00a200b280bc79b0ec140567f4871f0e294036398900ca0271a743528714a02311dc07f500f80ee08a23cdc84d0f3540360e6850ea01737c42a38df28273198429e4135826a06bc09c500981e21162803c035070a01843a3c7470f8d401601a8384a0070de402980c90749400615f8f2e9fff1edc7fec8570f251dae429876a9ff7047c09b4ff98c223fde6cf87e69fd31b0435f853c815f16ec30240ab8156004c057420383ae080a7bac07f079d3cbe0eb8f749e373a4c1ee8e829a7f34fc78d8fe91e1d34fe79783df07ba34fa797cf2f07ee34c27fac5bf079e0f2c01286c70a793fce2a786690b493fc62a786a30b493fbe0d380d49fdb1b0c27b86f69fd705042654fe987ca0f746914fe78bde18427f2c5ef03be09aa39ac0c90e693f8e03f83d09fc31b1c22484dc9fbf3f7c78d83f51a7d3f7e1f983f91a453f7669e8f3b07ee3c627edc54d0b6e17927ecc34d0de53f5e01e80cf00593f5608e81c905e604da7e9c6bb028a0c327e8c6cd1f9f17cc38a4fcd89f6142a7e5c6cf0e293f262c686a69f8f19a437a4fc58c9603c414b419f8c7614f433d866e833b06740d6819e9f6b14747da85d29f870a8c23f80d902013f062b0804f07353efe042852f0a5a14a4122814f00591d1e42787469f7b17e431446b18d8a1c52356c6b10e161ab27ddc7210de13ee601883f101a602727dbc7d30f893ed6411884d10293ece2d7824d0b9d1d8e0e181328e771f2c39d876301f93ec60528175030206e27d7c31703713eb61c285d31f531f24413c841104d1e1e7d487869f571a2409482d49f5321343e24fa78c921b3c14c4fa58d1204a42584f99905a1d8a7cac1ab1016214c3b84f8f8d321a7c38a4f8b8bee18a27c4c1b1035e09ec38982d69f0317e413d47898d8613722eac37b0f1117462b48213058a015410245138baa144c2e847e1825a18b609581b88c4f189c386862c8f13170c04483ce81c31b3419040cf81c603840dc4005806600bc05c805f019e00147c483770fc23e041c8845b1a9236b47d183a71b6e1e246d447e18fc236b27c0c5551b691f861d68db28fa312ac34547899f323e523bdc79b109a20ea39cc5810f121dea002c0b7019e017c05c80b100661f846a48f81000a3e2239ac603083500167c587351b5a0ddc1d3802f1b521bec0028d848e6b091c01780a700fa1ce46d68541074e36a42ae8f950fa21cd440c868f0b013e2e0178fa30b8e02bc7b4c18f031a1be27a8c603083d1bee0ba8181014206e40708f508df31be438486fa9ea3075c053802d02ea06047a8478183b63da2003c00700063e2a3a1c7430f0100160038005000215840f483990efe1f5e40887d68fc3033c02f80b9006a00c4019802f198a33641bb8f8f0fc233a27c7cf8f1f093e7e383861110aa367e42b882e8fb721343ed47d38e6a1f423c4c84d10311ce60178fa31b3e381c7cf87890e721f4c7ca83a71bf13e8e1bb87e09b2f16bc2d68d969f4321343c347dd9f221f727c7c03119be1504018803519b2001c00083a719b615741cc868f0fa2213440c85810aba3e3a7ccc68f0a863e643e84f9f800a000c2d782289f3b1c3438886f29f37047c0dc4f998e6a3e5e40c883b1f251fee39d87fa9f2b001c000855d0731206e39c881a9f27160428b86589f231ce43e94f8f874e336a7c6c68f1a0d3e2e2d683c08ff31f7c42087f89f0336cc7c08f89806a369a7c3c8230ba51cfe39f878c9f0b00d40188cd919be0eb46724f838fb62134411477d909e1df27c0c3ad1b591f862ab849307211cfe39f87e09eff1e743c5c8410f153df62af85808eb720d43ad4121824a04840164f7b823604640164f798d863dde0a684dc9eeb0164102434186823dce0e2836a9863039414b4b15845e09e2587cb0f05d60b741748b14961f2c3c61882df16552c3e17082ed161d3dc66688db51edf09346c84f6d9eda0cdc1958b829edb312c1988b889ed70cc46244f6981ca190414b4f67835e06cc0cd4f6583863d8e08e81369ec305240a683d09ebf3d7c77283f71da53d7e1f283df1db53bd61fb8ef49eb306c40da819a9eaf075c295828f040d37666ec8f591ead0a6e6e88ddf0536370a7accf591bcd3d763848233064937666ec82a70536372a7adcda3054e36da7acc29d1b753d5e6e68dd99bb20a846dc4f559cd218247334f5380a23d4602a81b89e9f1c240ab84dc9e9b0bd408e8134997b330425b8cbc9e9700fc1c84f49807a04427a3c45f08da360a7a2c033006233127a1c24f049633ba7a0c24b1b21) (ReplayFast.packedGroup 6 0x4ba87ec5ed21f944c605b912ca25f00f4053512d86ba440c06a51298bde44a2895c22d04f144a688390f50c1d449e17d836ca24b20243b4512382ae137a890c5a11fbd447e2d08626a23b051435d830ea1bb05bc86e80d4a23705142655119836206dc09851178ede1eaa7f7cfef02dd44562b48202a227071c287511188424032887c14d09bd44362f68400a083308c3919040a217055c36784dea2130e7420e86138e2612ca306c6130dfe1832883c1bf220b1c741ae51038eba1efa820d04118461e4627e90f084a30d7412887910f7941068208c22a203047418150ff823a04ca87ec0b9080143ee4168610a1f339d41f58d00a0fb0fa467b5041954e072c82081cb065228dc83e850aa1ef1b0c26f507d837a13bc6058c1f012e05040b7876d8eda1d6c0e5850f084210b483e80d4a1eb1f0441c50f38136172412850f1838e142a877c5ed0c2143b63af880ea1d71f9c3ab50e98bf209e2873c60304f142062f8826a9afb35f484050dd8eb61db285ec10b026141fe1068db2a0fb02e4609504189c6142a819ce571c5239248158cf28e7b1cf43bb502d8ace408e2a685a4a02307241b6500f81aa183c3af8838a00f153484850058bee188a7fac39d09653f7e2fb862a9fbb369c2a58db69c5b340c750824d1c593f3e06082749f9317e413b4fc781e2192c14c4fc3802200740884fb183ae41fa37dc03d0df53eb601e8fb09f2f0dec83e41398aa604e27c9c36f1f59216e2a18f9290b3075c86e485786de401a42ac5431f2d214e0eb90bc90a300cc808484f9fbe3f72426c3e52065211e01a904090831b047e7483d83ae408a41ac36f205920ce1b79004902716c4807481186f63fd2406c03b1f851f0e33d8fc887831c7c7e3422783a6089a115c1d3045508a60e98228872b0dc41ca439b86e20e6a0f5c1d103d507a60e881e885170dcc1e041d583aa0a2a1c2c36f07090e061b7838087130dbc1c4443f86ea10fa1cbc371072d0e661b8839888770dd421d443d86ea10f23b9c7c30ee51f063e187c08f331f0c3cc475f8f861d7a0d5c81303551dbe409876e8fcb204c3f247ef90261fba3dac81310191d76409875c801f1ed400747558f6a1d523a6c7b50e991cf6408873c8ea720443a947fd90221ff2416c83510651fb641a87ec8f2320d43c847a5908e1e92400c8471001202e429880a8f5f214c3d747a390a61e8a3c7c8530f1d1de642b87789013215c40447e790ae1f9a3d6c8570f591e9e42b87a6902f20b441e4807905a201a3efc8410fbd1d464208750900b213c402451d909a1472399c84d0e651fd642687f48e0f216c383481590b21c1a3bcc8550e0d1af642886bc8a3b205428e4777902e14720d5c77703551dd63ba81aa8ee71de40d547418ee606aa007c741001d1cf639e800e8e6f1cdc00747338e66003a872c041091e0e421e1c37307850efe1b983be88830dd422050bb86ee42ea81fc1cd207d3d2e1bb8f4aa0f3076483c506986fa41a2800c573200140be2d8902ea013192c8044fe386f63f8a7e6c1c71f993e9e0ed8fa69eeb0dec7ba4fc186e23f027bcc4f71ef108f60ec823c84830764120423f83b208fa857c37b1e950e461bb8390879b0dec1e643cb86f60f2a618c1db186111461be8450840b075c102420183ae0802103c1d7040d090e0ec82428527076c149429783b60a5a22cc37d08b1114e1be845283ff075c0ff429583b60a5214cc1db053109160ec8244874b0de41d243cf86f60f3a1e8c37b07a1115e1be84569ec30dec7b050ab86f242ba83bc2f9215541360ec904c8a7714ec83b5019838a40627e2c1db1f8917460eb85d09f4701047d150e3812e302a870c5f90c55437e06c8289202e040286ecf2f040a15a41da50db8282307a86cc0e702211dc63b881aaa1af039c06790352005435601d83868f07211c3c150d3823e04c23d4c8470f51434602881b88ef71dec14450cf8bf21892866c11d060604d2865c1c3026143260a58194a18f0e1c862c7cd107d430e06c908aa18307241b550bf8eca20fa85ec051215a080a85dc555072142e60e58136a16f175c2ee853ca16b05543c450b380b20ed2858c71504e606e2857c0590ae60e92856c0c5018200b21c3c36f070d42ae33f90a9823a0b52853c4f90a1542966b58e6502c234027aec1531eb935f6230847708e635f2851c6c309ee1bd222ac37d08a9428608f9082a13f06fc197813f02d942760b6824f02d5426e0a286bb0872132284cc6c506413d1e7a38deb1a9e119c6f65097896e31ea5a3c4b7168d42562fa85f30a79424e08e82d0908b211c42250918ad21692847c3dd07ee34e2846c70b0e1e1bc2845c36f007603fc813838688ab192c22a508986fa0ddc24d5087829202840ca50858e42178437950838d0a0e8c25950819cf635c42348e9a88ab03c422a507f8e423f3c832853ca0fb0ed41dc8405074941ee0a08439098d41e61bd85c30a7941de2968021040941d60e587230a1541ce0d69071836604ba837c1cb0a1541b63b1906b838606cc0cc506981ce115a833c45d08da37aa832c5710ada1c52831c22d06410a260ea8288a0c3093c668505f86fa039c22a505d8d8a0c8a7a3cf4708f611a47044fcf8e423f3a82dc37d08a941662ae804d0b02019482bc8210e9720443a55055823a0b5a6cfc1d70ad208023c9cd9f0f25)) (q (ReplayFast.packedGroup 6 0x42fe06c82a324aa42fc42852558a860a8c92a52738736145c21f5271887e1fee3fd87d4a4df150c3479058a4db02fc0d5526b9f221cda92ac63524a949a6399874500c9499e2b98059040d49962ce86a6a4c716dc7f152618036029a92fc55121c9497620285d4a4b713347f1525980ee16c41e152578b22086292ac68f08ee196a929c557091a3d2a928c5511e95493e3208294a49b0c0409b524b8c7e49262a7866ea48f063c7a4524580fa08f2921c55d248301341cd523f8d261db291ec63901be10fa91dcb0905c62fda91cc63f20d148de2f7860ea46b1c74896c1c1225948ce0ec81d704ed45e63249178857319d414082e105712c5601690ad162948c604b81bd02dd48be332866d208d48b613c827b046207c429e522b8a1e06c420d517d817e45f2914c4350771489e81a92258e161c4c312522383920d92910c04b006a01943a38382a43f055c36784dca43b1c7c33486aa89f713ec90dc72921e1440e881835ea4330d1c82851bf839a46fa90bc68705b148563868f5304f5484633b811705790bf617e9210a4271ebc40a52118e560db27ebc07d03b23f5a907c675057948368308ea0a1df15f48774f35825212d2789d03d109a3c4c1fb8f3481d703bc07581b8a417066c827814904854826008801b0159071e0e384fb0a1132ae53384251955481e0a581b8a36b031c2fb91b4a40b052c19252039986299c2138caaa403180c064841ca18b431432c51ff875208628e4c117239147f6196911d844644728fdd1d51bb147de18791f706b947e618791f78f5e1ee28fac07d23e544868908421235647b28f9c5b90481464e1a49192a24310848d59120a3e31aec0a287ad061d446e35d911aa2431c842108a67193e10948908caaa3db47b453351ef829641728f6ccc30852327a51fc2dd147d47ae249866ea3d3190433751e78382406c38e8ffd0f6e0d7a8f2c09519a1478e0a084e72049410635d90409fdf06f43ae876f1fdd467e0a5919ea3c303140fc827aa3bf0414086802c97ff1c245ff475b8eb603528edd1db02a20a4a0f5c04b03d5472e30191caa3bb09d40db82d8a3b73f1414a864909b947661408fd2a3af0a0418651d581ca0a4a8e9c12909654746856827aa39f0df41bd84daa39b0a0471b51cb819209ea820c2232036410418751c98cee0aea8e3c735209a2dba8e2c15509bd470e04a900ea3831dcc3f851bf8e6214328b2c4df036a106a8afc2f106da439e385870d1825436e3b787b2a0831ebc3ca4f4f807a0292612c11f1fe9308e0a084c8981707b413b82750e26302a609c1ed04f6302e0db82d697ff055c8af8f4e97e3050c1864bbd845a2dbe06490e6954f027451bc7550f9d1db651b8c0b177a10a46128c230eda071c8224943807e42ea3b6cbbd084228dc3b68c0b0852309461187210a0d1db651b8bbd0842302c2148425184a308c609872d0bee1db405589418bc218a23b6ca37177a45946058429184a109460985f7184613e43968bff154e1084820894312821db419d832f16de2fc42f086c504c6188c38a86f3046a16540cf476d977a28dc8b28c0b184610a4612872d154e025c5ff81bf0eda436a8dec3a1083146ee3b5816ea3733dec09b4f1b9e3639c28dbc5210a6219ba891c241047a170c89151a5846646928dac3a1083946ce3608242a3630d740b791af8ede1efa8d6c0b901a92ef65de8daca3571c8c88951a9838606528d3c1b106d54696146802ca347191434551a182ae41428cfc22d20a146760a381490059466e16d821ea333047c2595197853242a23adc75b0ee9465640587e8a327052c82851918aee0ed28c7c70b0e1e1bda8c6c5d323171d5441551899a0233dc1ed8cfaa30f0ef48c2c7e708012ef65de8c22a30708b412d51818d021c528bfc3bd22fb17c4200517b8d920c8c8bcc6450e2945de397836aa2eb17c413451738072027a5ded151177945c68b883f507c639ba8b8ce7507be3a1a8b7c5c1048945b63668324a2d71b0c27786f6a1d702dc2f7900e977b308c6058aa7146e43ac6128431177a304a60fc63b0cdd2ef651b80b92082407c5ff8aa71816025c0de80d50eae1d643ad87e70ed61ef45de8bf1065e44f41ae8cf50dfe02ac20085e107c239a25dec1bd2082407c5ff80b9012e03543ab87e7183e1bfc2f385f1225a2ef419d8b6f045a44ac0da9050a27b04fc197816ea1d7410480f8bff012e06f438e90eb225a069c391913ca1d7025c8b58bbd2082407c5ff81bd06760cbc5b78bf1045a41440da912b0bce180c60980b9183e43ac06a516ba082407c5ff871d037a02dc2f7913122ce403c19d87570b8e2dbc7fe901b044209728b4c72f2181459e05b80d4a2cb41048b1c725218145863c48fc520b9457e7e28322a2bb16e411f515b8e5e18aa8acc1c1013244b28abc109020600b28aad073032d454e0c88134a2a3071c39184fd0a15453e3989126a1c7042c09a50db89de436c8714c1f8d8a307a412c81b1049452604a9148a29b09d413d85fd0485307e20083bb077a307c2779122a2971c8c0e6850aa29302dc11180d52036451e7fe8756a28b13bc28551438d760ef42655141817e100a89fc4210a0d438e27190e302dd44f688387bf0ede06fc605809702de138c837513b8e5e449a89cc6cf09c144de2d0862aa24f072489351358bbe14f2899c1b1036e) (q (ReplayFast.packedGroup 6 0x210e22290348f4f11147d247a3839641123d0c2f5040d0abe06581b8834b0a0433a82af0f461e840d287a68f470abc3d087a30f5a210c18686fd0d2d1e9e3d3933ea7970ef48e053c986921bca9e3c08104814f168a1919522fd4f0e7e3849aa78313dc88753bf862208fa9dec023003a032a9ddc1cd20894ee609482d8a6eb14743a2514da6ea45326accd59276a38629dbce071aaa0a8c6e153b5854637229d9c6ef22954ec61ed8d22a75f13e424e53ad83660b629d5c4ef09bd4dee9bd81b8a7530c6c0dc53a7a3a64e961ce8604a74703b40dc4f5f9ebe344c68683dd1a1d4e86548833916d94e7e1ee8834a73b055c0a7845685af04a416b539b83264b829ccc1c301554e5e0769386a72b202c3dc417381d6115a0b8c171034205ca9c9c09715c54e462429246a71f42ac8018274947328e41708a289bf301541024d519bf235441518dbea71b01fc054538b9f8e0b626ffcdf119ce0f7c6ff538982ae0c9a6f4cde91bfe37c41ed8e128eff016410141e983d2012c3bf874b00cd4dd60609374a6f706d49bd8274a70f0c4c14c53858e1a1c4c3575377a16608125bdd37716f60b745c65383807a04c29c0c3e508014dfe3d49210a6fb072c287537b862e02148a65379862e090a9bbc2e105d62dc293fc04b24fd4dd603e82749f9f101c2ea8fcea6e713fc05553718c0610d29b7c19301554db60758458a55b1c3438986a69e6f07b496d4ded880e17526f4cf371bda0f846f44f3787ba0fcc6fe4063806a018c3a388329a3321144184d159a320f7468a4cdd99ba37a41f28cd899bb0fdc1ee8cdc9a3b0f7c68e4f29831e4ab26a3cf291e6e0f7c6a34fcf8c0a3f3c1e7536b81d20a5a861c2a321854da62d68f92813f003404f536781b20a229b2c01b04814d8e137823ea6c3051c07946fb83ae1bea58ad233162948b6823922c9f2715247c94fff83823ffa9afc5470cb14a6e1ee929aa52317bc94851298e3a44a2898c1c122614d762399348a66b158c99a477b85461dea952c549254949ee2a0927aa42b031490a517f817e45fa8a1c14522854d6e0e09166a0f7139c83d53598e5e0db2998c12526614d5e19d910699a7083466952db823a4b6a96fc5f725bd467e1a3919ea6ab072c7fd53538e46429a423c36f108d204e0e98812a3eb095c8fa5239891648e28dac42f23694d4600b801921294d3e2a28832a69b16bc114534b88ea0e1a9a4c54b070d4d1e26683d0a68b06440885343819e04428e9c68923a54d062b185650e294cfe33a82baa67b01f403c8278a677008c00a8189014d42f60e190bca6731c4c388864d21294cde0d981af032d4cd62d9854d0a794cce02981b8a66307cc16b532f841e36ca7ffc3571ffe414a996d06526573d4c1025329a2f20a62993c1d706f215cc7f4532586560cbc55142b185020ac2991c5c3011213dc1e853218bf614f298fc0b9084e4c762f68402a637021c26a83d0a63301f412152e18e1a1c44378513d8e3e1a9a3a7c72b25c102ee0df913c813b02e405d874f01394c5e93a8452851318d41445255894248f291dc63f08b1207691d8be28a33130428c881c8ef7036431a877b24a94c562118b3aa6270d2437a531181ca0442987c5571e954c360c68f4ea61701f412053098046044297dc3ff25f50a2e3ed828a83d3157c025820d03d14c1e2dc8242946f28dc1c251c1a3821002982c7ef08014c0e85583b4a177010485d52a789824a9a980c64125ff039414c52fd857e1e021cac7d30fea10fc21e8517077a0e5297dc04f0ac20e6297cc1930de50efe2d683e109820efa93ac52324e94bde2aa90e4a5eb190414c40bd8a420e4205dc0bb017a1cca979c8170cb14bc61888352a2eb02fc8ba4805900a1f1a977c71d0bda070421392eda1f60d7a909c6bb242647621acc71d06b143ee87d87bca5d7039c22c52e981ce114a804c37d20114b9e2db83caa5cb0964055529b8b5a46262a4929aa2e345c48c452e3998e359c1ef8d62a5c3072417f836ca5bf10bc20e52dd8e4e1aba358c7210d614b6e17a82d6a02f036431a82a301fe405c0ea4f57857e3d5c14b52d98ad24ada40ec07307c6207228cc51908814b5e188904ca5ab1c9c35392d38e26188a21dc7fb08754b4636184d8a59f16e42f2483f8eca20fc32e52cd8b6e0f3a965c68f0cb14b2612092c78a52080a962c5c307a14b0e1a88264a58301cc1f2809ca57f0534270527b8b5a182493d52bd9f4a0a5a145c0730b5a0a2a95dc55d257301341cc52b7857e081295ac6c50de5334e2af81ea8efb0a8c66947378efa1cda145c3e505154ace15f8296a563047c25752af87ee0e1279ac6891e694ab601e8111015b008c05652ab899a41a2954c023015146c60df91b0a54f037c31c8440a54b0f742d685d2a54700340ea484b8f82212a950c71b06bd1d0e3a187cea53f006c054529d802a008c053529b87123ea42e7481d89820f0a3efc7df10391f763ee828aa53318fc82d52978e8e0e1a94ac26504b616e412247d78fae1dda949c03524fd1e1e3c38384a52348dc3c990528cb71f2c31a88170cb5430e23f90c2a51f18fc073848b20b54a360268064a5170a54149852b25130074103528780fa0912942d27f07094a0e2948206a503170c0448244a4ff1f3c93ec74d00c949ee1eb85cea4f316c4145527780220e4293ac0150721) (ReplayFast.packedGroup 6 0x35aaa69c4272469346668c8610a8ab076c08c811d28a9534673a8e9708d235aaa67c5bf0795533627f86f8a9970d348b154c98e221c2431254c78e221c24a5d8624a74f16242ca8fe8a7174e9c7d541298252474c7d2877f27155316384870f0d4d3d567aa8e60a9871c3c369913ca9831c443848628a3ef164c2c38fe88347047416c41a1865a088c38e85ef034209a40d181a723ed06863ca8ffd0f5e1edc18781a1220952fe8ba917d297b1fbc3cb54bb8b16165c7f454b9839652de394850ea96b30645fb8a2f25de3032a59c54d0a5216d480985a4a96306c47c0416782c6059c6b04d1386f2344a9a5c033269551ce30b873ca84b171ca3953c18e3250929d5c6c327554d8e0e590a6a28317c48a0535d8b7a4d8a8f7c03526b9410e36193c090871a0442142d78d120b5a3bfc5730efd02761a491ee80db01b404e4f15a8be410a687c3f107ae343a69fce571c920fdc6794d138ad614f2688cd3f1e2a0fa41f883d71a4134366898d1107d20fc46864d119a220fdc76a4d139dd23b6c1f58d12a953180c1bd94a9282152be7d483809da70f5c7694de58d261a547514d939b263792a56c3e707aa39baa4ad4951c0951dea3b847308ea35c27a1d25304c92c665398b19065e2c7a6c9cf431b2552ae2dd83caa8d72e14a358a849e2b52ac1ec83eb1e2952ae69483d31a6d52a601290469b27364c66b54a78ac61812a52c54d0bc93c76237846d1e39528e1ed8d30a94313a465944d7810e135c0ac549f97822f141978a96a18f318419d8ac29bbb377466b465f8a9600ec23f90c70cbd52761f783f51ce14c565a99315166911e6a4e8d7108f2358aa4ec47d08f639eaa4dc82b0a2552660df9464a917522c17182ef1889525e2b68200a9235244a335465a8ca519aa4accdf049a36626c9c24d049e364aa49c56b08161812a48d0f50c15523e5938a7906762baaa46d4652209522e63f82e7185d519687a9464a4f301dc93c548988c611c479e4d8388ee11bc2308d82a90f2e1c544832f170137766ed83df1bb9521685a92cca90733446a481631b611cf62aa8f00809f013c39e4ccf99ca083466754818c2a0ee2a3fc3a1076151f6a3d820f04163632a3dcd89041a375270bc5490a8a385aa3cc56d0405422e005908aa8ef39ec23b8d62a0ff41fc6c240ad802a02b26c5cde3041a362aa37c32f28dd51d6137940888231044057473781b61cda712c04d0096389251fc64b147d51ce2a4900a9e833d046d2547187ae0fa47374f419e8236d2717c2491e8638ba87dc71d21f6441aa37c13f236151b668983d91dc951ae197833b16fd51a60758452a8cf1c741af46919a061a446834c29828204fc61454658e3a183a305c71d0c15518e87a9104a8c31c0418753e3a1324f8c82e545f86f20ddc1da545d86f20ddc1d8545b81e2126aa2cc22d068e0972a2bc0e70c994e962b593a4a89b04fc271944ca1b70ccc7e990db23c50ac63d282b0a7ab210c9ea5455852e14dc7bd5453836606dc0458f7aa85316ec20383ca9ec7072c17a8f62a72b16f41229429010206e281ec4f30de13c4e07a8134909b40f4789884d07f20fd478a5143a72a450a982d3050f7d510e1498023288551461de8d30a89f076412d544da462319aa25c4f90de9510e149801d28855126278910ea88f10cc2834ca9884a32a2a22c4f90ded50862f1853ca1a350848688206a887032c9d15441873a474a524c11d217128fe0788456947313bc3784a25944a28e45244a25947e0bac1728a24947f28fc3b6543f835a1432a1ec7110e1a3f62a1dc391076150e63029437885a4df2a1ac0e7092950ce00b8025014d50c621a83b0a85f0e8402d526180224982a16d29d05314f6e388870d27b54e1e38982d903724e1c9d1c0e9274550ae119808aa7874bd49e15429810a507aa13c71b06b535fe2b583a4989b0f7c6bf4abf8c820a5a552caa517fa31341998abea84b1c6c63e54238e22094c191941ea8430154a09541f8b7a0912a0bc51f282d4fee32093faa83b076412f5043a08615ac1da541b84c20c8c12254198ada0862a0bc5210c09505633692e097df06fc19c93ef235e05a2552d415154a0cbc5f7541586720cac55a54138e221c34a0154118b760f3aa07c07b00f206e2a06c03f01494dee137827126f53ebe9fc93c71f5d502e0768313052550262de8240a80f0a048e45405810a06e2a01d065040d500614c82d8a7ff16ec7ba53fd86fa0ddc24a53fba2be126a9fcc5bd047d4fde277914aa7eb13e48a551dd83b2075c0ed91dca7e70ce48f153f18fde1efa9f7c1bf06720d6a9f6c1d704294fae2269034a7d3113432653e78866189a9f2c52b0a62181240ad1430d7620529efc4f31fc13ec60b6816907de0f8c8be42d385a629fc1978b6095031c4438990951f6207640ed93de85a70ce41958a80824b0b54169812504054f8e0a98240a7bf4f7c16c53e1835a0daa812c13f066640929efc1b3064d4f76388870d09fe4f6e33286f0a7b316f498550838252420a9d3cfc71f49420e84193a6902b202c40a53218ac61692780c5b30bc93be62ff93209a3b3c0468e8ef8a7af073417e53d186024f429eac53d06fa0de425653d382520b647d2915f83b60df4325853c85e30bc48af81ed1f114f463868713279f168c35749059206241429e53cd85d62b6a99fc63f0cdd)))) (q (q (ReplayFast.packedGroup 6 0x433a75fc429246d3af608e8df89c5f0ca4717904a9d7741846da4eb78d124ee275ac1c921fd3ace11890489d635624855443b8876490a21ec463087938ee20380ae9b870bd49334dc1890656da6b9c3d10ffe4b1a60fc59329f51ffe9628b6f07991f560418409079919662a78c1e89a7134ca67451b840a367c028827888830fdc71c851b08820fc41f283f90cb23ae46b98eb121ca123c7d1925f0a7e148c75e8ebb2556145c75b465987ca37042208d4b075a146c1f283f91f46010432c8ec51d86151c28b8ebf0912039c1c885231d6919667d183ad21ca123c29f85232556372428d8dc51b96145e250855d0d1e1184319851700160e6c97987d48883110428dcdc3074e38ea28bc6330a8e1284347843f0fea20ec32c4441888256f4240845b1b8a10f606d8375006e0134250843d0a36145c1cd87d90ece1d3400780fd011e018221ec0db006e0134250843f1d661ffa1cbc04d09420e5c21e444187ca0fe4220801500460e4429095bb1b8e4d1c6e055bb888200541c885511b860e9cadf84631b89370e1f88dc288830fc46e195bb08820eb41d395bf9b9200dc6df8dc5009a128492180db0fb23ace3b3874d01fa025c0304441ab7a11041f28eb2ab7b0fe46e355bb88820f941fc84631b8a3ad66e38eb3ab6a3702220c3e507f2148c1c88013088211dc23195bb1d6618fc75a55bb8a620f446e2863f099a3b12adcc3fd257511061f884411b920eb46e144418a460e4400985310c5e0fc41f283f91b8e37046e183d1074e12fc6df8441268e3712220c0db08821fecabf55b78c7e56d62668456ab6706dc0d8810d026153e633f94f8aae30bec91150eb837a025c8755529865e441a395c72b2ae108f611e80c32a510a260cc92530329079e3cd81d10c6a036428e873303ce0a22ad8c34d22ed40962759024a91b109ca4655af86721db2185c13f061555ee0e2957a89b7054422584daab5b1234ad5c557072112ae25583a4ab5338a471a83071c8d569e238846f1ae1534e05c94d2a3f30cbc883813f23f15696380830c86cf1cbc1b350218d8a4082ad1c34d244556861518db682e70324a838172ab3f08f4acec081280945260de9148ab37133c22855998a5214c414c8124ab2f0fbc1f68d28ab2b16dc1e84d4587d2351266ac24f19a9564e0ec8f7111e1564622f84731a85563e29485210b49563629685250b49562e29785270b4953660ec94d8ab133e947975587a3a61dfc16b55858cfe4152ac1d0950c4935161bf884f07d60f9c6a255818b5e174a0b3c167198e059467a404f83a2013a553caa7106555fe2509242a3c7036c23586330881449601f80a69847072c09847b18e5e1892158c2b10f612cc62738c228cd7139c8f19125213510de0d78717166a429c59781b7036645445398f9b086d132605b875a886f2cc421b8b330e2e06bc8a244378e2e06bc08984e7096e2cd459c850f02821bf4219842d166e27fc59681bd01721dcc40787f109924c7c21b843907262cc433e84ac8cc719ac331853caafb180438a5569a12a18aaab1c7232ad105560aa9562aaf70d2c8bb557981060f3aabbc11f219555d6aa8853d078a137aab9c1570d9e0c8aab8c2ff06cd3fd633e8ff49097212c34b556f940a10a45a9556d8c7e40d2aa0c37b0aa65502a79c70d0e1653caab5c59d0c5555a62778506aacf1c3420b556580820e42ab1c15100595586421853ca35f46bc1ad555f8842556aaaec723286d53de39194f6aab71c8c9be5559836a1382aabc4291341555636184e0a273055c89c5553836a1062a1fc72309de50fc9d555518d8e1b2c29e43978ff60e5aaa7c08707a155362b286810a79552e3908628aa9300fcaa3c07f014d55163948506aa8716d42db84d8aa8316dc29e553f8a521792a9ec72929e954ee2479310aa7312148345537890a4aaaa9ac7f5100554ce03c807f0835050e33e903480eb3e8403a822b02861ccaa98c01d03e60a4aa97c68123310f0e2d683c2aa5b1ca4837552b884e303aa94d3f92502106aa93c6610cce3be2a92c67f0e2944d62ec9134a58b0224962552383961422a90c5930b0e14f2954c0152551547e00b8025015129fe7a98206941729fc505809b13d929fe04b809914fd547634284b2aa370df422390acaa330c648d955178bf23e04a81d50304ed54568bc8294aa270d3480f5511a24a48c2a87c4370991543600d80c1040a3e02a85c253015554260a09230aa0f191c3218714896b1a0438a8647096954160608278aa07030412155018ad2081286dc28121b518f631e863b0e2953fe3628326a38706f48e154fd8e4e3ef2840c0bf210153ee33d86790a7950862ed94208c1f17b4213860e82531a2409454f985f24152a7bc4f90a0d53d633e86a6a9e70e747fa81b7083953c62ce92dc85070a0c15d54ef886217dc396862aa9d71634a7554ed8cd244f2a75c5991fd153a638f86f09fcb0e7490047938afa1c6405b8fe70f263f92a73c2ff26a95396330913c889f121c1c840698cfa12ca033c44f09c10006034800100cd538e394842d0a0d538674f846d1cf5537e2b78714a9bb40c40cb54db8212040c85681b90292455aa6cc1d704f9535e0e0948ca477127491d8496a9ab07041ae5103a20603527b5cf6b29aa2d9c1958b80a9ab0cdc1968bea9ed72e1c7b58bf688f311e473a8e9f08fe) (ReplayFast.packedGroup 6 0x1eae0c888e310e603d416d832909c61eac45881bf113625163b587b906ad226e1bd837d213e05b44b39139139d1eae439832909c60dec1be87ab2392226c0df83570f7e1dbc84f816d128a44e44a947ab90e61eac493c76f0652138c373936309e622e44ed816d837e05040b648e38a6e0084296835505f60bcc17f834111c60814618895d124e077c70f4d31930614dc0158d31052e366caec89d69b3714dc015829906220c146cd83791b51366e1bb837d094237ac6708d9b20561bbc7064d319a1234c269bc37906fa3b042508eae9a630ddc1bd86ef19ba266a694c6ed211134261bc837d1b8a12846df4987930e57e449a49878a6e00ac0138019130e0a5ca2a8d09217224f2684c37706f20be417a83b52b1a1e8c49e498786fa277c4c384a11b89261e1bc837b130e3ab24efc37706f20df475584a11d51270e04a91b0930f34241ef89309307116c015837700320df437693451af9075606f830703aa3dfc817497f8216125a4bdc72b10e525de7d384d892e700ac00c9344925b126c3768496922b0bd414b49118bde17b448a95fb131d24167db83869203152412685cf1f5220ca47dc70f0e121aaa479c11d05f242e2450c70f0de522562e38f7090e7260c4398891804e00648a880a690e721cc4c18891114213f444a48a186ee0dec4504891930614cc4bf837b06fa224467d84c119fd22868b889729123260c680853312fe0d044488987122221cc05b84e309fa13e44b988a112f610a40de814101aa1d643b5816b01f624b244ac973012e2282448c983112250fc4bb489186f20dec2fb8431082d219e46989cb0afa2732299c4ef2c190d06a288d3110ce23cc80c8341056a00842968533040a22443a7958d20fd14ce17d8537056a00ac14b80270a6600649f092232b461bbc121889506cf02947b84341856a0d0480c913b11210d0639780210a6614b410482050682532c1b348f390ce23cca2848f7858e0812479c7252032226c0e495ee90cf514469888f710ce23cc0ad83672bf61c9486084e306520d0c0de85370a4a14cc2968905137e25ac4f280950172109c09f90dc8a771c948084367804e14cc29d935906ce06c41a1824321d114ee39285370056009c299853b05e20a5c9f08243276243a437791a68a771c94013853306f60df429d836b06861b6c121960f2ab243a229dc5f9036245dc7c08715058e14ea47bd4cb28a123ce0ad88672bf6009c00c93bb014e544c27c84ef0a4a14cc1bb837b06fa17944e188f7120223ecaff88f2938713e4277837706f60df404a8d2913be270c4d589cb077a57f2694c09509f213bc0de84e31a5217244cf898f028202e421380d50eb21dac0b7833d126134a61bb837d1a5234dcae289969a6f0ddc694837b1a6e0df4ae289c7077a26ca433c88b2c02219c27e886090cf219c80f80270a6600640ad80a506861bbc1218f70ac03544c4454341aaf60d04a8b4d31a8a234c4b0093bb11155806afd837706f2452ca184d31a8a2406469854b193ce1c644f241c5838a0d3c1b253b1a19e084ca8b4d31a8a2009c00c80a71a6145de01385330e221b1412182789a63582489395fb0a4a14cc1bb837b2c0e58348bb85e5069a407c21a960b1172025c69893b11a7945de39280210a5a1784b00960f06864f841b39177256e52c2b07c02b0042009c299852d2a2e090c0ac820521d206c40db836d058e42c2b00c5e1004e14cc36286d9048658048bb560d86f60df4968560b884a26fab03c8a52996581ab04c37706f621344529607069a0992b03d1e511e558060d890e8a7c31c941a193e120b9449e3929126a32b44348ca8feaa8a3260cafd89772c0250fe4398973084a10cc4b98873004e00641bd91ab287e2284053897f012e5142b02c42701720f7c1fb910d1fee183ab01c5a328bd5806afd837b06fa58044bf86c309b213bc21a945cac0357ec4bb898310e6009c1bb801906f60df4391936320ea25ec27e8973014e2284affc3bd012e57f6699845f1a414ff633493fcabf7180c1bc837b0192107aafcc37906fa4ac2a23c72d288d473e0a691ceabeb57d44564f5181923d42afbc3df132d57d68a889c8abe7147c29585872b054f3617c90fea40f2b849e68aee9bff070c9034cdd99ba37faaf8c1c90e5e57be179836c9b97372c6ae82a11a95372e14f82ab1b9557b637186d70e2957aea838456abd30d1486455e785e6424aa15c153285557962d985b50e290abea0782aeabc70e8c9e9c68927a557862fc95b6abbf411c29e85b904f14ea616593a8abbb1b4436b849cabb71b74371849cabb319fc90e55d78e6a3ac2ae8d1cb28225742aead4cb0605574e75b80f11f493b8e1ee8ee2aba3175413b51138e52444aae7c23104b95736091904a9c2f1c7c3574df18c7e115a6f7ce171be215046f755cb8cc2199c29e55c98386536c0994d79ab9235d42398d78ab9311d423b8efaab8f472c2ea52b58182021c0dc4edd8e4a4ad276bced708c23b72ae2c45f1a81570e2e08322ab8315bc33e83a4ab7f133424d52c78b724b1aadec42518dd3ace2988eb2aac30de41d19560ab77109459d55b78e4218aaac4c26500fa09729dcc2670efd4bce38587130c554a8e18392a304554b1e983823f010209ea955c5f71afd418674a84731ce1412e33e84b09d8b16e412b931897bf0b9c5ef4ec38e42)) (q (ReplayFast.packedGroup 6 0xae6a3908f1e2e0f9469540278e3217b440a4021839256c200cd5f90682224401083412a5a272401388b900560064b0689db09ce21821a0c525100a12dc1a0893d110624ca1a0c525100a12dc010837b068214944028673004e00841bb837d092a220c32788b92c1a276ca2f85770b422794a5887e906ca21cc0df833905d6212ca13436583920bec7ea836512ae0ca41a1921312d50d0629288050ce6009c010837706fa219c24a84971106193c07a88b911ba58341768881068224841bc89e5296251743f4857d0d2e108468c4379804258344ed837706f20ec401388b9111606f40a08525084210bc4d189bf09d2128a440c9db05da06fc19c94270f7e1dbc0b684e91345219e29284b70042234c4e488810f460bb48a595231396219c439842d25de26ca402c52513ce220c40289cc912300849fe488383964d4a430c11100420ddc1be94d0804f2184010921b13a2008490d8027239e056cafa89db087200841be8e0906ee0df48334861804e0084430852490fb17b4a46480580422012430c37b100b12dc83a89e686f741d44e4402780420ddc1be897e8043201401088612bf2220c4f2802713ce12dc44889c8804f009c00c960311ba222c05387e906f60df40c9817d10fa1cac4ab88730cee1c740e082e306be1eec3db87a90ef24724359827f257e0c8c4ed86bb12d52246013801909fe029a430c021004e006405384ff100a272440295f911060ddc1bc84b710c2279a443ce491c9a0f7472b4883900a274243ec18f03124f32402c89100411dd676b847308be3bb20eac63903a91c5e0e19071032914de814905c897712ec25080df0c7254d421f4533897a20141c144c7860204d2010c021110614cc3ba85370e2e272437486ef12ba254c2638967054224f238bc8830eea14dc377853306fa0ddc43e849b110624f408588b90eea008426382a10e2e33a243ec8830eea1ba429b487984ca097c19f824490171c7430847e98bda17bc4df95fb12411dd629989a28a6f0ddc1bc837d0a6e235444d83e511c6349229bc37906fa22fc3f483df1a821284697453391061e8c0e5802104fe4544391853309f250dc28784210eea202c29b8881110e21f41de889b11d20fdc37487e89017220c1bb837d116a21e44dd88bd136514de27c915106ee0df404b880b0a6e22b243cc88306ee0dec45a83bd138e254c3748cdc8eeb26ac43c899f114a265c4c78911037a050421c84b7017226bc83b894b022e1dd43b9882d101e2cc437e837706f2464430848e991360dec1be843908e63cca471c4a11a3d226e1bb837906f60df444d48d587ee0f7445a48bf86ee0de41be8f2109423c2a45ec43912a6349437483dd2b8922d61bc837b06fa34b42508d32916305049e54883abf214964e8852522a222c2292c52513a114de37689731af914961bc837b0f462754441899b0a4a26dca1b842d2acd149621381bd012e02e406a87570a661f9c4e783bd22190086afc8525004214dc45848a99e0a117c77d4537a2a22742010c5250042202c4d180210a4a202c45c84ff0a6e12dc4e4453786f60084292880b1172410c27f837706fa27244f389db08721cac43988a913ca22d4445853707ca0f746924537885207041bd904313b60ef44df95fb124202dc2f7871d0a6e00ac807929128ca0f7c0ee82db13be561414b48b586ee0dec1be8f111a660fdc2398f310dd2259a454c37706f221862ce83b490170ddc1bd837d09f21c8c8a88533115a229445a84b7039610e445f9045286e1cac43088bd115221cc1de871d1e22581469947e986f20dec1be8f3109423caa292c7e911c612dc0108525098e265c27c880a8a4b202c3f488e3096e1a34010852511aa24c404b84f9110114960ad833910e60da427c85370056149400c81110cde0bcc14b8dca9017238c4d188d50e2f025c44544c7898e1c5c1ef880a91c757e44e8837706f60df4391853309f2266c4e789c5286e220caff89b68fd357e401087e911d2275c47184f91389238e0ad88e3123225ea471c45b00560ddc00c88e311fa04446ba4919867224d2474c7e902b60084015837700320df448c892712a221cc19c833b11d1259e1bb837b06fa3ccc1ef8f2292bb0ddc1bc845f08c21284786495386ee0df4ac88d2508c234aa474c933022223a46be86e904c9254629b802b06d234241798296924f13e43f449198fd2008438b84f902b6202c47e95f7098d23f6015801906fa116c471845f022235da471c37706fa118c23a8ef691ab0df446a84a119c123561bc8cda91373c442508f0890170ddc1bc837d1dee128477947e9abf200844f389d10e5621cc3f487171116025c4d147e9867224f23d5c42921d51c5e1bc837d1a2e128468d44c786f20dec1be8efd09423bfa251c3bd22fe17c405f87e92382202c25184c6804357e4010452d8cfe1aaa010c98300420ddc1bd86ef19ba265a010cd290322008427c88b88043261c24887170f563f5444d82fb0a6e00ac14b8d09004214b41aa8341040e254448c88d5069a077c4cd88fd013633b244dc53700560a5c44d86931b71226e29b802b052e3a9c69b82e112a11eae0c880f5065221cc175871b037e0d6c49387be8e2f261c19484e306f60df469882db1a5203d40c888e310e61eac17c88bf0e2e1efc3b7909f02da25b489c89e08e2f4fbc4f3871726c5) (q (ReplayFast.packedGroup 6 0x2a23ebc7d70731347e29785690ace016c0164d1b890a417a2c2c3510339160e2b481d70a9e1a7c7c7863d0b8214f2288c5850a22160a68cc03300c9345e2b594de80330064ae44d098032577a676c0192b95307e00c9420968f0064af94b318032474258ac019183d2a0600c8eb28cc7006433149e7803255d24f2c0192aa1278600c954c93bf0064ac14155803205524eec0192ad1276e00c94c693af00648ce49d5803252ea4e9c01929d5274600c91f6939f0064a7d49cd8032536a4e5c0192a4d272600c93a6938f0064a9049c5803244d24dfc019237126ee00c9452937300648d249b780323be24dac019150126ce00c93389363006499a49af803248ba4d5c0191629268e00c922c933f00648ab499d8032477a4cdc0191fad266600c904690a700644294997803242da4c9c0192129263e00c90488df7006437d483d803220f24c3c019202904e600c8138833f00640cf498580323fa2090c0190241260e00c8f7a805b0064016453d803214f24bfc42d29e650da15dc7bb0f6e1ea43d682ba92f717543ff94ab2a0925cead08da092db077c70e49538a46254a440c46f1101202e2f7880a92d710846a249678d8640f2141c115050525469bd8950929f01f44a744ab8ade12aa323c6472b3525961798eb482a30704a33406782a2019a4b1c67929c9128e03e84a292bb006413380b12159255e199944c92a714ac9fd41a585c206924a8c5bd1f5d253ea1193d8929b13aca50494b88ee52224a4c56d21a124f6063942e926b06fc9f9493396de4e3a105cd850416368a498c033202d248e498880506a2248a498c80506a202c40ed809d1262088c437951f19a202644b045cb8a92172a494c0b11252088c473493183b236420a2c145208120164028da4924f10c48d54923a2a2240a402c805203220148a881db03b242644b48923065624e2491c80522a22602490c029002e220c088487f81f6220c43f491d89de41d2455c72322d5201640281db03b242644558da49227025c478490d8f7e0d5a396c72d26f9242e0ed81d72bcd23fe046890a915722ac47f88ed067a227247fc3310666224a455c8e712520cd444c4869823e01a23c8c1d720fd0d9e123802503b2005c1b3437d83ae0df2058c8ab10d21e4405884351163075c0ec8fc8915721a40eb81d91f9222aa457d4ff06a522ae05889e31b5a02c444480b110d21e4421389bc8c17182c87a8358912f0bbc2be87e8889f076413183290a6a00941e78897111a27044c288bb0172070404b80d5225a1d5c37f87e70802113c1de89dc912f07641318535004a0f3c227889690fb070443e489786520d1c44b887b110a217c438886f09d220548a19104912f225c04b81bd115626e44ba896309d21c74a3748ab8bda02e4a6980d512fa461c3ab4897914e22cc44f85ed01720ef40e093052209113e3918527002e13bc361884d09b2113c378480f884610a443d47918192180ca6c40b190d248cc386879101610c9ea0e9592816321a40eb80252ba221a491981d703b209d40d8870d0a1621a491981d703b209d405881b10e26477444b88ab036a1c440db870d09c6076c0ec832703ae143c451896110ee252409f81bd101e266425983ab20fe0864466480f83b607641938961132614e4014849f022e416c3b984e1101e426c4ce48ab8e1a429a44bc1d903ae21a413a923303621c3428584f910d2075c0ec92330e1a09d40d8850b09de005c293839110d2075c0ec8fc924661c3413a81b10a7252a444b850b286600a422b88af1ee2507468888ab11fd22be293853503b21794377825a9157149c43481d7239607647e492330e1a1c4413a81b5036214e4a5481db064e225c28584e30e2647740db80b10bce108425888af115610e474283bd129a21ec4b188a7022e06f409f8f95213522ae455887f129e26c40de8117116122be4b288af13a626d435d88e5877a465244bc70d0f2121a6486889711ca21a429a85270bca245a487c5350a4e17940ec951f1ee121a648e889711ca244c4348099121a243c2198cfc921f225ca8f8921123a243c3778721227d248644b88e5122f07647b8490f92423692486d51f112f249ca1988969217171ca0e4897912e1784a0e48fd8bc250cca0e489791fa249c44b48fd921223f4486490983b607641a3909891fb247447e890f12120ce40df89230e3a242c1ad87bf0ede244c8128883122d249636186f4921723f448781d705d60b7449294f912150df6180837c924f24841a88da4924323f448781db03b20ca484c890d0656242248cd58b28f924461408da091fb1c940e4836d121223f448682f312160a040ed8da08577569415d48fd83b607641a1909890c3055c43048e98c065042471c0190cd21c3ca75913c91bb170498548d58bda1fa2469c07f225d22fe30b861f0c7922f65a38b409173118c6d748b58a8a36ca39dc03b0e7522b6ad38d6a914b00ec06d873b8e760e1a1edc3db295a3a1c1e98e7487b73a0c74883db1ce1226e89790d291234e0c053404f8ac2013a445c0351f25220623984611e3d21ce237846d08ba3c8a0b3c1672149219e0df81bd148d21860ed81d90d9e0c9a40ac1bf037a21c2402d433289d1fa638e92ec8a4b1c9c93244a384a654621bec5a304390dee38886f486f31ca49e74377806a4a121b2c6c5068e42121a0c70f0de9) (ReplayFast.packedGroup 6 0x5c1b388e706fa24ac1a1834f12522264052809519dd0df640280250a6a0d541be871d0e3624fc3b689390bee249c2188353101e21841e8437d86aa239c05880b7100a0ca40ed81d929aa1edc7fe837d11320d4c6cd94ff084204ec0d689c31272138c284437d816220141a48929203624fc493893886cf073c1be893f100a0d34495835111320d9c497437d900a0d4447e41cf839e1e8c4448285039e10bc6d685f706fa18a43ca87af81a633423cac805004a005c12c892301490df63d78795039e076c0eb870b0e5e068c1be47af850a073c2fb8727085e55aa3cac1cf03ae19562d082188c170fe473c45278bee10bc89b43678e3a201419480b108520c3e04b9130856f19f435541cf861e0adc0e7890910c5073e0eb8219061e22341b382db100a0ca415b888f05f621c41ac87bb108a1edc29382090e3202c42f785770c160bd416d888f10ba02c40e7886d0cea07943bc8697000216ac318865526e90d9e18782b727da075c48c8862856f0c3c05881db20ee21b429382b703be368c1808862861f076c0eb8367061e1e544ad909305ea2424470479586ce0a140ed81d70f2a047484982d905ea1c2cac58791286e23623cac7af061e0d9c40283290162075c4a3895906fa070417583570f7a20b410c87950aee202a3d7c30f06ce242c4aa890b03ae453cac5907f118d0c3e18780b10a4e077c3d782b71b460bec46642b78a4e076c15b47af861e20143d78cd10132025c754834d11251ebe4028025002e547c1a580a6861f0d9c15a837d100a076c0eb8219042a15dc16d87950f5e0c3c6d080d105023a141a389608f5f15dc3d78cd101a2025c7428ea7117623fc44f47af900a009400b951f06a2029a3cac2852aba1eba187c30f100a076c6db8da119a20a8c6a4818d28650df61818b0f1b450d9e1be8366856f0adc6d043678e9e149c0ed907701620d9c21094b911b2077c4aa4367816202dc40283290f2a077c4a3895903820d9c2f788ff23ce519491a824d11d51e5605880b7100a0ca446488df03820d9c2f788ff23ce519491a824d1185149e0eb8d8486cf0ba416e88c6861f0a1418788050dd61b84193c42f1f150c3e2938285100a1bac187836728660c9ca0e889310ca025c67e842d12050c3e40283510dc21bb429390f1061e243c483430f900a0d3c0ad8815100a0d441874527884214e4293879510be53dc337485f900a1ca43768506901f1ca4915479588420a143ca87af93c6555c44447958bee2014375954a850b1ebc3ca8285101e1ebc14287a3134210944de480f938210944d347af8f2a22343d188888f2b0a144078877084e262a227d5811f064962142c0b10f2a113c142880506521ebc1a7834d068622dc449889d028a4fdc45947af81621e5405b844f050a17bc402832903b21ebc453897506a2535c91a8f6f11e9205605880b70bde201419481d9130222dca6b923506a2171c0468f7112051ebe0588795016e113c14285ef100a0ca43d7889f0e3a535c91a94d50f7e1fbc87e83e511451ebe05880b7089e17bc402832903b20d444be871d29ae48d4a6a85c7011a1efc7b887ef21fa0f944784795850a113c40280b110be21ec444834f06920d444be886f10ca088c0d094bf0d661aec1dd944911090c3e4878864850b113c44a88ed10f62224437830f10ca04fc42e815b016217bc402832903b6073c1a6881510e221ac49090fb0e3a44a41ae887f0a821efc3db876f0fde3ff47d8917d228245d42d8855d1f6a0a146a5430f827e02c44028329044645d43ca8ffd0f5e1edc18795290d7621c49fb888491db113c44a896912f200940ad8017014a06f405880b7122603543ab87591ffa1dac80d88ed11de088c4af48ed8c0e149c29a892913b2179448b88ed120640940e6935311f1276605888f104462582489c095122525e605880b7100a0ca438e92351b36244a4b4c805069a113c0ad88ff130224ac4908d4901f6220c4bc48ff816202dc2f78805065223fa484d58b0f2123fea6b88ff2469225648480b1089e225405b815b0bde20141948025002e02944b4834311de535c91a85c7012e0c9a4b4c44f112a0254012815b002e0294668489582b6201419480b1004a076400b8347068602944328871112a44a2227c44f1d562764484896893b33acc755844f1d5a201419489bd120625a44c0886113b235144d04ead9d56113c402834312d13aae7578ead11fa3aaa757ceaf1d67113c4444eaf9d5a113c05889bd120622dc11181bd012a45d48a391669d5b20141a7844f100a02c44be89bd06920d444b48903044652fc8ba83bb0f2a410c3d791fd13b125f64028329016225d41a4835112be23bc11194bf22ea0eec3ca90430f5e44744be4eab93c6113e3d1888d22a222ec0128017089e02948f28906889f1c8c3d19151100a0d3483786ef2866113c4d34ea9869e2012753c35110093a16058890f120e23bc2f787e89c3b260c0984e0d80ae4cca704c5990b1a14f26f3c0971fdd36fe0ab86cf243e11541914dbb8cca112424a4d9b812a44b26bbc15722c135d64eb81969a8f02242e182409a8b02e40e0809922b20ef437fc0d50dfe46143ab4d41838643fa296c71f0a590ac615891d89a6f379c1518dba9a63031c0164d2f8dda18fc9ce905c9a5b153c245863f0d4619ba695c48b249534a603f8d25807e))))) (q (q (q (ReplayFast.packedGroup 6 0x264a79aceb70efe3cd2218c4311d6d455e1db9155a26204c28a3c7090e22188a8a2cf192076349a19ac33515392a6e22a8d7c865b0cb419d8a9a9a430c940a78909064123463c888d087ab0fbc1ea83e71a41450e0ef9080a27f4bcc89e44e7993232342738ac6a2732d342748a78961f4cbc6d144b5803647ca223c4b52a3a14f2091c123088d22665878898a26f201467686f2a26b00f49a1513180ae047c1d2511d8e164b4a813d027137d43ee593833b14f116c61e983ff8b6201dc1ff87dd25f5429e2e0823e9c0b14f475491790249013e1b8804e9bf7170438a4d159c0a337c1f28dfa9a1f343ca364d0b9a16345277ad2ad0c493b360ec812b019e01040dc805b010a00b2763c7270c4a17cc8534d0b87ca3bd25efcecd1a160fdc763489991321db41778bde9c5f047c3454d939c5e364a87ac5650d1543aea86823ea1ab13fc24e41f583ea42da868c7210de5430e6d28cd10492364285bc5d70bba26147854ebb9d763692856d22525b9429e2fa8ced2559429639085dd13b9391647783eb07a633ea678c03b1a91110667884411c89426ea07930c85ab3aa416a509583924d62847cea9215142262c985870d3a261a838c08526f1412675482d8a08f07247ea9029204941162538714a083171429e503da04a0852817c0850485111e22384ae8d931b343648e0892432484811502ba6823fc2813c03d0269386e2a594251c3540962b48a7e91470c447e288a30b89406e31e950709354056af285e4a02309bc10a4fe98e261c343554fd78ace54727e6c7151d6b3f4475a4fc18b8a27827d3c70f1f4d3ede4e786a69f6316dc20f4d3587a634d27d7c6951b650c662e083189f4f171475446cf8d9e4e227cdc18d02693e560bd940f055e00440544f81a166081a18cc319047d3dfea83905a9efb087c7bdc2191edf370c1da4f318e421892795d38b21553c8e01180ca917b22f45aa4f21823e434ca07899d1e913c7e7a981fe9e37419453f4f17a5120a5a665c6db19953c460d893c70a5229fa786c5d70e42177436c8f0b9d521c52783c27704f201447674eff80a2081277ec0c5133a04c277dcfcd08693be638a86891d553bce79783b49ddb1c7ca924ed78bf2099c0588727139e1c52767d06504093b2e0de8a049d830b1c38a465d89d2197275ac6c90a793ace8c086850a79249e4938c7e9d5f0ed41dc842f21553ab60db81b1026d3aae68b90029b0327949f44ccd81d6416a665c6e70e2931366268d809993332466683dd19953aa634386830a793a9e0aa84de9d0b1c7c13380b10d3655f46764e138b7e1c526fbcd370769367634d86a10e2936567e292b09a9b4b1c13b4d4b8b7214f26a2c267016216e413789609a6f0e7421a4ce3862e32ae042930695ff1b64372871493c73c0413d49d993aa1bda4d3c9a70d2a1a4c7834101907e04024e0c6bf0a7926f64e786a8934f3b3c3478eca9343201439089c90de523de2b888f6931745e416695e50a792606aaa850092fb1c7c3794979836a06c40cc486b831205f40dc473b84264242005c47526961cec3e7800b10d525a603e89691e9d25d65b7843492d301f47d6818100aa266a4a0c1c31f3522fe2ee8721117e1b444a04291852214f24b0c9cf130d257e36e863c92b7107c21a40a58d1e11cc05291ee92b3454405547f98ff24a9a4aad3e51361251e39393850c552516a0780a89283419429e493fa5ba1ab42a989ce9273039401649358e3e24be4c286f0925717b487d4929855236da3b1c9830ec5249e1708c2e92472dec5af8b6305ca1db2490c6d9268124664f284d8922f1c2c3898628922705640dc490fa43e4a0244fc5b9113d242e4d98628921345e414b490793ca137a481c6c302b123fe7e3910b201123f625080db0c6649c441d424d99b637dc1268d9491f33674671824d1c2523d60a9814f005923c63558679052d23be67b8e7107b239ba476cf1b28e23a2c1e98e7891d704740dc479585f219fc38f921d1c2e1aac2c685990b4633b44c385fd0f29239e69b8d4c91c30c447e348df8e464512464c4052155192e078864b2565231e24292e8903700d41f5881a9187150c7be48bb8a96435245bc2a326cd203623f880d204e4d22459d34302ea06e2453c491248d228e1e783cd0b7e137244fc255277d22765fd834317d922665878aff0eda0b945814895837e0cbc8d7909e912706fc19c89451269223e0e19154838b0bec0e2488daa0e4db2444c9cf0d5522162dc8255047e351c885487f9956327a28bc5430a2d15862b0851c90f7034c1f5885690ef12dc60d48718762159c2d2486f8a461692436c54b218521ae3a68d1890cb14ac337486384264b62430d02b060a0d4a42fc02304851d1e3a38d1890bb004410145198fb61fd428c485b8ace0e923fdc4a110761fec91e483b89423f0240dc0d3154d20562a2803b071112e625c8ca2900714c429185e48fc710d41db47c78aaa17923cdc011253d0e0602683808f2b0be433f94f90d5e15a410181351eca3f0a32ec141077a0fec3f187e71012100438184ca82e7180c0b945098e42250225cc427196d10c63bf91d28703128406d84b910061f4c3fa927286fb18d42a385af0cba20ec7d0879b25450d9e06180c713390a1624490ba839f1a3c1c080a58f961f1c40b881b10b500960e7886b039e0a14402802503b2) (ReplayFast.packedGroup 6 0x56266accd51b9912ce6fc84b2a98f19044cc54bfa22a0074acc40699e5e37e40344dd38d32261a6e7cdcf0ff6374aa5dcfa51e5e12b425785711bf1049eac381ff0efe0804093951c853b0a746d054b381da0c92a58d3a3053152be4848fc501ca1262a46c42914653c964db84169a6b2b3c63a832f18b5330ea33835f2782330a190c6c906413046ab9845292d730643f48bf6909f213c4b58c10995310a46544d27ab7a291a608d5971e4a0fc4693432d865a34d4a468c10a3e3118423b8d569e7308c4754494d929a2b3a75cc35723e21eda718c54d0b1a25820eacf391c623cb40ea8eb88c474aac31154ad85820c4c0dc4dbd9be60a846de537b8bb64deaa54cdf3294711846f54ef788e6118477b4dcb9b96239aa50c6dd0da23c2aa4bc6031afd52361fa94a29b3706cc6cd54898e6a42aaa38c18b02fe06e2a37c15509c151b64b993fc92431b94490437d9cc23a5471f8e2b06fa3a4aa2fc18702f606e2a2ed5d70efd516ea2494559bca1db27d3c7131f4d5006a008d48901b358472d8e6b101a38da6bdc67f0d4d332694a831b04b531366648c4d07ca0fdc6bd54539c260f2aa28d3470a6256d2a27d10b1f8d51369d18abea89324a46d1543f9c260f42a19cda91b5e49546d0460ba86633dc3058e74a86750cc1f983f51a0950ce74e83f71a0150be2ea8cdca84f3dc41888eba8b7f16ec2df90132b1d1aa638f86a8a84b3fa499054238dd6488aa10d5bf093950769f2863c9c2716ec70953358dd6430a976c5af1b213c3e2298d7c9cbb091c99a4811a82220426b2cd651d020aac72e4d23a5da00ec01c8cc69823348c1f18f0e946b28d42148423145928d651a8425182150565968b37084e27fa494c9291a9150061558db6a7fb3084a958a32a7f71b54a6253f7aa4a3b3a9f9c6690d594fb64b1899923a14fa6072945aa7b3106420b9201036206dc9ca53cfa5460a629d8c5c10b7a36729d3d58f29490e267ee838912e725cc6a446138e3e405435344478c26111a745d3671a8d345668a93a71d1634129d3c3f107ae33ea745c3d91d1504e609c86aca73b1c7c37a538f9b4e0f7c6d5538b8e3e22229c4d5d126b14e0e4b18c1e9023204438a537b8bc647429bcd05b1af94dd638c87aa847b08f47b85233846248ca9b6c08904c14d9e90085d48cb72944641842719390e266d383891b6e196c6d053639a9211dc6db5359a58a55cc9404ae795ce15f45d45345883a4ce638987110c9a26da99acd471ee121be295886ea667112448c532f9ea210d2992d32529c1474638f91d0a64b11cc2378e74917322e46a448adab4e22b423b8e9ea61b2bfc86149b9937252926f2cde51caa1a3c72c5305936e107297dc99904f54bb667b80371ac54b6601c8cd0a3c347844d552d3959215f456550158aa61b7480a52bf901a368292ccc91165e15f46474e218a3e54fa2d8ce4f1c9238847258e290b623932919c1fb0a7943f62be8a54956f15f455b50ef8efe15cc499507da59e430a54dc45b15351d861ca87609cf739ec746ce8d07be341a39fc8130e7e4962788c6830d0e27149124d9b835e0652684c33b1b35229608e940086fb0a841be446988d222924e6c0251a1124061fb890087ab070c4e6432d88420f52169c32d05a51f462b787d0865b0cdc1964dbb84da3c424aac61512a9203601d880c9a5f120c6974b3189e636ea540d2331661276e2908a80916322c44ed49538a62254a4d1c0251345263e012898e99c7109c87e46c784aa338a255c0570955019e3638066a0831334240852107a2008c29184569dd317742eb8ee7804a14f2553c035154d24062d7890080eb074c03a4ee58e3243ba4e1c33b13853b8eaf191d28cd70ccc3354e45838653724dcc5b3296523be0ed89b887d339144778e8307be33f21e9c3d307d23b8a1e9cee507a63ba2148c02d029f053c1484ed99dce3b621ffcda91b5636146d683ff1b213c6601290409b8f0a846e342d5900a267c8d442d185aa075c1684d3587aa3cb469e83df1e310f561ea8d349cf339e483e82eb230e2ce283ecb1f05da31aa73ccb05230e2fca1f5c3eb1a0a41f467e43eb87d639c41fb8e9287d70fc41f58e789dcf3b9c1f383ed1db54a9e00d8202a547097c1888264920f138468d8906a3e332648f88c54a53f0d1c7e3892ca513327c60382eb18cd17367d485cc85770a0409f82ba9dcf3ba476a83f31dcd49cea8384b09de30d1c1224291900a0a441924ed99de23b641f48ee6a4cb176449f522f823e111a559cab3245e2fec1998c4aa45f4c9419c8bec95672af49928ab2a45b19b44c94291846a0a44191522b8a62170487a8714a083264c8204949929208628a2c085048940ee9ca825e9a6b451481d8d34a43b0b7456d521b8cfa385a4cbc5dd0e42265c4c2918083eb1c840eb81f49d673acc38a4b478e4e2d1a909c721216e18a28fed3a3052547de4e794eca3cb1c8437b51df8bf2525a8eec9cf227947464e78fb70da21c528e7c2ed230e2e328e0c087079946e67a98202a35f165429e51ab862a4ca28d3cb7703be2d728d2c59d128d271e7e889c6a33b06fc1af51958c7a49228c3c2e905de1db28c2c6c521a145fe38886f69f831c3c7e04bab974a2ed425b8baaa2fb19044c951778a9252bc2e7516b80220e928b3cea90ae94566a0a9158a2c341941005159a7b6)) (q (ReplayFast.packedGroup 6 0x3bb4037c6ad1f4604d2007c92b0d5e10dc11d83b9076a10842168393207e4d548148ead039642e447590ab1c1a044ca3e8d7f118223145708aed13f22b8c5728add15d209ec38e81c10bda02e498f867715b21fac3f887e70fda20043cc87c10ebe1dcc4178707094a09ac88280d500de0c2475f85ab0c6e131406e804b0126003c35e492b8d5e08ec21983b88d5f15dc21b823b207e1abc394859d0b1a42e447994371d7a082c5708add15da27e4572921d25dd1abe11d903f086e40a475681cb217223ac08d950104162bbc5708add05ca368a335ca1117262a145ca8b9116ca2dfc0de866a886f3bb411d872912561abc35684371c6215544ac8025139e16e499a4e31886e08ec776892b0d5a154c1dc895908664b3c99a492b84763bb421b802512b254b487d86ef218510de11d8eed0e5210dc35686af0cf604d485c943722623e8c1da44379dda08ec394858d297204d4a9690b9286e3af421083ad0e9e082c718819126de3dc42ea8cdd086e29cc59689ff12562c7a8e7d1b5013602644f851b59586025452651098dde41d2776c23b207e3bb281bc55107213ebe39186ef0a0d333683291b8895312a46664eeda0523ab40e588eb298d344e0c780aa9627047c75984470e2655b46894b119e2a4422168c041268508ee7d7874f05a240dc9c2823b1dda368c5898b2705ba2c2a584cb1116460b745844e319e8238c475d4faf85a208ec6d18faf16a94426a6f83b49f6301044df4e319d5a25a409a49c78926271a6e9c1c9137d271e2478fba925702e468442d185a2271c6e9892b1d5a08ec884802521f62bac86186eb236a3fa471883ab1f6146d63758fe9083616dc7185109804a15347568135007a4e3405581c3204e3c04a998e298756107a495cdd3138e0b4409a823b1c521d3c01290fb1256070c08481371fb626ea495d3150aee24aa87dc54d0b72273c38f86ab0da24d046764e299ba6271c09a8ead205202ac0e18941021604dc4a1811b10b650c26e9cdd3047624846e98135047602ac0c68f4115d5374e168859905a2271c0ec823b1b9e374c6a385c32396180c2b489609ba704d411d89c71d5a25a46e78dd307520eb420c4dd399ba2cd26e7d3151b7310d46d6492b95d62d4c53c8b2721f624ac59d4d4583b2374a4e3c59d05a1160e012872720ee19fc35593010c82271a168c2d1274e0b4430e8615004a160c2c492128b0714ec168861d026a08ec2c18d45015636e26a2c10b1179160e01282d10c2a047c7eb899685a30b4411d858312433dc457545839a8a3d9405542d19d5a40a40ec82d110de160c803902313624b1c13d8565124247cc82a905d00460a5a2c1c2d10a7604d4756823b12d235147b28e2922122bac1d5958f03b2218445e9093021a04142c181f91b9e00b2884c23b05a23eb66d68e5daade2cd2714c11d23a60eac88493151b590b460ec85890b2a351408e8e290b72186c30a853d22f20b42714cd45026a3ab44b4853b1c520eb421785d5265e368a714cf650476245c5758861215136e644c8cf31c9e034c5024d458a76531a4b4c1d9007a01f44c18fac92030eac4ad4583a6ca445211dc23b161d0bb68c391cf16c508ee09a820b0ad23af409b81c312d2004400e82ed0b3208ec480856903ae367c2c18d450a3508ee10582ed047624060eb879490c33aeca138352847736e4105856905da166475e8137038625a400e801103ae04d46cf88610476160e7f485fd0cc6044211dcd9f0ad23af409b81c303ae146c2c1823b1b462d7c1718b62847708ec7ad48618416367c6dc856905da25a475e8599026e070c90481d71d763dc4137823b86a608ec4b042ed841615a475e8137038625a49048059003636e4176958f0b4a401ca72854f2a0a07e48e982411ee22eac22d8b6b239e3d6c7148e5719e6218472442ed841615a475e8137038625a4904801b03ae36e42ca82ed0c2a17e42f9899328ea08041688641051e3dc45b583531eb50bb6105856903ae36e4176861b216e531a176c607041615a475e8137038625a490481d71b7254140fc8e5d16d60bb48e78e2919e6395c480951d1c910bb65b5820b0ad225a48da8ebd026e070c9048d4705da0eb468a8b9685db53cc66e82ed173539766d18e5d24260eb499755059b72531aa79c5d51ebe2e5aa63c8991b4525a610581d72a0244544b490770b3253cca638fe8a9e719fc2b481d7130d3d6e7ad8da492d3082c88a85691d7a04dc0e194f3200e53944b48b6f01563dc4a1883ab2a3d25a6105856929e616942a794e51b72401c88a95011d7a04dc0e181b103ae04d44b495052a3e0eac8e98bab1b9e2672a8fc3eb172d54166d18ebb1b4e36dc349847306a6461c11c899d18f153ce10591152a0215a475e81370362075c2ca85f92a0a53cca8ec3ad242554162fc856903ae186c4e6898b0d0642a2a7dccdd172d53ce10585691d7a04dc0d88135222a17e413c89692a02075c6dc8da3242610bc2ea932f99ba39e26e7c089265d36e658781c9026e046c7ea9501041536266c48dcf1b7147ae31e91eaa07340e472754eba68214f2a72c5512121538604d809913d109f630180c904f945b68b6853c8a3715a428d54df8e2a345c34554dd803605647a954db806a0182a6cc54f0b49517670485bd0b823e3a6ebd45d076d335666a8dd6a9ab1dfc1d854d18636) (q (ReplayFast.packedGroup 6 0x3a3614790989b7b37746de8e8d054202946e4437b8e1a0deaa4cca79140a2d4c57d937516a9287e5298a432252287aa46c70d0ae90d063858340a90b26ec09841a383460c0aa3ed48525cd51ee8328c1e88134c6c2045475a26250c682281309e67564422f847307be3cca4b5cbf712d60704517502da93e2a942f7902ca82b52a422f84731c1d43169a4854b218941160c28179037140b69b2941506720ccc6244dc79d6e371c7d24881877240b41d844cfaa72133c8228880a82b2b4455d81c128c94d9652289f1065e290299acac3191e31846488c510e32225296ed41525b94cbe22f8f04a5bb29cc58f9499166d49ce9a09022a31307048c4494d929a135a932c76d154228bc5dc8c1926ea300a919c8050bc648764c286f4863b06e418e94b0a4272b4455d89f110fa2b32090c12105b148265508c0309d2305285ac6c3216a1e2426c812102aa24f496652078526545414a93a3081e4f926f9c01d256d2206a83905e90e721cc4404c1d983a301a4a6c46d08de37ca273c94d09cd45de0e19176a0f3050c7d283029e7b047c2588f278e1641e2440c8811e4e117c79e51a1954613ac60351898bde5192306c57d0c192b4e27384e509d62b4a8becc7506722b3a1cfc3b9073e0ed260ec4e518390e7e1cf8434a2f730c414b81190261371e6e38a3ea2ef067482792fe9b8f46847e344d79b8e3782077c0ef09ad363e70c820d1b1d45b62778452a1f719943688d17183d385624d8fc51b95371e6e38e14a0f31c3c3898eb29eef16dcaa74f11a7460a5a6fdc57d1831355668b853c98f327146034b15a3da1af42148cb7096e32fa576d5950a020cb2481c9031bbd2716a468c209207381c1558d5485db0bb490347ed830225123b9c18902fa0aba2e7c7730b9d1c5e10090650d8a08040ff8f1f20ca006c00e89028d572c04536832f1605167e576871681bb03742cf8c79004a49943f6459f92b2037663c8727004a161c2cf80dd0c2a17644e28b150c7a1aaa06ec0dd18f1167e63c859f001d31e66fd8f77043a42547888da2988731e457482eb05ba310a802c03500964a1263ccae9185a0b8463c4fdf885e3f7a7ebc01b260d3c4678888989f533bb45cb4f11804a3c4482a4f779bf62562795ca17012e2a3a776ca51012a2b1a76dc42f20093b66493876d17f60b945f24be3a53a3d22574c76d17ee0b945f146afa2f61abc5744dfb9bf618743f64ed5878a1402769c9850de5311670681b9010200b2493c92705ba0bac6224ebf838602848134e318e4224aa702c98300b537ee84a82151a4e531c01290550d0615944e289169b133aa482a4d27842a003a5c9c9c921092bb605180a10ec52ba68bd916c94cf2d945cd82eb1709298ea078f4e93b3039499449c7802a3dfa4acc21d001d24ae01289d8918b27547dd48c1932618a2204c409037121dea708a73012a27fa06ec59f01b912ce25988349003063c89747ed842a03723f5cdfb26311e662d791888ee73ea41c24707810606e22e5c6c506a516ae5418097141d112e2258f768b07383495544b39f52172a089c1131669037625980dd001e0ee41da842f0efe3cbc2fc8ead22563caa259c0dd244a415484a92dd11320374a3d8627086604d491292dd001e160c45e810b166a0ed425988d3225e49846f495891e2a332a2c1c0dd28f6189c1da84331d5a489409a9029001e40d44a080e70b063d242598b348b07489481a94c9090a122c7dd44b39ebe497412f42d78cca19b429e426ba81e029a06ec0dd08661cb406e41bb958631841978c50824b3f5c29e89e124e5037600781351d5a03742b481bb0b26160c09282010c3243a46a284b2837703742b48ebd026e070c7568135001e06ec7e19115040a165487482310bf2009416b908f0e4245e20ddc0dd0ad2003c09a810d020a42540dd88990612080c3bf8ebd026e070c13580250b2a0ec430c86211c0a39e4930825f0b8633720ddc135037609ae249848f075a53047dd41bb8b2a04d4082810d08b603742b48ebd026e070c0128607001e091c0dd83090efe080c1d8801b0c3218841358e05014e1a0c2d3825f20f23d7c72b91771c9106ee0078135021a03742b485ab1d7a04dc0e181bb212a3ab40128f2f2a0208041d892df003617e4874912b0c42088491583cf014e14f47af82650c7a319c19489671d711af652f8a63096e299a184c5f923c10b5e012923321d103762ce813504160b5c06e83a9075a245ca609199138e22f216bc13504164254012800f061222642ca858920aa424c16b8683132614f438780e5117a4f3c08686378c6e029a06ec13504163ab48148025001e1c844e480dd0c320eac38a86bd117a116c08681050e0e0474849805b265223bc90c4707a1ea24243218d888d7b1c844a092b1230234ac07386f1090a56d47a48f5f1669037609a80dd16691abe11a853c824b164c0128b470e4e53f448b86291b3e04948be86aa89671c9c01288fb0d56549458a84b3040118de03f82370b8917366938c668b57009409394bb088a546c29e823121d113162a485cd070d12ce118851a81bb0374686818f1db112968e984b2886f17e454040dd81ba234c68643d396aa2c9c1758b0a86133d9444c426b8b1200942ca8d9f1c0a3f34a5f423b8eda21dc60b4113ab76281206ec3d31db63b4c76a40939f463792007c00f0d5e) (ReplayFast.packedGroup 6 0x176c0128389068e084c2c88c1f1b861b140a7853304b608cc1d8802529320e840168043021a04b40958e050a0233240ab8415037138166bb93ae99931b8c28091792ae514ce00f821307120d1c012854d086a0eac2c885331123095c82881ad0366054c44845338bb60d1c60f8dc30a66332420386e905ae442c9d74dc39d520a3c9d6905c99930d1c12d82330d8a053c2998713081e4664473c067008638140164067868e096c11991cb025a04ac49e81b9133a33240334533868e096c1198c1f0a661b8c6bb92c5083e36c40638dc315a514ce11991790d5e4e240da841e87134e3c01285db003e54cc35189d31c120e2412c939d0f2a4a7434e86a30526239c32684851e910e2600f938f2a660e24351868d26ea1bbc99283e70a6539ee96c90c491cf1a8c34682931566239a1c4c01f004a4e3ca998795003e10d401285db271e54cc4e986a30d1a0e243779013080e4c948b885339b4e4b6429943898d461a3412d940523964fb494a91450046020414987e11e8a372ca3b83891cf64b8c32fc65f1b4d54ce2a6900720464c8443783030aca229457f8023253a4a548e5952b886a526632d8daca80b367c1379012a7db571c940538fa6ea1bbc375825504b2007c1098209048e3f746688d91271e369c03883ab103636b29d7cad31b614e3e6d38cd11fba4b646d88e2507ea4a129bacab31b494b765698e90a5171f040a851a184b610d41d591cb25024a549ca91898102107a801d07f057e25ca7b7d28b2a2a09cc8fe4f33a342305a791c95d04e93c860f7802c803f532c00f4ef7900a2674316808504b53aae3b68bbb154630846039375146500a6a4c8b34803f007c4ed80289647028c70e49db8dd241d2014c0292212007a454ca7d012e2822062cef7115100a600f8029018a276c10c907f0b8e0b6c1dc84211d5651dc9d78a0195ee2804591918916853aae0e5812b281e454489749db9d56007c0e583b9076a10b44ed8131023a12ac89e830293b7007c1dc842d076a00a475580c50b8e0b6c095825b20fe08842dc925d29263c8485e8cd1271e276a790cc11264a140c26794149d57031410c4dc79f864d0c7918110899f541c26749dba5ba2cdc2f78af492273ccca518e7a89fb04ac01e94e104d5031601480c50efe0ed2062cf6f005313f4790891304ae09d40628277100a4ab478a80291b8e0c0a489c8051e42276c27e801f0396096c1da8eab0606047448981309d571ca495686a7298a09ec33e8eaa9df3400c13d4913845e08b42f18723122641d49f682710dae3be41814f21900a007ca0290b31e415016402801f04b609b4116822f03964c0ea028913839604ac067915111be244a790c1cb2606538494e8f20a80b010c70e44fd8432007c39185db0bc620140f881ef246613f4a02825b253a072c7909302a80b20141379404aa4f3f144b94a1f943e27baa90c7291f6d547e0cd904f22894c0e98183b8aa3b2dbc9628f50a80b0ed41dc872326064c9c75953839b4a36841508db6a2571cd432d4dc3933a5472608caf716462d0c8f38a00919b23341814a9b818e081a00fc01f0771019e2f1825503b23044a2b401f886a501400f81d9076a0e7c771925d073a0e84205938300ce08644a6d07f1179019e00f81d92706307c12b825512be370c895822f2a3e010c35589ab00ce14044a68a9b09ce2acc6f0551f81ea007c0ec8c1f12be4e0c12b825505b644ac117812d0256267c06781b902b2547c10481ed0526253427184d1282a4cd46de8c16929b54844a6823aaa4345c4646551f91ee57b49928c1722fa3692a02c3b9003e076421a83b5073e3b8c1d08c1f086a102ca02951dabb6406aa02c1d9025a04aca02899caa0b028405186aaa83b0afc945429f853e3682355c1c3133e387200fc01f283a1aaaa70c0a30142070c70e81030df550760518259100a0ee41da839f086a10349c183a113ae547410c8303038623aa499d0ef12661e82816c6dd1d1b507433746abaa0a007c12c951d043241fc1dc83b50bb625d4a4984210bc620142e382db073e261460f938306060474a708ea905b23a34a5086e31f8e1aac24a8873205954761da83b912ea370e6e1877e95a72b4c2735505aa0a007aa8dcdc30431541612c8da4a9fb44bc09694f58256503aa79cbf718920ccc55d54bf8e3a2252a4ecea90345296620c8417018e51e232dca590cb5239e4738e6b1ac2197c72d5457983e261432650f989fe16121f3c3e721f23a421f3d49d19ee0f9c67e47438e86334a17bc20705ee080a77ec1b503620652771c3b9081a0ed2598d1711669263ea5f83b891a309dc4c782750e261c444ae80e528ad233677188bc8f23257413c402984ea06c40db80c11df9007e2ed85e304b61bac3728351003e53cc01482190f22499c1da479192ea0ee2014c303227a258c7db867d002e00a4468905b022235f200fc25b06a20d1c37286ef0db21bac2ed85e3093a125407394f3003e08640eb9065183e2cc4a838445025a537478a401f860653b4a7a8fb70cf6007c3c888cd1f2e45c2a79c25b07721b9436c85db0bc625d4a70c0251d5252fea5f83b4863b0b04161831d0e29363e33a80269b0f363c1508d87041a3722981c42d260532a63c08fc5092d2996698841e94b332a452c842314c934c60618d30a97f5794a498714a93f2fcc55c8333188d)))) (q (q (ReplayFast.packedGroup 6 0x300c0138c149ccf2dbc2168255045a4dd2721c0d31a0129961d391d288d73a5c6b5846b1d3d07de721810b03ed238e01283a703fb299421a41f783fa07dc34e82f91c86041400f848925ee00942aa858d28ae238c1e08347052507de00f92f71c8607f41d6952303ee00942aa932113570ea44d5456d86ce106a0fec02503fa4ab49bd41fd803e010472181f709124bdc012830303fa0afc83f856d2a4642d472e8b3522723a422b6d07f0ad9375e7c68d028adb171c44184fd886a472c01441fd803e15540958e43025a12240fb802503fa13f42ed8e5e89fb0edc02c8dd70efe4ad44ce41fd803e155472181f725ee00941d381fd0346397c38587130b6e41bc21a8367083d07f60fb8e4306060b1c096802509fa007c24485551106515c21a856d03fa0d9c57f8ef69c8742ec00f4397a046401c43785650532068a0fbc1f70426007c02083ad25ee00942aa8391050a16441d482f50256548c1cb834723aa515c38989aba93210ee1b3841c872f04140128e6724660a4c7ae899d127a526218dc1ef135507de104801f008215541c8828503ee04b408282f50216086422d80250db21b941a3888320ca3dbc60f94570c5e1c4c747805929ba0edc25f843507fa0e5c18d8e9b1d02128421d43979d3239fc72180df072d0c6e34788550fea50ca0fbc219003e01042aa839111060bd4082812d25ee0dec14280251cfa07dc7338e8f05260c6c7a941f7804a15cc0f881f7076e3efc4ce843501861f824adc3a712b53a3e4d582069cfb04b401284fd04b5389e7138e7d1c7e1fec7474e678682515a232ce951d2211947474e659cce1a3c7354e5fa93a0c0a702d2b30a564ada6eec97318f10c5616183150e293716698841c9b8708bc7914dbf8ade468a664ca812ba63be2489c97312261db462cc68f1b6d244e73b8d6d1d4621b47214891867e0a5242cc08518890a4612d829108324f640a78d30888f1b5c1efcf0b06050a8636e90fa84eb08641814233892a08cc22c41bba926499c9938f0a80cf37141508e0e803f019c8a8806713b63324930929d04b2095c00f806707be0094a8987230bb6153462c869d0b1a274c9ce8891289613bc13a8da51e9251dc38a93650376181421689131b5909d6704862f0b1a1a342bb8b6f04ea111c7918da7005e43146db444785b64adca5a92471b9509d642c8f2304ea00f40d881b71afa143c22983ab088d216647988589b3f1b0c9a04cc980ce442400f8067004a31644e9858d0d3a1c8c2ed87152872019c391937d003e316434e80670e4600944e986a304b61c541168271045e4e74282930298b3019c00f83df2046153499090750aca57b21efc06713b6007c033951307be095c12c8591100a4a742a6898504261c8c2bb82db0dea512c277924703960bd4a1b91192062434c287827528d2414490389e192e635f4a5a491388522b4462e832f18ed0f7e0339513003e15342c88025130a168c109820900ce1c8c2ed85770b8e0b6c0e5906f1106276c17a943711be4df427186ef25ce0eac4aa8913029e45b4a0a8cd11b4e36ac6c283df2441244e12d80251226010c88c81311c3a51a408c822f1afa0a4c4b9926492ab27848cc491381ea4ba448994152669244e48994b51bba2a94a79832b26ca4bbc62c4941873a196a473c47329451aae94093d8864b0a4c32483248a67397c73284c11cc5103e6c292211b4d0e26368902a80cf532c0334291900a4a040448290846750d424e40678bb6007c012806706a20e243629205233e027412b8233081e1aac809814b240a1634704828f0c0a50148d481090a651aae2a6902326421594af6904f025a0672207c38900ce009400f82130d8a0d44902823304ae052c04e919f0bb6164460f8645038646a4084951f0a662554af64389881e019c1a88025003e1aac35189d3273a0e2405080a30312063c70e438980ce0d4400f8025081e1aac4e986a3273a13fc35290a30b1a1a74123825b26460e241d888e712824a547ee83e900d636b4646865b28ee369c1ce92e9103656424a0c3b100ce0d4412d91cb2bda09c40e1947491cf1dfc02c826f27ed0e260338351003e009420786ab13a61a8c9ce825b2646176c21a83ab1ea24a548a2801b222a0e22355c0250a9a401c81193210ace0ec421a88e72396096c94a93ed2311103e03389410146028400f85db004a164420782130762070c29991310d5642f40988053116525062e3801f0bb6019c2c8840f042615dc1a8825b27da0ec46649295228a006c0408d9f12820e926cfc41b038646a4095939499930ec41a8825b27da0b6c8e581c3226204c40848103150225742f39045065a319c52881c129223272207c213004a10d420788e78142028c299c6ab130624f2207c213086a472c1a8825b228a0e260e191a902564682033c3890a66007c66480250bb622441a386c50d46404c2a6858d029e1a7412d840f045a08cc1d8877f0c0a10549d283a1005a019c0214891868e2242207c3890d8a007c6649013086a180c2078407075600941a3854d0b1a053c34e86a30a6650ac6cf886911cd367e01287951b3d3326299801f2046159c1d885330712007c2a69321068e1b1481193411eba1594af69007086a332412b912f20624142664c34704b60c0c0d190a1023a24f44778043021a36fc9d7453387120d1c448801f0a9a) (q (ReplayFast.packedGroup 6 0x2ba42f1837b0b3e04240818be304ae1bec4684be3821200940e1825b045e26fa2cfc0250b3d2ba6574837b1eb61db46f28215038640a47b29024854f374470382a71bbd2ba61bd85e31eb6159456bd1511615293e56b84e919810dee1bd8a4f2b451596587909104150dee1bd81f715d23d6c3b68de50a9a1694848856520a92ba61bd88991c7d21c643883b8907b4a2463e8bc7148e10a4948437b86f607dc7ad437b8b8e2ba40fb837b1b163aaa1bdc83d15d207dc09a8ead0b8e087c10a837b1eb63aaa1bdc59b021a04140128e6713462dbc13c8843086a42ac1bd92f707610a961528d86907b178c2ed8ae903ee04d45f18fc3043e08542c8883d040e096c116826f23f631e47998e6b068208ec8cc83ab1d2139ae01286e31d6608ea733c22f1e41053e14b814f052939961da83b9085a0e92267c485099d2ba6391901d15d11a4e3498db695d32ba471fc1f71b452ba60fb8f5b20ea1b5c0fb872315d21db49398de495d341d4277888303ee3d8c09a935515d242ec97494149b1707b410a42a59b1635c41528e6a9b170a9c1548d609b0f391c72c82ab1abd293ea6581f6895b361c6c543a3874612b2260c4c1149d38060de8429012e403a47fc8ff093135768f88c939c1e118c6ae4a698b6a038469089cd85865792481c4b71925203e216880e83ef0a440138025003e15542ed86ef139e07dcaa28397875a44f20fbc2910dde0d1c01381f7004a007c2aa839718f225cc7e38499072200543ca8292872f007c01385db0e3e0e5c6d642918522009c2ed871f0dea48cc29580251c125312235c4170cb50e5e0128555072d0a4623580272972007c01280270bb61c7c2aa846b0522250c01f84ff1f6e552405383a900f23802148c25b0dae009c38f85db08d6007c012855512060e3427987c31f6e4b141d48dad0cb61cd414880c70831240e12d801f0aaa009c2ed846b03ee0e440098903075236b463c8e67268e369499188b922f9240e01291dc89fb196c481446b803e009c2aa80250bb61c7c1cbc3ad1f6d009e4e6846b060607dc01384fd04aa009400f85550bb61b941a386ef0db23aa424c8f0b1f8e4c8472f906527aa43bc1db402789fa11ac00f85550722009c00a8347072d27362358303023a07dc09881cb038613f412a801f12ea0eb401385c7068e1bbc24c8fc7139924c671f8e2b1ad23a547308307126113f623581f7003e155427e8a6926420ea4aad91191acb1074a4c4a6988d60c0c08e84fd14d207dc611845289fb29a423581f7003e171c1d6907f223240c418188eb0386072c27e4a6988d607dc00f94e5004e0c0c15f8dcb023a53945348257007e308c85e8c79253a4984aa48dad086a238c5b7947894d3372c3b690f9110640c4732905d156511ae23582f503ee007c6b28a690dca0d1c37785b7004a15548ff906f04320eb42c889551cfa12648af8e8192e639fe63c8dac9cfb15541c8801505262c564b9823a94d329a400f8d6508d607dc16d85b7004a15542e3821923fe164488c90312ab6255429e8b1512864f7c9314b15843215dc12d85d5258a10749ef85e71b5a1af458a8c9d18ce0704a484e67a232380620c94989acb29a423581f7003e47fc88c84192ab65262534c01f08d61f661d6821888d711ac10981f7004a007c2aa802720621f642db88830dca1bbc36c849920ca457c29e89730c863f84a838c7928a6101c6d647d985ea084c013801f071a11ac12a825903ee00944dd8c2314d21f64a954a69804a0e344dd8c23217a40c488c85c7074e25d421a841f28264864a9889cd92e63aaa235c21305ea07dc012801f0aaa11ac4a1825722325384aa48a690fb20edca8d85732156210c4e64a69aa92498494e803f1286220c21a88e316de504a235c21305ea07dc00f855504b611ac962802709e635dc9409119206207c49ef89cc8fb3084c17a87352a3629a2235c25b0b7207dc7a2821305ea009400f85550b8e009c87c8883223240c423583b72ac25224a8d446b84120e9c21a83fd08d6107ca0980451d5636cc6b2855d073249f43ec4a598e6a1dfc52c4cad9a6226dc20d4aa5a72e065a534c41708320144a094a5b94b610a42128cac94b729a42118a5a8b0b118c23b8f0488d7268c9ef951c88a741fc7d6402783ee009c552811d18461614229907f08d6171c1a8802888d7007c4a1855504b616e44664453803e15541c8811d184600540098011128623dc10182bf28f214ac85089732bda416c2358453182d16160fb8aa5023a308c013858520fe472c6e7458583ee007c2aa8391023a308c008894311ee0afc4b98c790b0a09544ba8dac8b0b096c13795ed0b0a059c5514aa5804e0c0a16ac1cb21a5009e00f81f705aa009a3ffd11904f10b562aa83911286004c008835120620b52235c351013a4a52013c01f03ee0bd42aa83910432005400885c7004e504c103852b214215c414b905b2bda2bfc6e5907524ca114e799846a804f15541c88219002a004c4a181f1004e114c12d826d045a09bc1498dcb004a261460f83b70ffe455c85581cb2302196c79986e31d211ffe20d8fe50ffe558c11d445384aa1b941a386ef16de141c149865b276e3ccc70040278aaa0e4400a8013128640c473392cd086a4eac83a81cb09c61bbc869825b1b4a114c116826f154a0a4caf68dcb0ce21db445c8c0d17d6) (ReplayFast.packedGroup 6 0xed26f0ceaf04310a4614885e100cd377e52f84251945376e0e18e1c9b8b1c542ba89e4946344644464a2d9c863a42466cdcb200241fc466498b9316423a148ca2d0bc21cac1484a2d804a176c2f1938a944f216c1d84a1d943a28c451393c5145936f66e8820f1c0536ee2d186ac9b33199436886dd28f5361e7e190a9282535e62eb88be8703118c1c04d779e4e4f5258cc72328951c2601292fa8d0b1c2458c44f5818e46f21d1c6850745112e27a844a9a970d0c76e4b47836a36ea297c52f168d1c1e2de87069273076c49c48a383b2352a189c3131145079e15181e6920f27944834cdf837a43723ebc3710fad335e3898fc097ff16f49154be38e4242da45fc1d7117d262e0ed898a916700f44594b198e2246aa556c71f226d278e8528626897312e452f49d78a9a269e2c8853c80b70eac02d494d8b220ecc2b9821892670e846e249259766285c2138b9e922709ec6a681b520b923fe4eb819a86630cf416983311559043e08781070059216614b94b3052915b60b38479154113f64d88fdb1201139e01289b11201135e2748a8e895b2c6458f8b2d166e21f44ff440d812e28520e7c54308e6073a12bc5b927c6457210dc21b1429094610983b884372e745c38ba7290e21f2070cbe3172d019e8b18066819302ac2568dbd043629cc43b833d19ad019e12b8067274e139c0648e211006009407082510e46220c49284fd1f8641a483c8e6484a3019c12b80c909ce4e9c0708303025a00941288cc1259e15541da83b9086a0e84a20840d11d602144ce823a84a3095c273802504a2155402090bb0bca3c0408285b711c615b4a4c425180ce095c06484e7274e02ac0708303025a200c01283b5077210d41d09441081a23ac128934300262eac86188bd260e41fc9d4938284a326740a992ff2705086e6de8ae281c33d6ca2a4067aae2019c12b84e701923884401802501c21c8c441892509fa41a42e38883282a0942070c25700ce139c06480ab1006171c10d82f501c242ec1288b6b264a430c37186d7259e153457440e184ae200c273821b05ea30c403380c90156135c124854d294a4b3c07083351b49135e2aa92cf1261092610c8105021a04ac0968025076a42cc1dc951b133a10d442c8b6e8437019c63c876d04ae139c06480ab1006009410d8c3120523ab482e8335134e15344d88fdb12024b3c12489231d91086e03382570192171c756821b1d55019eab8820904ae139c06480ab1c42200c0128f5b05ea30c426b8723110641d4a1b892509fa54e4973806711fe36f2033c0ab1226019c6ed8cd7239e239c9974067a18e019c22f94a8922750545c844d784ae200c27380c91eb60bd4618812b025a388447f821909ae155402090e5217612242f28f01259e0d0408295430b6e038425888e329ba24cc1db48ff81561534a5292cf01c2430c6d28cd105a616aca3544d784ae200c27382f5186204ac09680c91c42009410c83b9076a42cc21a951b073a180c7718b6f0d1606e4af6808509ae26749838d7715a513f62aa90e52439139e8b1825709ce4e9c27e876d1bca23fc0648303023a308c66092cf1b66155458594771bf513f68b184e7054a23fc181811d18460a946e582bf04ae4e9c27e94411299139e09a82fb1e9a446481888ff0192095c71088030b8e139c48985550bca3c0496785b713c61c8c6118e2f2bc9278e0558c7916d6256c124491384a235f46bc8fc520ba0cd2273cf4d11fe032412b88031b9645ec07682951f8a072c96786c50aaa15345748d7d0dc62ffc2738de1174a0cf4567421b83da086c2a689e291ff095c064888311fe244c2aa92cf198302ac498d0c316d5244e12b88ff0eda24c49d38de512262f9e8b183029227095c24e84f3093623fc49893a7110631e406480ab1226510421a92e707d23ea467e4913a012244a498c257110623fc63c845b100644647a68be70aaa179478092cf0b6e03b44ad893097cf095c47f8f4d2232220c63c845b10060094aed849b2bba3f14574854d13623f6c48092cf12612ba61dc83b5086a102c1ce94de91ff095c44188031b960a9427e89ed0aaa179478092cf0b6e03b416194412bda23fa4f6cdcb0936127470a93e909e6510422c40ed852e0a54076905089fb10d427e433585a62f9c19a8b62924b1c8c277892484a32a845b38a2f18322fdc8e781bd0e3a0cec1284915812a2d92406c09913d91c1e13893c6854f3ddc38395948193095c4018ae90192063c01e8341271a410c8a8810b20d240d4085823b021600f4054807903020a9c09588b28193095c57492a91006070c66090d5122a4e9c0649019013a056c4068cdf1ed503260e18cc122a24aa44018297053204748c98dff23ea03249144915a2a255dc48a823a983b307460b49159b9624541524cdf88f235f427b8456998334944a1814909fe06625f1ca1708522eca574c25710062344574809d021642ec8a881c317c6066c0a681491eee4c1c8619171172d2f8e12b880311a213dca9c8ae9013a042c8b190bb282a3dac6d24ae98206042497f898f232625742dc93c6931f4bfc618811d1bfd23466cd90ca873f263c1dc83b5073e34dc345424999be36641248dde85970b2c10b459f92ba0dee4cc8278854f070c0128dd9054a4bfc0728c310212052c4758d31086a196c153425786f6095c80c81f684af))) (q (ReplayFast.packedGroup 6 0x24642cd83ab12aa14c42db84e6923300a417a86a1053515b61a0856d2a4e40d2466c6a10bb641d401482f5110a1b9436c829b0b3606ec42d48858d42019a440c8830d42176c124849c89fb3f742108209043215dc1d58f851c4a4a146d34249837600a40128803086a09241b384fc90b738844018f010d162bfa41ec68f1b651df6663877d1a0d1fb61ce8f24853706ec14d46a18052111e2d080250bae17741dc861704320ed439093271d663aba153d08120a6292a151cd6b1c820a8c74f41f7815600f43f640c99b4e07dc6db4029805203242ce81bb1371032601480c912c61b4434d86a10aa60094119c3b52bca3552064c3b9084200a417f81bb12c644f433d8ee905f24ddc33e92ad298a171c16d83b520fe3be42238c310192280499286ef046645447e18e6484674e7412b8f2921862baa064c02912c60be416d82ff227a19ec774842103764ddc83f867d255a0ed477c84471862042c06486ef06a608cc44286ce81930b6c01482ff05f2258c89e867b1dd210840dd937720fe19f495683b51df2111c0858883186204b409594c50782095c2798cc1086a0a9c06444478b8e51dc5008883093a1bbc70a8b0a819327b461880c8882b43a477f82768767200c337432d8c66431213ec2c1272e4e1c70684151afd00a60148881005252041968029004a1bac13e432d80520cb437784470bee17e430a83b30efe41fc83a85e3822636b2223c32d0db21bbc0dd85dd0bae1c8401480251e160c0c80c91bf1d662bfc31592e521ea190c24a88731756473c668432d80520094a40827d8e4218ac2c48be317cd0956955862a817f02dc05f8a128053009412a832d0bc6154c014958f2642111a014c5e304aa0cb4181811d0376276c2a985c71006405413e866f058e42f483f80288bc706ec19693a70bc604b41da8255060604740dd832d0bb641d403384350dca1b6484d840508161c54163907f1661178e12a8303065a176c24e83b5264a41d4033843516821b9436c840b1d8241fa2edc6ef00cd0cb612a80250c2e175c2ee832d088f5284181432d8bba175c30b861f04aa0094196812b06062f8c7548dfb242e1ac44ec432d8c3a0ed419685dd0bae185c2198255004a12741818f0d17c623346fd8363a0fe2c2a196c5dd0bae185c30f8255004a111a13ec553086a4b3c80a82c704f909568b186eb0376458c9d9836305e6095436c92730537200c5744291876a04c468b840b22610956179916327660d8c012842f0c2e187480c85d70bba0d0c37786d91d66545412a83b51a2e537c1d29507092a3f0a12ac49d162907de95f8d48837700940ea82910dd6176c2f186e503ee06ec2d189bc837707540fb86e50bc61bbc2ed834d0bc20a4412c82550b8e06ec717850705362dbca4c429b8a0e009414d8dad18f247b449382eb278236240ee883c8537141c14d82a1a07229420ddc1d503ee1b942f186ef0bb61bac1a685e10522096412a80250376141c1508b6f1c86362c32d8dd1144a28b410a821f07623c740f7885b1aee310a150c1bb03aa07dc37285e30bb617841488025065a253473383b108220a82196c1d50dde06ec372850703ee0d3412c832d11134a246d144ad8022007449941bb83aa07dc36c86e50bc61bbc2ed86eb069a17841a8829104b2095419485c7004a08548328c1f03762dbc1d7d075086906ee10a9065037638ec0128f0b2a0e12544398c431b4506ee0128215037641d410a8421004a10d41d790651e162a6c20f43af8bce45c450f8c9d29ae319a1c4c36f06e23c2214dce4f19e60fbc729429183aa0094148829b0a9a178437585db0dca1b6444492728543262c6c4429b8bc20a440ea825904aa171c0128b0f05420d4437585db0dde0d1c2f186e520ea39744de802916de25d414d84ac85430a44ad1429b9bca22a467e4019836e0062148c1d503ef17840fb421da23243a20fbc34d0dd607da0eac247004a0a442a986e90bc2176c36886dd043a0e2442e82a1075e19bc295863f0c82257c301947d1232276c21a865b042a0a6c1378c1d03aa3c0a1d7c5db1c860b5a150c29105423e8c1c481348543009414883890aa6176c36886dd043a217473589db24461784150866f1132257c30184350cb6393a150c291004a154c2ed86d10dba087442e89db0bc249cc6cc82a1239610d41d7485d99da273cabe4389843a0a4436885db0bc21ba42a98025003e3a147d189db071238fc4a1866f045e0674295863f12be23a43018919086a196c96e43898aa6366433291190e1108762ed82910aa600941c48e7d004a0a441c48e6b0dba176c2a9885d043a087c10a89d70b22081c0cf86410022006c8ca8135137e070c6c3421d8bb60b5c6cc8591043939ae36e86d10bb6154c8478d890c8251ea42ed4cb298e0e262f082910aa6009400f8fa3071219a43ca89430722004c00a9295157e40c482e43898bc2007c1488553004a0e2417a885d23d219bc4a183911c7e14ac008801326b2081c94a87d923fe40b4aa9905c90bb176c16b8d9924ad0e262f0801f29960a4436e85db0aa60094aea94a1071239ac8f4866f0722397c295885c9cd70a444ed8e6a9cfb33b44e7858d1c2d39ae2ed85e10522009416b82a10bfe1f8a733c21524ce0ec2721c59103e2085a71fc94304b5355e22f8d569c5f0eb410f4e078e1652326fdc5890ae6) (q (ReplayFast.packedGroup 6 0x2a0e0ee91ca93d739f44f54a6b8cd236ea4f5ce8f152239ac54789eb0e462a24535906f286e13bc0078a85150e2a3416d80b90bda0ef420087f10fce1f0441781511dca2a0c17f8a9295133a3c5488a8f0e46072c4f58a8905b60bec54181510f7e1fbc46f9437150a2a345438a8b877a338a544ca8f26aa2a2c10f8a890b462a4a544c4b7151139ae5478e6b0f462a4274cc7210e2a1ac44c281f12a2d040631a80d902013a5667685249d1f1e8c5474e8d8cae00aa742d4650f7e1d743f7938101a939f64418a8e9cd727ac2148a849ccf36ec0074a27944e0ee242fcf71284e217c1494e538b5e08aa51bc039146e45ca727d4631015390e386917e9c83505c7464e3f8c3238ee7c791949c574f9c5024e25826a072c7d84e1b8e2a0b0ca8a4e1583b2260c121824112ba37fa6fdc3ad0051374630b89969b8b178400f4d99836a03ca0b5c1bd012e05aa6cacf5311ed362e8e586031d812d3658d8b3b15f64f145a64d89a28252f48ba4d778b8209026aac4f90df1347638a82c7280523767d382d88e6f3e4c6da437586ea1cda2b5c8dd23ea25f218cc31912a21c52208c56b0821320e1eb8e86929b12041c84335990645d45e5433189e65472169c2d30662253419a456fa8424b12253c4a70ade190c3454d0b900a3872667c1770c59330643792489957274ca7447018e021a5a5b4c4b716d131669e395c32b3d307e09b86a310ca3fc260ec6c517271c8c3794b318da63e3a576cebb1956430a574c96322f52a6e8cc8baa9463012c4ba484f8a022bb4427481d903a0ba416f8c2c945b1b144be43c380e60f0a512d03d043d287e19c8b669427209cac042e5986a32441728c609403386c80549ed9b96426419a431f915e0c7a270c4e10e2237124ebd0ff20e629fa4dec2e905be2dc2432c51f10c9262e10f800e92eb536c01a929692ab13548e0494d96fa0ccc5414933803e097a485c70b0e1e463c24886f2910b342c68e433186620cd2218c8eb274610c235dc6bb23f1215e1808b0a8d97150c96546a19b6a15046d94583a98a53a226bcbaf09ae2e5a218c08529a10df690f904d04861b2c26c4325864a45ea148c34322c503ce0db80f31a6109f67498e611c56092c1be4021804200a439089670522009444284590de61bc42428191025604b40868105086209ac13e85a105ea489431283b5281640d42c1427d825a04ac0c8907906060afc1618437199609f42ca8993051e40ec1a9427d857e0ed478a827d00363834147815888631c8401484310b42433c7bd443185221c840108029004a116437884850de6064427c810d025a04ac194888512ce0b6c181843104d616544d98ccb0c523c2c163842f0d420d4c4998cdd258a4704a7f46a18e42259c012836504be08849f68237133a011466e8fdd1b4e319c42b81c11d7100860148291025604b417982ff004244ec0828d4b0526042c53193f50e42259c012845922c61bc424286a10b2a242c2c48721004a1164378842f0c320eac66592b10d1614c41e5894d1e0e5434121494dab3e3dc4a7d4927846a097248ccfcd13b110c648c90cf08611a862ac86a088b32724a64429180520a44493911f0e42126c01286270c523ef42c485950be653548af84591cbd249e2ce92d488b300a439782910c4e3e2c2c481c922aa0ec2148c459093a13fc05580290e42259c24d8291085e10cc49390090c963f1434491d325b6514c1d58cdd1f52333c59a4927805202ac390842f0866009449385890b2a3b4c818835329fe175466e89339f523342493c0ab0e424894a298cdd1f521df4603429188b200a401289330e5e259c6a582910b121654769836121a6249a148c72f29921ec43798361052124ce24e872f08b202ac9b78f72924f126c7e3872f0866249c30c8a30924f1cbc3d890cf27f23dc44b98b6a9233489475782d8919b3f2c161957288b300a424e849b119a1c841b2896709fe3f1c4428919253a249c2d0861907560c0c80d91d308b1249e44284fd92e613f248cc49b06ca3f1c014872112ce23342178433110a249c2d0861907560c0c80d91d308b2008c1e68918924f126c1b28fc70e42259c2178433244a514c48cccdd122725cc60348cd80520094a1e834d17261ec2442c59d110922d68d38aea910b48942924881a85e3dc2350c9b30f6115b645a8da689fb1db4273cc591b650ece8e98d9484af1ba42ed424984ae430a119c5dd0bae459c5f14029846600a412485a30771092611986a104920ec41d9839d0dd21b74283949887671a840dd82490aa60ecc0128029049208cc1dc83b10dba1b4433282f51362537a1cfc5530765092611986a104923ebc033429b83da472a124c2330d420ec412488850dde23341ce9325097236b2124c02904660ee42cd859107621a840dd8025110a1b94377849505ea216c6bb84a72bc908ce35081bb09ce154c12483b30da21b742a98029004a168c34d866104650926441824905ea00a2124c4e70cd2199436886dd0aa61a840dd80251c423c04124954105364464480839e853719a437486d10dba1bac3508029037632a448982130535139e27383010051139e3508029037600942ed88cd023e139c2b6859b04260eac4aa85b703ee45c427e456d8d42176c83a8df71199139e46686a10bb641d401482f5110206ec01291192aee02ac2b686e50db2) (ReplayFast.packedGroup 6 0x334e0ce89ea988b388c0258e691cb615241bb4bf1896241e438590c0973f3f246e34b2381ce4e42001c81910423e843a5822b000601924f0c94300511ce694182448d6f083439c8cd2850f1adc1438bf092d70ecc22a4195a63240bc0ca44f1804a5412144c28906a213c2138c27104bd1f8e23a846d1ad513c614481c3004a421c59188d0851304d434d84f129da04d417f834505123dac6d2813509e20a249fd8d9d004a272c8a884b91b710a260e187e306520a224a9c1c320620662144cd49117211d4238863f1b4e36c414484f7028e115a3f1cda50dda19166a484711b6113c65cf81c322324f341a291fd026a1a940ad84f1286e03241d68e8089e3070c88c93cd068a47f427883ad222613eea368dac89e3432c2c69131038644649e6834523fa04d435282ff05b655dc2bb83b1086a13ec87884f128d227821a2c1c3068a04c43f1859d0fc60d1409a82ff05b631142bb815b004a166436490130bce1914790896b09f631e46d68435075a26dc4a980c892d730645178c03085225aa790c349125519163f18599068a1914622814b08b651dc45683ad1e96444c6d691a90dde31e44b9942701c131163f18345173f1a8c09a4ae9972e285c2128b9e8fc7070c1a293cd15d20272322c11b03860094a8295e8868b040c0848f2105f204ac6ff895d23260d149e38531186202721a2c3451e4204ac08480250386040c0a59193188a37fc6988235013a0be40e1802522f61e0432285232a421a9c39387e2868b3c840958dff0212040c4ae91931e660d1401281c3029634c436482f90646404c8bd859d27c93cce04087071aee404a794c025137d3c867b28103004a02743c082971fd214ac2918645130d23c63c088f09e3b105c3838418863b45e418e4f098b6e1f1a782c6ed0d513c0e33484ff093138a638582c31211376e1de8ce31fee3b92557d49f1bb62abc1958a9e9bb70cbc19c8be897cf44bc09a41f7836e07dc88c47738f361dcc055461b8b42146e2c481bb0b3a187430d8615004a2f9c6ed8e2900520ea43d18a911dd2541c8bc83030dde15340129019068602ac28d92c71e06559421d947d1b5a36ac66883d907fd3c0e45684991dbb25cc60b4e298376003a6edc61517ce009478649c7929a12044e34be78bae2f9a68fc9c10de92f9e30a861b004a15342c481bb001e16744e08f0b17cd342e43f85cd05de044a4e0c5b513811fee6d48d851b5e1fec6d0451baa023f5c28d48bb88fe22ea660c5512ac9307e33f86a8904b15042bf88251f65298e0c6812d0256298a584d51b043d24aea008da48ec71b1c783407380e64a948c591728b4b0ed420283b8889752f48a043df83760d44781855708964b0c9298edd07bd159e4cc941e88973e8c78141fda08a1be20eacf9d1e6100b61a881d5005a376a0bec0a10146342a09bce29083500b6584854f06a2201409b859103aa05f472180a10146168c0e18983217a19bc8db863f0c8202740fe802d0896084c37d81ef13ad112e05088050146260c0fe8a81250e09720fec10326c105f609b84ff0b4646dc1a881d504ba04dc0be80a1014616442a788050a7a3be4320894f04e2260c43541d586a2075209bc35103aa2c2405080a3125604dc1a8880522a23c0c2a7844b031e060472187632b1e16942b38c1f1982122c7bc88711fc607f2660c3511612112c0c0813701463c0c05087631981307e0838cc08ec720143348983183d112e1a88b0901463c0c050880508961a8c3b1444b86a204dc4958b0901463c0c2a780a1100a4544ac793210b4a424477c856720d621c421a8d1f127a066401681b1083e3f8c361844b19813c0e1a88ddb9612028c37c818f100a02846ed48a18e16228277fc1bb04c92c260dd92c2903b20745844ef98dbe1b4c31e94ea92570d4449584ff03aa533477bc4931dbb41ac85e492b8376154496183df81460e4209bc351100a1c842f089c90dee42147a187210bc20d4440289c90dee13fc84285950b4216748db957b0bc21c841a88805026e24ac1ef4ec9a98243426fcc3510df2063c1324d1f836a051c68f492b826e55ec1a888051c863e742f985f519da0c0c08e92c3031e4464435413786a204dc2fc8e430bea24ac132818902fa46e406e492b86a220147ce85f30bea33b472184ff0bf20974ac48245013a1904924821e826f1c841a88805026e1424312892b13aa13fc71f9084826f3cc4390835103863b242a7918521a21c3c09b90a9023a276409741378a3e03746fc81369d933b2427f8f3106a23b7477b872106a220147988ec909fe3b747698b31236d3bde39088051da633b48ca4edd8ad20372764cf310e420d4440289c90ded3b0633089de9d730094759c9d1299135d60128015003a4aa46ba4aa5954a4aa414c4aa5954a0672757c5290a4246dc4974ea3a6323a8a755cc6118a20cac6014ea3a0e2065a74fc97316de2d9c5178bb9182a30640a28bea9d3748e483486bf0de13a3e0398a36881b10345c84e7da186059c4f54deb8aaa00a46f54e6b88b6416c4394a4f949e327a6f9c1c31c8a333c9054deb8a9a262a6abc6ad28b50c7618e8f109a9f148c28f8df325652a4e54984751aad2a4e6f584631a9d2a46390854f0da2175c30a895f29d52a3e7e2921f23b52a360958d9a95131874a5248f7842623da543c3bd0eae1f9c6714a85857a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa670c8477072625ac9da8dc901b220fc42840ff9c3211dc01980db0c6603fc6ac82a91baa12841ca843f0e8a1fdc9468f91041220ec6a78d8c8ab700cc1f28ce5007e494c1c8894d074e116c7058e191bea128407f80db0c6601341ca843f1ab20aac15487450fee378c6ea928d1f22064c104883b073649846c6855b256d03fe06d803309421d8407f489b823e503c44d4975891e3d2249fc61b127d159e0ec8566910314ac440487b8a7221ea254c61b1c6106be0d784a892db35dc89146cb8e461b2a366c7131c510e261a1902086f70dcc1c441ff840a14ac0eb851f06f607fa189c6cd062518de31b80aa90c3091c43048ff825a3b322b2c2090ac916ce2d98a688b7716ec7e745cf8a92173a357c8050d5d22f62ab91ea913b4c347b8459f804a167a440c523266521ee2958d809037201476944a9836e12a2190c80506411ec62a78d448ec711d42a4908b12e91c0e67694e88d971b0c51c462b8c56186c3144401817205041de816b0ed21f9c40484010e063faa120d59d04810c6640281c311fd088ea6480250e421bc433289de824b57c489d86cb024a1ec48ef907f27ce2c2c18c86cb024a1ec4af8913b23be41fc9f3911904461b2c09287b10be617d489d874f22d257c40e48025068647f44b982d711791cbe82b8d1886331b2c092913b039257c48b4909502561ec48ef872f219e0c6419f939504d6097a18cd07f244a433c18c909b1ee24f9c5754223a03245a41a186cb024a489484a81c9044640d4869871709160082111c6cb024a1ec408f872f219e07249ca95f12276477c2fb8627244a45a48cc90d3074e279c6e38013282241fc12f8f7119ba2b8a092c1252996088c3d18b6a844742548b494cb06860494365913b0e9e1cbcaf881c906aa1d8c36a87a3044618641d58e3f13ba18f438a848b025612bc87a42238c523ef48ef93f9161622745dd8be5044625b23b1d16929960d0c80c86cb0e5e1d8c1d6881a8ec71b2c84a916929960d0c80c81250e5e00843b1881b8c523ef49fc80ab1ee11d8e21780ab1b6e22046d3847318050496365909522761d3c39791692be20094a659019068627e4531881b0c3227243d183ad075610bc09287631e0e2ffc2e192b11a56008443d8da71b6e22046688473236921ee6d3887b17362ea4239802a90f72e5c7468ba4824b206c30c872f004a272438a83ab075a1e8c8b483432be227e484a94cb14c604ac365874f0392567c7b881250a62171487a92b11a5654dc7dd41258b2a162401281250a7a18f40108baa83bf077c1408e1e903745a41a195f113f2475484a94cb14c604ac80c86cb0e9e1cbc0e486291f7a245c7c593951ee2206c2ca8a0c903734ac38b8cd11b5a28046d3887b0012206a506c5f30bea00944d9903505ae3f0c6e38041144d27e63a789f90a9e1cbc8b486d526821b2c0e495f113ba245c0128629132618fc81a85f305ae0d0ca658fbd27f23e2c3d19019141a04c408d8bab144e50347b84a0d8e9e27e42a7872f22d21b549a086cb039257c44ee8917004a18a44c9863f206a17cc16b801300364aaca1d49dd8c3218f44ee871493f345a439783432be2072436589f90c3254544b949f99f7a3e2ca21897293cf426c129803d173d09ae01e818d04d5277686990f48e2f010424490d88d971b2c30e87168d971b2c30a87178bc245a489d901925ca1c5c668887790ee27ac9c989f88ec744ec39791692be207242fc8f072a2e41c49964717a2761cbc8b495f1039241fc8ef86d920321c5c3b1932c934f166c4d349979bd64b3a45fd4a5043d1d9e3b386ef20ea1d9c37586ef0a9a1e9c40fd32519191e9eab281348ecf1d9c2d181bb0c360e7c03347678376003c0dd851b8a3626e2365c61b22b518be30d862a8b57116c9bc438584ca3bc412f40379d5a106a006c037070a1f3c3b38a37001a03f2288d25b099a14c43ea8457267603aa031c54500c513f67f089e680c7018c0048aa6888f404c0074055809a49ac9214051a4c2014402a886a888b0bd4a0943a38b56025c1978a0c8597111c16583a325ee175c30d85dd1c5e511c01291f709261c842938de510fe36b2165c3a325ee511c1428493088a185c21787d928fa175c01285dd03ea4b442f0861b23ee0b2c27e8b471b6237cc2738a4e89fb0b2c30d82090bc2116c3038db709fa4c346d985710d1e3ba4288862f103e205c36544fd9b62042c26b444587464bdca2385d70c3600942ee91f7092611142fb8dad09ce21fa222c61b2b6d0e8e22283a30bba1c8430d802509fa2774af083b70f4e499a27ec7210bba175c01284451e4e0e8c2f082cb074e185c45f8dd114ca10cc1d98aff1d3209244cb4445874617842ee82cb0bae1c8430d8025088a0edc30b88bf09f9265e83286d70db252bc6e58b6a89fb47dc27e853d20ca07c436b86d90d8a429c446c19d1cf913f68bc84fc888b1c8402c83a704a90e8e30d82188597178405584ff0f3617742eb87210c3600941d186170bea17e42fb82d71a3e061c1a48f95036e11148fe82c10595111601289930bee26cc2228d7f076d0e8e2f080ab074600a487143a38bc202ac27f87211a4a34a401f80792086388c4a283a3111a042c4a986eb09310e8e27f85dd0bae00944cb8f2707462bfc244906a9c4717849cc4d818d0236026b5d17912e5347e01282d71a3d) (ReplayFast.packedGroup 6 0xa4c93a82948c474c5c228434f88b609341009151038655dc81890cb223251a48d4811d02360d3c37683490dde1b6c37391fd10a60edc3118e8090a704d47a283a710a6131c95693f720fe04d4510885690a7116c181823b04122882412cf711c61139683f845d92e62c2a100d151038600941d483ad0aa255dc1009031219644648d4811d0dda0d248fe9345004a11744d9949888bb1bbc6658dad122e196a126c45b177e09340208e44849b2f2422d81c3072256ac5e2851f0a46155437c83a7211a0d3c1a48e45227a0a64126800f10a6333a126cbc90a461be41a4908d227a466422d84570a4245441048bc1086a181c7dd88b1047e2eac716824d11f232f42ae846f08ba13947198d43104a3cfa5e0ce451792070c0128bc09793070c0818d74978b116cad583910aaa423437c85230a3e070c0128457206a0edc72281771c1a0e945e0cd31199e262a5dfc5512aca3912429c85303452ee60a893f1263d2da60e18025210e38725adc1c12205231e012895d045e231a120cc59048214c48bd4af7a202308a54bcb6916cd28866ac8d5124de324a278c1c3004a13c405080a31c1a05d470e48c7930606e222ad0cd21950806463911928d1017e5ad84211bb62f5c5ec874f178a017c18082f915ee2efc5dc845517a242844348201120b0eac83f44559442070438e82db06be1eec3d48bd90162501c9088bc103ba41fc2bb869d0d4a1b243f485e70e29017e5ec805f15ee0e662d1821e80bf376c5eb8bd90e9e2f1438e820900be41fc0ee877f024e2f3c5e88a2117b21d3c5e281c106be392c3dd84a10f52394490884551791017e5108bd90e9e2f140e08ddb16b6108454b81bb17ae15dc1d583ad179e4bbc3f48e571c9639242f5805d00be0e642a48904979f0ba45dc4b5b96b62f625e4d077177d2a5e5ec8a9716b752e45ea4a9796b6376c5eb842117aa072c2168bc9179e17b451080b90b92454446f8a9717a6470c37e88e49d1f168c2234e898bba175c8e84e119e960ed25eccbd91bb71e8c5ea4bd997aa45445eb8ddb178a28845ec81510f7e1fbc54b8bb906722f545108723286e2f247088bce97b3376c5e28e8917b1376e5eb8bd917aa1cc45e49437179e40fc510842903920bec57b8ddb11be2f4a746c14119bd3a261758bb89d0b15dc83f4e7d8776442a32cc6a30cb22a6a41dc71b109620ea6c1c3111c350df61be81588b971be42e586f09297252c6c18d709cef27ac0df81bd141d39a6ace9518820304046d04e55945e30645fb94d31819367e305932319b930464f78ac1084e2b2256fcd93124924463908d9e8fd700947dd884105ad054e0ec945c81db4f94a8340ada27a1c7c70f80250cd2199c3308e1705b60c0417f87eb0e2226648b0907f015a08849d8823f28120d14009802302a6044455f83230dda36c46a48471182102b670b83011c3e1c7c3f587110cce1984012899922c241fc488834501da1bac376952d015a53fc5758f7114c640c2056cabf015a2482076c0ed2131244670b83011c3e1c7c3f587110cce1984012899922c241fc3098e1f249e0bfc1808e2906a624447b88a630511244656f8adb12222b72714cf4115c22b7c56d8add065647323f5ce1705fe367436886c527f6530c3f590a71e8238a2718d07f15d538a6a968df28fd7385c6ce94c32a5a4fec36086c50da20bfc33086670cd21c7c71487eb1e8237ce5b58f6d1b491fae70f8b470fd6090c6f985df1c57004c9844e29aa061c22711d3010269387e01287949c2317b421194d71c22534a70cc1c10bda02e474281509c230f946714e0b804a3afa701cf5f1c9233cc7268e550a8a3a3a6fac70f1d690306121823f205e03043f04dd5869e02aa6e8c6d520553726009802306352a060098a80857b1eec3db87a90f5a518415e4dc3837a06fc5214043871a010a540c0231b850c6e18d8a8099a7438430d8fbc8b1716840dd92248953162c30d80250e42210425445df9d76059c66945d98bbe1764393861b004a3eda6c6c5bd0daa3e3c9d8898a9b031b143f54d778de21b0c74d4d6d8c361d5234fc5f70c550fd60928302801b0fd40b1800c8b1f1a7c34c858f2bca33b26a2d2671f4a42aa68fd177262133969008d471e391e1e2a483dd0f0e204a5ffc5e103a92e7e1a38c1c881b473c20689ea91cb13a447246b78abe1ada55bc209259241fa1ffcdb51b560f5c1ff4ab5848e003a154c2971f8a00741548f14954f17e49b84a6f8022006c70e4a6589422992534c219034529969389240947f1c748ce4a398c6a4312506cd31083127e6243933e929b012c68c868f20ae253204fc09f01f9279ea5d90ee936b1b343208abf25ea1b7c3698715136a40aa4eece2b140d253610688c290a310147ba483f8c6a437a323c45b0c8e35f241dc1bf2541206e52990fd13fd1fde5378ab715691d561d6862880c3034c018874d0eaa01840048fb88ac30dc42b0470185ba0a0415645978dfa1c02254c4a90b2e3be440d4761a08212041c88013002a51422adc0831a620f3a29fc18f253a229a1cac0a72b1202aa07fce8907c2384407f8394887f13fc27b8a3e872b3a241ee8e7681ff3a241eb8e031d120f94672803f01fe123c0c7929d022103fe7448d6d01fe0e9c6fa42a9ab9a4af207fc3e519ca494c2ad8e190a7e0e4c07f8e0b09020aa431a896b1b91)) (q (ReplayFast.packedGroup 6 0x7de17682b71c3e26f457082dd15b905f60ba814b15d9040608081f6825342c466641018202042c09490bb005104a60be81011ed207dc0fe8349030604a47b88ccf02060424095895d2b3d04a6080810b02fa45445d2817d22a2285c08081f703fa06440be817703060d247b4901922a2080418188eb020604244ae812917550806846871f1aee21cc66880d3072e11920fec1011ed205f48a88ebb03fa4e0c5b541fd9f3a533437c817d02023da475d81f72032454421f81fd0e3e25f436289d883fb0c0c08e8bf1175507de0be800e83d73dc48a88c791b5a301c1d68d9e820304d4080817d004a40640f584ff21aa154422a871f0b3a1f0c4e990130e7a24ba0f5c101069e07f41a4815b03d607dc27b86ef04023dc46db8d491402369c6cf846908fe300c4b98fc71b5d07de72281eb838604040fe80252032064c0bd89e103d623ac655830283d705f40fb4101a032040438f8454834342a444c4101834204041b181fd069205f48a881c3023a39a4acf959d12a20b1498391cb0c4a373a0d0c10103420d8c6d981fd1a920ad41a48f4515ae25cc2728d851f8e33446c881d10abe36bc038804b06ea07aa080c1a106c60ad41a781fd069205f40ad907f09ca04049ae8f711b6e35243778f451b6211f441f8b0f057e3682080c36320fe04041638b0e858b0d24ace826d260e51c4378410182fa07f41a4834f06c6068483f82c509ca056c6658aff0d4236c46db8d4908fa3d1408042c5859a4ca438a889d004646ca0d0c363069e07f41a4817d203245440c3819302f6068425182c522f22a92251cf5328f209cc47542c58a86454480c817d03fa0d241a78363030e064c0d0817b004a0b1436c8ec51e1a2bfc6668d9516de196c21a8dbc858b45441a781fd03260d8c0be90190692061c0d084e5115a023419486f10c4a1b0c25182c51d3e3952162cd57093a0b14a078d248a870d3c1b1817d22a240640fe8349030e064c0d08b0b09cb25cc15f944883430ca483f84e525c21bc431286b30d86128c13b854312e624a413f81a113fa2c5c5948b25028a2bca0d0cb5306b21edc3d68b1b03423f4c57c454396062c0458681a115e1139683f8b0b12e65124160845da81e3494014436383fa05f480c915106c61c4c38884e508ba061c0bd932d20fe2c2ca2483030bb202b222ec4e503fa1bbc1b187110692056c6d8845d1d9e3d1400e8db71b663524149854308fa25cc080445d83fa454483f81c3032e502c22e44e586c61c441a781fd02fa4544970818b032605fc996907f161625cc7b885bd10bd0d8e0fe834902fa009480c91512a2a252c1b18ab70db61b04272834f03fa0d240be8d5f1ee2070c7514d5f82fa07f41a4897322a2061c0bd93191e3e2dbc6a1d3fd1b712ade8a8817d03fa0d24a8a83630de21c540c5817f09ca15c49954363aa2a1b6457f897306c645842b882051fae3c1a4a5c62515fe175c2ee8973139e0c0c5878b0a8ad73acca92434f8ad625cc0fe834902fa3f1c7bc834f03fa0d247e38b5f02fa40644a58f03170d252e8a8817d03fa0ca41a48fc7142e2d7c2b581c112961edc3d68f03156d252e1ab82e915d50d3e6be894b03260d3a5afd01908a92ade1a48b81065209fc7e38fd31ef22e8a2b5c17d22a22daa15bcb6315b60bb41718e1f16bd07f60fe817d22a21e6a0fec56b05b605f40fe901903862adc4a992a909ee13fc371894321fe226440e82b71e1d15ae0be81fd038615ac55bcd9b218643242dc959d048515ae0fe895309fe250c4959151005239646af8e4908fe305a0fec8d103fa1be427b8f9d299a05f48a8933d0ad61e6e4958b6a8ad702a401f92a911423e747a0856b0e3e36044be456b8ad626840ea456b92561db45858c21182e15f46be8db310de115a0fec8a102fa4544468879b12562dac7a0807d261615ac420958f156e2c2a0becd4302fa35d4084810306a200b45ff83df048e009480c915102b610d40dd8d310df222840fe8261227a04ac08e93231132380a6bac3df1ed237147054d43805a0f7c1dc417d83860d440dd86f902fa3bf46cd943082fb0d440e1817c90f7003c2d1898a8c5f10fc6be42558b6e00942ee86ef0dd618bc2fb85f50c2a264c1e5941128fa457c43d801b04aa0eda68fd02909b9270e68481a713853166095812d1165251e2ec87270cce009476045d98c36176249fc5d7127d17662ec8c59128d17662ec8cbd8e4e1a6caf286a30aa60094330899323a1324e22f8e6298b3176462c86691285316630b85d918b21b446ce4c598bb235e406e45d98e4e00942ec8bd90c3a37ac2eb8fb697b3186c89f4bd7857e458218ec31d1b952f562a7863d0a792f4e01e80e7225e1bec0544bd1873a4ac25e7c6df0e292f167958b9697830e7420f4bbfa2a23f0a2a2d3010c824c441a48d1e8a0715141c344d389a6140c38a45158a2a3e4a510c6171e0100e601c8549255d263e3708dd08b0b16146b04857a23210721a7c24d08b645441a78103021255947d1925f25ee06442908523114254e481a808125fe215c4c7895d047e364c5b58dd906022eaa4c7c8a122a207f4546913d11f3376411d4857aaca148c290885701030424081809d2326263c0408e1490af559429195391f46064497b88a1206a14840bc925f0212040c8a881c3227a003c09581b912ba08fc6c98baa90a7) (q (ReplayFast.packedGroup 6 0x424039810b0a8a070c0138025203242a438a821f144a153c2fe885d1246368a040c10900e6070c0128319003626fa039c01909fe1b7c369810102fe01cc04081839c76087a040c4ff004e006438981831c3e42a48db864101024c020c1c179021200643c0809d0e26006436986df0386009c0128215144a4d7411e89bb216101ce0bf8179021200647d1810302021bb48a8802709fe1b7c75d86d3038600940ad82f506022a348db81b90ab625746988f1b15d2086403991951c7e529a0bfc10100321bb40c34101804e344c09a80271a264aa400c86ed09fe070c8a882f5060246dc55f809d032a3d040808130820f369414f8d488203047c5d5402783760d440138264819346dc7f140a19ac6359c1ee8d6e804f028c1a88b690376009c0e1802d07be0d4400c802522a2042c0818109236e032496188a701421bec0ba8e43130641fc10c8f31037234c421a88ed166903260e1855b1ec206e44c180a126d9009e00c8661037600b438f80250cce277c1a8802705120d140e181030212099412e81752762231c9434027803219840dd802d0e3e009433389df0cd2070c1a882891c2e04240cf918f0a7e098411b8f288033040408380c902fe009c080801924be087a00cc019019205fc0c880271eb50066064817f031e064400c91510312062c298818316d608fc861418382fe03240bc81850032009c0c181008317063c0c892ff23264c8c0c58ebb19ba2d920c5d1930b7202020c4d15116d6092475d4183851e28920bfc0c909fe13dc00c8027020245440c1817f0dde1b5c3718803054a31e460b8189087e114422b8fab003a500c10a41899afa38bc6d6417f82fe009ca24417f819206240c5817f032600640c18027020245440f781eb16d507bea2a8f05183e19ec53f8216831345440808027003203241528b6b1e823aec0c4930b0a52275c10a4183804e04042d08d56819303240138134819307bc06486f9030605dc0808027003207f406188eb144907f608080270032032437c908d04fa043e012899e819300640648027020207bc0fe86e502ee060c36c810f042e3c6c1628aff1bd63c02162cf53004a0b3c0dc80c3133d09f60c181770481043e2a680c91e02043a120d3311449043e0fe818d03de032401380251fb604dc06380c3021e42ec8b8876683fb03240138101068209020f7d1512a56032601281010192186c46240c98202009c10f4019804e04048a880c903fa006413e888f0206042421b81ef063208e4162427d83fa0064080802704fa08e630d821e8033040401380c90472006437c9151026a0b160c6810b056e330410f42b78c16207a11cc1c3019200940a59193069208e415b8199242a267a00cc2c50032009c08085fd117d00660138101004a353413c81ef00310b1601381010b7222fa15bc6c526250a4e4cb8b6e8483019c2d186a881930324120872119a50906064823d0e6a4544a4c40739a223a0c7308e711d2633f41278072847b13dc9918b6f12f507f60808107804e00b410f40c989ee009c080915101921c8421a951d0756087a064c1010192009c08381fd0403168410f41fd9b76019a083c1010192454455384ff09ee009c01288a10de6080460986bf0d8222c4a8a89a7086a1aa4a8e839d11f103268a98027a2a20a4c1a88349019208f401391c72931009e01381071c8a08f4064829306a207f4083915109ee13fc37386db03162a9c21a8ccb16de362c8e5951d058a0e743e88d6b047508f606482930692009c0fe81070202454417a81c3047a391427f86e7240e25ccabb823a847b0324149835104820d2401391511b5a038411e865a84830a4c013810704810326149834903fa041c08091510e42032416586d90bba175c30d82b715fe185c6d684e722410ade01287131e4e386c58a40c9820203242d0922481931c84149834906a2009c0838101004a454415b92e10bee17e427b84ff28a64fe47b88b6b174a2e5c4b980c91a2a50743ec42b7999623147984293804e041c46841879dfa366c0e19430819318bc23c402785920d24013835102024aa417a8292804f009c03c82c906a23494083815b0191009e01382c903264b840c3834906a20adc083810122a2056c17a91fd12e631e4064803f015201fc4ad8dac8593009c08391510df2533427b8189059201f4176886b004a047c4c19469007e35f44958c1685db06dc08390ca8593009c083915104ba3d043cd4027856e07f40839019004e0bb416486e520d6070c22e42ed83fa0adc2ed42c983fa0adc80c802705920d04af287c700510b260fe82b72032009c36c818705da1c5401485551a4a503c164811f10b50bb60fe82b72032009c39e8028856f040413e82cb13c109f63908101004a09f446289d525f109f639081d527361892120c6ef1c89080636293c8820f041c6fc81070202454410086f91f3a228415b827d0952090213ec2b7020e080437c810122a20754120c179030a009417a8103021204ac822895d1a62090421a865b064a418413e42b7820e080437c8179030a0404012925f21ca086428f8f5305ea04ac1ea8a7e8403041c080802503220adc462915104010ade8a8810703224b847988201830600940818109199e34c4a954107820e00a20fec3010201041e2aa804107be0404012915121760b2c083873d10063c244718cad2931) (ReplayFast.packedGroup 6 0x2768328202810300944c940739c1a5702013c2670162266200cc019004e19a4085807316bd009e040802700320274080919325524bd2080c0810202070c013801900fa040c8db93190d8a052c1a481990dbe4aa455f88eb21fe1c1c161871482070064320871f0cce387c1a285672a29027604080270032009404e812f02064c6429485210b7a261c8db4103820602040808149004e00648a8814703264c3c0a6c7e31b4d051e083814c825f027404081010292009c00c91510e161c3c3898e3b0c4a04bc0838147029b3d045b54147a6320a248db412f803202740408027025e05e498c412f8e261c3c0408149003200940a3812f0aae42bc2e2819e825f02040c980190c76040c08081c31e8e06bc0974147810205ec0c980190c76040c08081c300e6009c80c817d1b2a0c0c3378eb70aae3d1c5e49298820702740408101038605240398027003240648a881030c7e05dc0a3817d0606492408e81830dc21b540bd8129058e0532094c1290345060e0838f4116cd05f634d86a3128e02b20bbc0190c7e009c012904d2632410c29485210b7a46dc228867d130d051e0399019028e20746d1414782023502081d0190202070c03981031b4643fc40e41038292009c00c802502061a6c351818a8207009c80c809d1ed6020408081c3029201cc00c9151060646dc08e9319020606d40a38d950e161c3c3898e3b029b41fc5a04147836a21940d191b904e605fc6d2410390d6517c0c140818202070c0a480270032454404081031bfe06e40a3817725ea05f40bf89511ee205345d2418b9d8e02b20a6c019020202040e181030372051c6ff92f5004e05f4376814d1be209347a3417d8292009c8a8817c82ef006408080810386040c6ff8149004e454431d94b102ee05f675d810716d505de00c86ed020202040e181031bfe052401381771ee23a8c0bccd8d236d05de00c86ed038618ec0808081020601cc80c80270e161c3c3898e3b0372051c0a68df122a207dc6d1869b060619bc163855720fe3d1c5a04103836a3bf437681968203070c0a48073004e00640129151020604240be810109ee1bb436f86d302f2411492395ad1d7625746988ccd02ee1c4c71d8e3082ef4544013814928a653ea080c02700e605f408481030386052400c901922a204042a2809d031605dc75d8df282ef02740a48073004e006480c915106521b8436a817f02ee04a42f389511e460b647b881f715d606345b18b5916fa077c5b8418d942e22d47ff8b5c8317042400c81010a8a0274013807302fa040c0e1814922a21c2c3878713231e38ec0bb81b912ba3334acf88248203009c039817d029206348c7810082fb04ac007410182ea063408481030386052403980270032009480c940f1166267c4ae8f5302fa464c1a291b7020105f692292f505b238a4105907f0d46068a0a4c0270032406437486eb038605240be818b031e00f40958944831f250c0e1906b12f206646ff814d028e4bd46f892631e8e041c7b585331829062e0be81490386006437586e9004e042c835845c82fb01cc013800e8293070c00c86eb0dd201cc013901922a206747b3819b209e042c0a6814902fa4c0498381f7031656a47238f6d16c1062e91c86eb17e22eac34d86a3197a02b20c3c45923c9060e6d88daf1e8235246d28d911b42119c1838b8080e7061c00c80730dd21bac2a9819d1ece060c31d81c30216493433741838032062c0139151031e18fc33086650305063e00c80730da21b7438a95e50aa6009429e89b12831062e00c80730dd61ba40138187033a3d9c7ac817d038606e20c4c641020d061e00c8073004a061c180858f043d061e00c80730dd61ba4013818720da08e4085839e830f006403986eb0dd200a477b89e082ff1b8436a8714828b186421a40819b361bb499b407380e60624389817f0032061c040817b0daa1b840e19151031605143008219216244c455383b683170bd43018948828b0bd44a440738312061c180808102fe063400c86e1004a153cabb85a100e618fc4fc9249136e432c77d811b144d01ce0c3818900321684012808102fe063418095770426153c01383490dc20ca403991511ef2062c8e589b70bf64f7488c8fe3031e0eb41d58f471bd2017c6458c8f028a19620c7c41907523d1c1ed805f1916323c5d5814594a20514628418b84260bd49278301031a158c0e18131223244c48a6865b086a390422d8e268313070c040817f02f600640c386e10c7a1b5438a81890372063488c418986020bd408f90f50d1615c410c418781023e6c0bf418599e2369a0bfc02700e602040e180251c86463c0bf8175030a061c4b488eb04f228920c3c1750212040c0e1807912ba09044cf4185803201cc040918f02fe0424081810b004e070c0129151060204ac62c91b7281e04044cf8f4100a62a6a0bfc07312a502060398e4500e6070c00c80250216040c084808105ea0c048db886502fe390c667817712ba34c43028a7f0ca905fe013810302120204095801902160c048db81011ee20bd403981c322a21e440bf870b0dc2066c0a69239030740d45d5417f90ca465445e8f81043104060e1959d1c29020608480730032042c2a2809d004e020437086d502023dc410f8e3b20224fe2080c08100321b54370810b02021c4c0c14101810205dc00c86d50dc2)))) (q (q (ReplayFast.packedGroup 6 0x4eec564871912fe3044560868d0cea449c53992d31dca0b9c4418831153e2b0c42286570d2d077e5658ac7042e077c55c82ff2b46003a0efc1eb03be2b020f5c7a303d62b1456489ef0382085c53994b9084217b44798aa905c6519c3f487bb041a4dfa10bd4b903ff10b40fec30106f2131c2d18dbb21723e8c25583b483df2ae456387a326aa25fc4f78ac905b605443df87ef0396047c560931f25de0e4c8c892b10e2e04c20f5c9ef159221a41c98ac7039652e40f58421152a077c2f780b7158207bc20141eb90d20e4c4f78ac9039607ac560931f03df3fec3f882db251507aea9687290396050c434811f0c06133c09841df8e5250da0ecc883158507566468903193d06be0ea81af131507562dc8a88835f06bc30f8996835f16e49e391f3010a06bc3f08f4d047e1b1400d94031bf608620d7c5b9047e1b148f980850046006c0ec8deb052206bc44f86eb0dca027472f8dfb1f6d06be36283230d9a00a43e394730d61066e0dd8262833315745324181841a25320bac54f0e422a44460412783fe41fa087c70d0e265794a5240e99712393c5ae40a999ba16ec1f540578bb21c9c2ce86250be648942978057004a1a9c33183b50aae3842050c71b16b501f62f08149015501ce092805707560e9c217843300e601f405480ab0142094c10e8029299248949308f310bea4ffc95580e90dda00842ac850127d63c62074cf310bea1c84a6492250de21fac0748a692a361dfa050c3a700fa00a41d580a11d86546a050c3a700fa00a41d580a120fe3b0c3bf40a181520e9c03e8029075649842178057014214ac1d28ec30a4614c4295877f27a60fd2050c3ab074e10cc039807d015200a40559589014e043c12e925d004a049c0ba8b410302028459a418188ea369a0bac5210a3e0b5a093d3511e61043e01481d481530e9c03983ab00ae0494abb8de108a901f609a8073885e0e9c1d5803d00e60374855807d01522f4c0dd922680fb42ac03c807d21d2087c0934073a9fa06040ba8e0d29ea043a02bc057007a10bc0399261014e570403c807b0fc253c2039c42f07561c9c02b85d9030205d40398e0d29e204ac86782ae80af0eac21780572b82251c292405780ae432c9304197a1d6090a0cac43b10ad064638a89e5287d063e6628d5b07ca354a0c6c0190155062e1f184c0830711cc6db417b920e4baa0bcc1bb2bca52943094147943e2e1a099c7232889048e011828d0489022e07486ed0dd6051c7ea81330116048c007408b81d219a433686eb0c82076c161817f1106264c4db808b086a21c2099c133068e4c047a6413382021bac045801906a60c1497880e90cd2116c37686eb284e0bd43058a67206503a6074817b0e2600643208179249204cc37686e10dd60ee41da898b0816060c83f821903164bc483781011241062e3208179249203a44c5817b0e2604cc1da83b90816060c10c8fd5249e0d0c1814183857e192c855936b096105ee3208179249204cc07486e10daa05fc1da898b0586360c70d878106860c0c3ff951a82f304cc07486e10dd61b54320866702f6060ca92924f062205e20c1c6eb0dc2199c0ed864101d205ec4ef817d8e2602b20bdc6a310f505e614b801d1f8a4dac82581db076a345c29e82a91f2e1712099c6eb011503a6320834705320054ad58641068e0a6407480230dda0a5498086e10dd61b540ed81792a4a05fc70d8eaf059a04041c28f89026505e632083470532007414a8fc71f4a05e42a78f1482f319041a3829503b61e5433741779b3a04d20a3c08b1951048e1a38e2281e3248c4f58b85172a2d944498b9081171b8404586d501e2386c71140f18c82022c14c80152b56155c320808b0532076c4db82951f8e3e9400e8d7f02460edc2ab864101e2076c4db8178824703c4320808b0532005414a93010daa1b849a0855707223d347f9408b811603c6320855703b6264c07883ad1e6103c637086288117022c00a95ab028e05fc32093970dda022c0788789051a008c1a383430622155c08086e10daa00640ed866902ee53dc0bd81231e4e0e74189417b9b7e1a2c29483d1082e196ca4a84d71e763cb469e83e5172d05de1d383ad02461a2c832827512b1051e32086ed011603940118015068e0d0c188855702020ca400c81db136e3dc44f581770cde051c0bcc883086905de33495aa811705dc320855703b605e44db808b0dda0eba0bcc641052e0d1c370817f062a0b3469341778c820a5c2ab86e10daa076c4c99525062a22f409a408b8c820a5c2ab86e10c82076c4608019068e04041888f7113d6155c7d1864101160d0c9cb86ed0dc21b5419481db028e54947858eaf13f21e24a7b80e102f5051e4db94111a2a2e145088b99171e109ca698e9102c635a2045c3110aae040432093970dda1b8436a81db0026051c83282cd0a7a05fc7e88e13136e022c0d881790a1a54aa0a3c5570dda1b8436a864103b6051c9a08d170d0e15d44c989b7075e0eda0a3c6410dc2155c0098347062204049cb86ed0032076c7b8814702ee56aca7b848701c21e240bdc4d71d2105de0ed86410daa1b842ab8311028e14f4009834702024e5c0bb85c5011626dc0d88179886a4d4cad541779c260b0c0a5c3ad1315051e4c9875513bd04be2d192488203006408083470155040e6d380350e6d040632080192859) (q (ReplayFast.packedGroup 6 0x195459a43198c3617dcadb418b85ee062c00c81d9037600640558dad043647b432d80e1047a02541d48dd685ef36b40c5831908362f6434680250aaa06ec7108f01259e3c2400c89c120260764055821b0cb603841fe84ad16de025417b8cfb19de340c6758d0720fe49e43ef88c288370c6465e841a8633009418c893f08373e8c2aa86691e9606ec37492cf0dd6223218cc1bb083600942aa8e2113821ab42d183188837186c356418b8376106c0c58dad0aaa4b3c7848019142202ac4ff90c30dde1b94283865b14b208f41d4907e8837062c2aa81bb259e006450880ab083642ec52690c30dde1bac456441b831606ec2aa85e50b6a14d478492cf1e0236b4a7b865b095a08f45b7841b07523ab4710806780ce08620c5c5550bc2006450881d9015628ac19e8cd11b4a1b6412a86ef1b5636c4a4187171b5e13640c543db80320d4a164c25326b10ade8338e9708be39d2138c3db0c15077e420838482130b2406e40178212043400b41599b4648fc6db41299cae392472680cb8b5a222a00bc03d1dfe091c1a381bb04be11fc0658041007a182c83a802f002e004c09486c302b21b840bc841f03aa46dc58982450a9e0ee47618df682b3010401e82b682532b4c9628e751d3a4da474340cb807a3bfc23f812d02560b6c0dd825f068e0d3402080150026004407a84e30dda1b9c1ed81d9025213bc3d1943702b21f8406582711b6e57ac4738c61191e52fc6284129807a010477f81bb04be11fc095812d07b61b9c36d8347069a14040ef82f905ea04a40ea43db87d60f6c66e41299f4a1a247e384d10251077e020803d1dfe11fc36d86e702f21bb40dd825f068e091c017801103be08149f68cdd1b4e36d49b48daa83bf04b4095803d0376097c020830103be0f6c66e8db7191a11cc6d341df8376010401e83eb1b5a0ec40ef894103a911fe01e8eff0376097c1a38041002e004c23f83eb0c16337437686e70b864d1c2ea925d27da37b421683b5256215a44ec829d047616644b0447f807a3bfc0dd825f04420d1c1a681d908fe41d427781cb0f4642e43768ead023a47f414e8bf317d2301435d8c0888ff00f477f834d08fe128c6d185a32511128e23f803d1dfe0d3400b8011166a082ca8087951cf2368a23fc21f161e2cd214ecda3053a36da23ec589235d0646203819088d313f491d446783362b7a232c0251419117696c803119b1115e2fc85f50bee4a9ca0844558ce244742bb883a84ab16dc2f286e504a903b6076845681d74ef40754451a0fe044a223cddf191910fe22d95ab115910de00c81d8883f4ec467644178e361c645c541c7838e0e4220ad3fd19ca24c21f1c13f23ad0f7e2728d8487b717542e1840887ab105c50680e526710ebe1238e8b1b250e9623084ba873f3c9420c863f0c8236621cbc427197d0de638984a7083d0dd69068de286c7004c813434f86ce44ca1a4c4db12ed0d06123818c864b1d0c423431d808e01243ad4319821e111a189c11d26d5026604b809913d50c1e0ec880d13d50bb64338abc85cf3af485c42d9847a196a166c07307690b2611f9114858b10b426942af886a289a154c1c101721bfc89642a583da3cdc8738c0b21261c4c116827b13b244ca14fc09724690a3638f8966851309942ef427d88ee23f213ac3f11a0509ce04e907e82c7058c0ec423d83763c2439e8416829752b4a5840c7863a0a92061c1bb0f8e16d42d38e21132e0e9ca398f09075a03cc10d814b086a256c1fe8f51036a030c06390f71a4a019c139801920fe21dc6808cef19f6340c67c913900ee08f2139d4731c421f1c2da83a71e123d4406387d900cf0bdc68e86dd0dca019a0a5c1bb029505e69a08d17076903ce10d81bb0dd2095c6f589970dc605e433f867d1cce00640dd85e50b6e288436b88030dc61bbc21a80250052256c97b89c710b206d44c0838d01e5086e2e38025037609d401485550f460064055827d132e10b451087c71c422704391871504e60a2437786e925ee095c27c89c7203e16cc861867f10a6086c4f6858485130094710855513821c8c38a80ab2296142c0d68289051a2c6444683c111790a3637588af139a52ba144c0ab0aaa0e4485d8015111a1b34457427daa4606ec13a80290f463c242aa802504fa1bbc1db86e904ae388439e89c1163254f4407916b072109d63d1827d13b61ab43918274850b1c8c374850684fb1c8c14281bb0512141c6fd800f0b4609f2144c7230376186c14282570dd21a7473342858c3657940dd94a484fb1c2c30d827584ae41ba139c67d04ae1c4c38581bb00523c241d3906f12b606c40db84af050a434a135c03f0156029c0dd958884c70974055424da4021aaa120c2671611027e3a9876502c60fe404f423f8e4204d411f861b0b42065c012800f0b2a09041188125211e531a120d0e904be09740d881b704d508fe2fc91790b42009400785950b1214f41188ead21d1065e11f85f9004a422411f861b0e4e17e4012856b047e164c2c385a10bf2009420a87b111f63b5c1188196847f17e40128236847b1f7495d4239950257420cbc7270b26161c22384151bea17040cb42379d123b1a10ec69b02fe19843338998842f24ac927810683df1b4c5e741eba3761dc20efc1bb223d07660f58ac503be12dc0ec8ac683d72b1c0f781eb1faa2aa20f5c1df03de) (ReplayFast.packedGroup 6 0x9ac0ba41878c36061c012819d07520eb46d681f50f462ba42fb819483eb06741d6859d0752186c0c381f4833b0064055861b0aee06720fac9170f462a6a0cec09f1341061e1a08eba82eb0b640c387210032027c01285a10d460b6436983bf033a3ef40ba81f50c8218fc08387a3024a0c0c79a823a833b168400c87210da6153c30c843907564a74930871508b6120c4da88f70ff5027e16c86a30e420e0c36993410032027c1328ebb13d6009430383bf1a4606748ca8bd508b6169c6d28da7098a34140b08d6e833b0064390809f07061b4c1df82651d76153c3518619033a0fac8f4810716c90efe2d084911a5a38ec7e184390bee12a45134383813e061e0128186813f181c35186ed0c16027c69183bf1b6a0e0c2d384b31b4d0e0e35186ed013e0efc39086d5268200945ea82d70c3217dc6d68507088d027e6da845d0d4634ac37682b7013e1c8436a93410c16009430383831b4e3dc425985a717aa41c438387e08707117415b860b0a2620a43e683831b4d027e35186ed0c16022c3038247013e34ac15b845d1b6a144c411882910561fd43e6838319ee38e4739806124aa36b41d58e6c813f182c1df8db50a26027c41443bf88b6492c7a3409f8f9a348c1c18e751ac6027c67b42d9805236cc1d68dad07520eb430d821b05b10e5e35e8397194d0d6e6498e5a860f445493b94d482b70ff43fc83be81330f045d3809908422ecca5c835a8133026400c89ea81332ecc0ad8a1901322e640de83c1174e0c1c5d68723123a2ec4a1b8ba101720ef406a90ed20f50f064418bb2860f2ecc1838883174d0c1e5d9830729ce0d6e5d9830716da2edc32b914b203e0c7e3768db6860f454450c8b8b060e2edca9694b91c3e10845bc8b6d09c627ac0de833705ba0d5c3df80991fdd0c1e5c5841722a227ac0e58a1911be41d45d8809909c605049d091b08133026404a8b9884930c1c505824881db4b8479840eb81d603b20f5c13f03d50a4e88c8136851b0bbc2be889706be1c1442540b184ce02c44d7817e8447006405ac5430a7214d4271913909d62d045028097016a523c055822319ea02ac36188d9051a1774149835b04aa044c25689b722c90a363908b270d86236414691591f7605cc1a983d30e2a193c045815722160c7c22a842f0ba90d6e3618dad0527175c2ee86eb0e42288430e8f0d0e2a273c0b983030835088e5758b27140a025c5a985c90e3a534c3d58d0516760a4c57d40b58a6a150c29c913907820ca41a38b1b027e06ec5858b27140a025c76586c309d62d0446c84e3051a05cc1e9871b06b62fbc3dd80f901ee211405a872122b23eec38a864f0cda19c434b8577044502d650288db11ae2d4cab79235016702cc05a9268878314d42a18b270a72138c89c84eb1682281404b86c311b6235c1e081730e3615140dd91e516a655bc58583d3246a069c05980b5000a2fbc07b92688a8b2c9c19c8b0a8a8714e429a8a05012e532c0558cd08a7329e429ac4e320e914ce21a84050769049e10481268a5f243c962450d803253f20edc0e50d9a076a285c5d900ae189a27fd441086913de100800e89d31a540b944db804a29ba26cd07f26290ac65b28b73172a0ac45bf40bd876a02f41e744d3996e328c9778c74866f0ce419b89ea89a30c046dd419d900a06721f1c33307c50b261648d46899f108c70c44c183a21582200c42508010a36334828c897706ec055410f8c2a043a258c55713f112b629c88808953047c5f843a382b60e8a251d003161d076e0ed891886e31c4c6c3405586e2015212dc25b1119092e1258a1288ff0d54661440189d21002228c54f1df110e63108e3e883f2cc492441e9841a07a220dc69119e50dae31e954086332dcc1708b9a8493245451541cd8132286c04d89f682e72d5412481cd11be2d541248b3906d62bf49dd8b57141210a48a8841b01562bbc2e48a7d01364fd45a281cd0e622d4420f8b3f02e610b44bf83191a75107e21485ed0172239437e8e0086d728245aa824906d64eec5ab436b88362bbc5aa8249039a1cc41b59151068629f459c8b1d0852452220dcb552a26092659c8b5522a229f459595af16562d548a88a7d037e106c1248b570e3a0d743df8a091152379ca6984eb167e2d1421694f688372ce41248b570852282218cc439169509263d18b54833b06747ce41f58e423b24314819d8cca48b20b3c1670051042e10d93e68127042c6d683ad0125042e210872d02160ea4049410b80de024c2a885a1033a049409a8ead01ea497cab292df0912042c43f85cd03b21c6c5288c0701a62fbc0a0813f1932487c62a419d824a342c75692de812701bc09a8093043e2c3c59c406f833a0eb4037419d80de168c2ce83a91b5a52e432d8551026a3ab47d194250839062e8a586ef203d059e0b383ad0aaa0e9c06186170c3e00940dd818b033a003c0fa85d700320fd41198be31e163c3415f81fb0d861b5c12484d71b6107d60b3807d018506760b380c30c3e185c1d6855504320b2c6bc81f521760e4400a89091225062e0b380c3004a185c1d6823682cf062c7d186e90dd6059c0dd818c82cf059c0ce81d885ef080c228418b8316186c1db818b0632086c30d92f305ee00946d6841b2176075422388ad206a55dc280844d13c5106e0c583190436186c20d80251086278a20dd0ab20fe))) (q (ReplayFast.packedGroup 6 0x1dbc65b81cb0599019e65b807d00322b445308067013202540de8c19067a54b4a5c84e308423fbc3df823718ee0d5c03e82dd1c3e310211bc06703570064568825b046d01f60338099196e01f48a78c7680fb557c65d801915a2298438d836a80cf019ca658c7680cf019c11e802518320b743ca8c4080cf0d54530806719620aec65d867305961eec3d48cb7035602dc03e805e83570aec65d82cb0f761ea43df80671962298400c8ad1037a3d8c6208117239206ac13f813b027e0bf462e42bb8602019c6588a6100322b440de802518320ce426387951b7640a43c08c4105fa045c62e82bb06ad019e03383010b46486a033c067039632da033ccb721a603d465d82cb0f7e1dbc00c8ad114c241d446f84e3196a019c07c42cd80322b44530907511be138c65a950901f10b2e38d801915a24fbc60c42b9823e3fd212dc0f9013232dc2718c19067a1c94530809709de32d40a0911114c2337c05c9437194908f665d82eb183101f653081a9017201f46528c4118862a1211bd075196d08ce04b80f880fb02dc05c805f05363292033c14102d500a61238db51b22369c6d883f30f31007e00c802900ce155400f82cb0e420e44008865500fa18ac669844480fb019c00f80290aaa0b2c1c887210a4e175c00983cf002a559401283a70866185c818922f1efe55544c093ae80cf01f40338dac83f7442c8878352835f12dc1cb4067805206ec784855500fa009410d801f0cb6388439e89c1047a13d439a83a900cd059e00c8716803f086c00f82d900fb030c014401f8376007c01280290aaa0b64a39807d2bda175c11b8ea907e901f601482d900fa00640dd8fa328e604940b382e1004a0b3437a82b91b4901f601482d9037651cc1d3801f004a08dc166807d07ea096c1198be303f606ba170c61f1b59007e30d89b9003e0eb416cc1671b5909560618dac82cf06ec28d801903760b640148555084209540b384bb0dde0b8466842d9805212ec16c855503760b9417885f70bea2ba417b84b521850bc60dd80290aaa12ec17284212b6d0b9683e80e085b30b6421095e085c30f641f78dfc85b306ec01484211e1244aa15cc6c505a508963d78dac83ff0d1c83141c5884252e425c40f985c207140dd80f900be07fca2c8eaa83ff07fc16c8225038a0bc41a38c51003207641728c9103fe0b6c1708c61149a07041ab87b70f5a1efc3f787bb0f5203e402f8c03048e0a048ec82b906160774217873f047238f2178c2d903fe0bd461a82db05c2318452681c106ae1efc3f787bb0f5203e402f8c03038a06ec21794591c6e0a0462840f9803203e2112c2f5186903e65268c0305c231840e081ff05b60b641048991132a076419c83570f761edc3d487ad05ca324417a8c350cea0a0c17880f9082a314415c828103c60c2c1129268882b07fc16d82e118c229340e08c0303b20ce41ab87bb0f521efc3f7842f01ea40c420a442f85b207fc17a8c35149a0b6c0e2827f1f8a472464490352562162c1c9839d191e4c7c640441585fa0712178c2d903fe293417a8c3505b60b8463081c11806076419c83570f761e940e282f1025a005c9889343036a1c0462882fd868e4172178c2d903fe293417a8c3505b60b8463081c11806076419c83570f761e940e28d61068e1c0462842e583fe0c0416c42e185b20bec0ffc1c52b46368c64682d91ec6072c17281ff296d07160e284212ab632320e2cc8d003207640e28c8f17220b64170840d05e24f5c63042f1949a0cec38e89c329a6138ca718c8085c31c8c0e28c8f19221c6400c81d917220b64a1b81cb20de29342068c8111be138c05c8c8b138605046308cdf065255c20e2c019149a07145c881d9081a06f41708c61218e0d5c3df875d01aa02e4640842f1b590b8689d82d8838b0b6420a8c61038a44ec64741c5882a31845c882d9149a0b8402f81c52ae207641a1914918a10b860e482d905e20bf461a8c9105c2300a20aca4d082a323c3d18c8c882b2e4421b871d03820b6c254436b8a6a270a177c34d06d10b6616c8b2f0e9e293463081c1191a1ca43d19437297223cc6478c81084230d42f682e328ce1fa43dd820d1d0a1ea4797921110d2322216cc2d91b5a0bbc2198c8c85b30bbc16c87a308421a7c22342ef991a0bbc21082d926f90bbe64682d922a20bbc63090c1299637542068cd085df29346468dad191e496417792ef085a320216cc72319190b362658f0d07e90a16242906e83130b341dc410f8312168c0dd82d92846006436e86eb004a1ba42c8854f021e257c1b588a3015645c46d190c314cd043e0dd810e831316840dd83ad050a3e8c00c84bb07520eb478486eb004a36b420a846b031226c216cc57705b1141e66b8fa721e90d3e1a79304899717742eb89cf15fd13161a68bfe896712cc00c8a7a896713145a484cb02e612cc25b8b4289972d4ca968729161a12cc5a180fb140e50dc59e8b37080213bc5a744c596a6072c2598b43140e237caad8b37169e108404b897f167a02e420084750cb912ce4418b52895b050404b923123621da437e880909950bbe59782ef192112a604a9357067634243df81a70ede1156789816888374d5c3dc878f067643ca1e0c6790c990efe00c9310870726143928fd88683304c79c8c0a83eb4044605419d955e36920bac1870bc2268400c82650aee) (q (ReplayFast.packedGroup 6 0x4ab42ab925305e20b8487295ad2062004c38989630dda02b482e8027283e066a178c713004a17d42f98e9485cb00640968dc685c30eb416c86a526fa010c17c80250b3a0ea492f911905c2107480986c92a2a13ea170c71124be16341d4859d075a154416c80430d4a1a74180802505c21d842df853d0c9a1c446d6937d0602196c9008bd71b6e36a46c2827d9a9209f46d742e1875a0ea416c925f223210642ce86a526fa526216cc2d924be04d216cc6ad091a155c3d342cb8f521d02003cf83000d0b06160944c85930d1c51642bb806a0e1a158c01f001d048e09193ce85271c7420b8b8c85130c5c1be427f877a12b2131cfa30d59096e00b8938847b10948d641d59bca05ca0d9ccd50d2a0dd20b2c22d0d9d055600f8265030d053e13582648267010c09a411991d21042081d3670a5d02a62fd8136813f0c645b2408593924792021c0430052007c042870d0dda027c1d6925326fa3bfc75d80e11b59027e35180290a9e021499080190086158c389873b003e027c6969035020653f40544103892246dc17a878100323f0c37682fb003e040c8e58a270a7e10d477f8ebb115603c2081c0190412007c6228103036a316477f93e305a5027e35180290a9e0214990801900861bb417d82f50412158c388873b004a007c818809f02323114081864123d20c4c0a789b711061dcc13f823c8207006482e82d30206099208cc0a9253a02ac55f8103929e097204fc6a30052153c04293212232010c37682fb0e76009416d857723961c244d7863f0c82041c54994b4810f0b4c6d2408580861a8c0148025003e1bb436f84510da6465431e85292b1e04cc38a848305ea1a2c95883ab073a5262021c1d5010a027c012801f0a9e010c0d681b10386072408180870b2213f408c89b7026e4b1412f888d011622ba08cc665013d040e02181c30362021404f854f0206046431f849707520eb415d4119804a26dcaa381368207010c2a78025010a027c1c684970c7e070c00f80ab048e046429e85a7020636c46d383f31b69046602181c3010a00a400f8591131e36946a48da71b6a36c41f9816503b1010e2a786a300521cec8e58085013e009400f8119002a010c1c695b321a640c423488eb0b22158c1498abf131e0b244a982628233021404f8155026200942a781b3036e046408f898300fe04dc2ff846907520eb41cf4155810a153c014809f004a021c2c8813121a640c408c846907520eb412d8194810f0214014801f131e0a22042c09f0a9e1a8c014873b004a007c16d864f01ea04ac0968019092604340ea8367127a18b44ce88f502aa021403d808726023dc446e825f109a0ac40ec8b7f06662d920ead0750052526483a80290869027e2a786a3004a027c6968019236e3cf483a82cb003e53f430581d4859b0adc07c42cb9f46027a15dd5490831027e351854f0052027c437866e813f40c4351854f004a164433790750032261431f84dd275d00be6f3890c805300a404581748053153c09285a10d460c0c08e802513921c840149195236e10e42fc8307209100a600c81750dda162401289c9003e0b5c8ac845b0e42181c6b6809f2a1602ac31b802f00510a060e08a16813f15dc04f427f8aee0eb404f843484b74d4c16b85fb2a5508f62d0949883f307040df89f480a317b402841d7817205662f68ff92219014638c8610805b00b4290854d02b2084c0289115003649841c2405180a205641098d4f0ba20d342a8854d0a4614840eb802d1c12165418182c704b6332c83a821303ae382418181f9058e09fc12f826d045e54ac09b8c25047a0a042b7860b01f10a060968017133a4d0a13fc25316de54aa12dc60304de24cca7e8c23086a13ea11ece6b10e6039c23c415982b2368a11bd2610211056611b8523047a04d497f829d02b108f62968051069a148c29081d71c12269c44c420796de081a028c54d005a0144109819d84ca56245f34051833a153411b8265005a08f42a686f91142148c2b48051253a465c102423d8a9a099437c825d005a148411b928704da22847ce85510a4615a42e88d4f29fa372c94e81310a0a05d421a83ab026e12942d5856f182d06762a6825d046e09947ce85092b1208f401694cb0aa215348978dcb033a36b44768c7911564b1211ec54d046e148c016942d04c908de2a6945903ae148429189a7222a0d1c13280510df1079601289d11f1d078e7e381a28357072c44d40038032019c52f874f0006316c5678d350466305c63a95290f6e1eb43df876f0f761ea409f8a5f03820094a69816f1946138c3ca8c3f05ba0a048ec81ab1966007c5478e3483571c7c16e83e3280e1acc65786f70de219f4048c9cb02fd000e52f80670356297c012874f00ce000c02f80910172328c15c8caf18ea07041a28acf182e0ce488287bb0f521e5461f82dd15064842048cc750382019c1a28acf182e0ce488287bf0fde1eec3d4871d0d1a34248968ba501221e5461f82dd177a134c651887d263e15041c9905910d208349088cae80070d14567830518ea1c7452f81c10d1a17bc05b8d09182e0ce489491051c9e1edc2a08ffd00061adc82940038382393c2a085ef05ba479c7ff85af041a07940f180030b0106ae21480f880cf019c0d594cb00cd01f691880f880cf298400c8ad1037a31dc0338c19067212cc17483570f7e) (ReplayFast.packedGroup 6 0x449401f843f1b6202d40ec8b2f06a62cd48a5866915ed0d4e6da8db71a92365c2a380331f0e27fc0de88cb119e01e4035808d02ba035c02b8dad09922bd45b7933d21d210d4386906e80af1084a918b34804b009402b4091804a024209cc02502710d3e0128dd2868b00941a74341804a0e0a19ec02506810cce01283d4866300941b14327804a11f20c8c02503210876012821c82f700940bd4195804a065218cc0250fd90c5e01289a68627009427e4311804a1142090c02502410b5e0128e248533009422c4275804a3a9a139c025290908de01282d683c7009436441c3804a423a0d1c02506cd067e01289d2831300944e74175804a26da0a2c025136504a601289b0822700944d74101804a267207ec025033d01ee304827480e7172407c40578e4e277a01dc03b01fa3e643e58815106a3a82014c18d00e600a403d834d02ea568a014c07300ae00a492985a1003208da03dc7a300e6066c4d0801924c201cc2d080570e42066c36d950b00f617e47de8fc90e2a0eb447b8108814f221c094407b803201cc93085a1222a03b403d80a681db1c840cd8326814f168406e820b075a178a03dc19b00ae1b6c390801900e606341b292610b424454a85807b014e00841d683a907fe36b2053d5490042037203dd341253a066c92392510b2a01ec29885f305323c6431485111afa3b7203dc19b00f601fc19383ce80f7494494e92470a0249849a0819b1e3201ec818898080f7168488a8643089a541c95585f7028a36b42ce8d0b03c616c2039c07303361c8486780190caa49840cd94c928060bd410040738e42066c867801924c2042c059819b003206340c4814f00ae0624390819b1db6044c271818d24a6131401f80192a92498494e8975026a2cd46d680730a16029c03d8365219e009436d83f5244a027445281e30a4613845a640b383365324139408585d20bac0b940578336015c7218f310336015c012808480af02cc10080568167015c39080b30daa0064930819b0386195417a94028167015c2d0819b01d9015e012819b0626006494e926101560d3405980571f76423475986850345015e00c9261015602cc1a6831303360404014805706210c4e012819b00324984a8580b301ba00fcaa483130e4200940cd95ab0aae19a48ac866513be141c0bf40b38e42066c18b86d50166027218bc02503360c4e22c8fba862348940d140b3a19e00a411f40578336015c4a3914729d1001600280b28617066c9124307a22e501a17bcd47115d0bc696083e50b5a4632170d10b12da429c8e242d988c603e201bc19b006d0b260cd8f30852f066c85640d78092035c399429589024942131c19b0c4d08f60cd911e840b025c11e41c38b42433a0cdc61b0376007c4c540378842086c2aa801f03763c2432d8f01006d038e021820a817b3e8c011812d003a1ab41d483ad2a5a06c47f48d648047007405e801f0046160c7d180e2804700741d68023033636b2011c551004a02f402183a9075a038c0b3804100464ce421d9036833754b432d40e3803a038c05e8301004641dca96819b00860edc797830108a5066e0cd858d017a007c012801d0aa21a94497419b803a038c05e8301004641dca9683b71e5e114a071c0bd003e00741d68583017a1a6c1d6801d2a5a35246d8847129da000a05ec13504c60064011801d2a5a3ab41d483ad0aa200940b382d1092636b49a2865a8047008c0208019262202f401184931fd21ab400e952d004a0eb44d540bd803a008c17c8c310c92007c012852b0a621c0a011c01d004a44649e68023026a007c788852b0a4624d2011d3cd2899007601180e322320b6401182e105f200744b18f10803b0a540e1819b052e0b6401180e305c200940e58435017a4ab417882050622552417c8301003e1c7c1648909284e00740938aea817b272c05e42f185b2007c17094c512f90a5616c802305c20be44b1829483870b6401180e305f2070c1a2911923f90a5ea5c819b00460b8416c830105f21c7c4b194c3052e007476784528337066c00a95ad05c21c9c16c801f1de9066e01182d905f22afc366852481c7010400c953a80470b640cd80bd00461c9c00f82e10c4902f634d81ee8047038c3b082f105b20c0417f82f905c2531401182f7039602f418389731aba305a183c2d905f20b84a6283010e3e45841788435074e0cc205ec421298a0bfc180801f05b6138c4b9907f01790bde17882d906020bfc17c82e1298a008c210801f05b6138c4b980bd20fe0b6418082ff05f20b84a6282f1004604c408d819b0e3e4fda071c2d906020bfc17c82e1298a0bc4011819b040a25cc0714205a232256a071c4e305b20b6c00f830105fe0b84a6282f1084202f417c802303961ca4818932d20fd02f62598b0b13f62c0c582915102a229b43df8de706522e4a011c421003e0b6c271802501ea010400c812d0256123c872816702223f0c1d3851f0a42008c071820505ee10b405e946f17260c1c83f84b3160e0c2c4fd84cf16090c1e194907f09660c1c185cb2114e227f45928401163d0c1e1ac87bf0ede1fbc183830b02da379c501430b94ee27a45458a74860f076407c889316650bde21a840913010bc66d694b91bba52e417082d906020be41db8f2f09b20b6417083b70082123c00c811101c6059ca5c812d2686104c4c0419b85c2))))) (q (q (q (ReplayFast.packedGroup 6 0x53bc07c920904fe303203ec66900322a840a084bf0e9e2fdc5178067220e1efc3b7807d0cd2006490441eb8da654b433481eb000508e61958339156108ae0218d26804b066c0124205837a0812114c6070525089e00f8260843f04dc1a0421b803e09920ffc6c503fd06ae8a881aa805b153c01641eb83363ae20f3c19b1d85077e0cd829883ab066c96741d38336433a0a4c1491fd907360cd86248363066ca644191824e33720c5c20d24fd06064ab8a4682f700a40ef415f81ca23c20aec1911021003623d800c82b7108c47241438c8e11e204dc09b0745015e433805705d904e6356821f161e075209bc18b018504a64ed80c2824f086c061410f9d1e1ab2079c1cd03b22e6c04a8a548187007c0dd80f3021e007c0618ead033606ec6f585e50b6e2884079801f1202087a061c0c30272066c0938257093a12540dd8e211006007c6d691ed0cb637942a681291fb604dc18c81b502f504e60cd803704a9049e07980c3003e29aa079c1bb0561030e0dd819b024e03cc0618139264a007c087800e827300640cd8127018606ec0c6801f02720ac41048dbb02860eac2068cf71a0e33e42a5804d25260aea0a1cde5197104e60dd801f0272082400741398376007c5a0810f821e262a093cdad006e06ec0cd801f1c420064055812707d20f9c2db8fdb0272095a093cdad006e007c3b383b881b7180ca0940d79a8e0b82069c2e3112902d6a27834880ef0064135407581a601843f9842a80d7399470683b480af07044f9405580aa1b140218029008e007c00c9261253a02aca2c825d00ae086403a832326b206d40358d1d0e462f04a95406b8432516472194131a5e3e9202bc01f00aa011c00c80ab124e516494e802900ae390c0359083157e0c0c697814280af006494e80550d8a010c00f8d9d00ae0e249f081ef05862afa02bc019008e09ac014830303561a2403b4055808e007c0c6801924c24a7497a805500d6015cac4825d22de507c1228d9d0a520c0c1018eb680f3133c6064057808e063400c805524c2010c00f82f500ad01de612922880d7011c8b14057ab12097439c821880ab011c8b18057003253f40358055060621a4333866122323cbc384406b808e09aa02ac301031a00640d580570086011c00f889b00aa06b40d88713231e1a044d183b504f6573c33684a700d5015600c81ab00a901ae4c0885104a1015e00c81ab0d1201560148c252a55011e00c800b808e0824a7e800b042601540218d491b4e36dc6c288bb00961d1a02ac0470016168494e9549007e49441d683a91b5a1194a7b865a8017007c0058db524c24a74a8580ab29fa011caa4912500d6015410c8075007e08246a48d911b6636ac6d081d300660dcc06c90bf24d236dc0269253261e121c6d4843f1b6236bc0ad8d4480ab0824123801f04ce36d46a48d911b6636ac9a680330f1a3e843a58823251a49ec6d483a71b59002e00f80571b6a099ca858b6f0156011c2b694fd030a08241238329011a007c6d38d911b661e1c6d5897b00aa16bc6a483f31b62133445c800a80eb3d5ca0e400b8016140a02bcf7d008d01560c28db51b4e4bb47c9404f8352483a023c04f00aa53f4a8592611a92011c0218db700ae369c03a8d8510c621b46d040759b4e012c0218db70e8e22ea02bc04301564a74930801f2a9244941d483ad052a36b402b83fe808f02aca7e8d490066542c6c8804f00aa02346d98047007e56b46db8181217e49bc6c28da1200236a2023cda708ea369c00f8db51b6615042d784e3048e0ca4423800b8f9e1d343e28fa1001634640008009008e01240de81eb0455013e02a94fd0156091ca85929d24c2007c6da8d49009e36dc02192530ada41fc6d38e05269611d43e287c90fea209c9528dab1b82279ca19404fa9fa3524a85929d24c2013c83f8075224a369c4368e051b4101d66d9907f00f2049c15a82bf0ef63682027c0ab003e36d42a3864f29fa3524019950b1b2216bc02a824724c202d46c2807700d601fc6d580751b5e057406d86330752013c6d4407586e636140258d49006616bc0e980ab048e023414a8da728ee0f7403a40778156498412380552a163644a7e8d49016a3614025864f0066007c6da85af03a64a7404691251b4e51dc1b7815d02be36ac1ee807700eb4a6c9cf81d90f8a1f6c06b873324f203dc3b181bd00ea1e1c21384c882bf496c29885bf004256d20aecda706de193ca3b8d85003e36d42a385af03a6091c6d7863302ba1e343bb81e1102636ac11c849b00bd05766d387cd057502d62bb801f1b6a16bc27182db03ba445443195010422099c6d082b50f0a22dc3da879f0f3a1ff43c588130452089c6d5911b00d635cc8f184cd1b5d015e2a8803f222a218ca80933d0612167c38883c129c90156a7e80ab048e542c1948057016a5524892803f00d610fc02a414d81fe0eb46d683ed1905015600f8db51b6236446a48dab1b2e074c019837307c2076407c815f02ba01546db8547089e174c26188231f421f6c06b8e53045249e41fe926d0be21e5c3d982a703ce0c3202ac0331b22074c021848720fe36cc4f38daf1b52036c2508054816b007c0c28db11b6a36446d383f30b5e3e4a02bd4fd011a0d4c6d8814d1a9202d40ec8b2f13fe06f40ae849d008615b402b8da7063a0dda1a9d4fd0156091ca85801f2a92) (ReplayFast.packedGroup 6 0x2e3c2f6889682a7039c8a8801723c204443868284828345440ec82db0f4621dc59684b313fe4c7c3f887c1147e544c0404129825204ec1f28daa8277049c6da4129825214340938d04825314340938cdd02520eb492f95228253072c3d180231f46143407f8129074e548c6d6848f21ca01ec1eb852300ce34e4230868f1a66296c4bf8d1a825303fc7d1850d19b633a428b816719c1047e98d84092af206e208bc0030d59020600c811701f202040348c66810331ac0408c66822f220c63340dd8126037207bc0f702d102b600184d080e316bc038803100ca49a43a287491f42147412582871ca50206346812918c6047c8a881d90396237c63281410e4650dc62f955b084241d427187a318d202b432b8081163e39e42be8ee5106220dc42287b52172165ca879078810345440ec80fb0252318c0d5811f14861c8ca1b8c5f0172556c21081cb11be319483a84e30f46045c63481271b8625bc4b88f63185642e416a90db188e04ec06a8095170a0d1c5cf8081044e48e45e18221095e45d41c9844a827719d42f681410eae1d643ae87790ed61ad435c88370bda183c308857b0af242747da4129a2a201a425b8c6a822f31a438c8c6b18ce006403440eb824e0094a74819f27f501a60758729015e50dc0fe952d297223cc09d812900d2116c0a981172a59054e0e58bbf09b504a60758729286e07f4a96801d11e604a209dc9fd164229c407d813a8253116c09480f5177e540407189fd164229c409dc40109de2c92094c13328ed03ae22d87292a5a50dc0fe88f3003a2c7c0758bbf02525404071c0e3025f060c6d34129a97223cc0348bbf022d01a643490a100d2241208bc01d0e520ed473294c31a2d03aea96801d000651da057c0af17f502ee05d80ac815f072c05d88df015d02ee3d18bfa815f5574056ca2917f22ff45f98bf515162fec3f8875f22a2081454e409d8172056a048c047026902061a3918280fb08b412e402781c203b457440258006049c4be819f2989000e38f802500fa04a4001819f0ded000e03e8043026a01f40218081001e079434c809102fe198433380270e3e1b549a080af02520094001866900323f0c00b80bd04ea0272040c5a300fb009403e8645000501f60f28025000619a438f952d017a030c03e869b015a020437b86c3013b3a6c15b40818cd21a6c10e8091002e0b9203ec669004a079405e80030cc2486c82f82b6804b198433380250da61ba4376871f00fa2ab400e817880fb1984333807d02ea1ba43768669003214a42de8081008602741138f4b00aa498473282ae813b010c0be4081a70a04bc12e800e80fb020438f86d31b3a1c5433e867b1f1e01f421a8505017502063698d9d0cce1c7c38a81890cfa01f43308669003210b428083c5010240a4aaa4081a0be04d203ec07d0dd21bb400186610cce19a40408133003a0ee2040cdad297200741dc841f02a60d6c0ba8b2308cd01f6075807d0a7e4f4400c866901d63f0c376872b0cc2199c03e8081004e1c4c36986e90e3e027413294f9015a0b4c6188153064103ae330866700fa02040ba952b0cc2199c03e8027010200740ba87130cd21c7c27781cb09b603ac81a81331e2901f63698d9d026a1b4c38f87150cfa19ec7c78d9d0cc219a400c905f1f860074814807c81770074814806a80fb399403e40038006045c0f5871f01761c543348f8f1b3a198400c867b0cfa007409a905f1f8640a403ecf971301000e08b81eb0e3e02ec334874f2a4a01f40018c7505ba30fa001c1eb0176367438f8715003219a433e811702521bdc045813b0cc2417c7e18d1f1f1e05bc7778ea51dd6037c31c81991dbe57047ef800282df0064334811715a504ee0f580bb02ed045ea96871f003219a433381eb00fa02ec08b86ed027603e427784e302521c540c48d9d2a4a072c00e816f110a0eec9628d2117be0b746138a3d187a2aac6149511223505be1988636827708e411a8336822f07ac38f80bb0e2a19f4a9286690e9e00645228abb185a31c40de81172a5a52e427780f9084231cc0a09437086631b403380b90bda4f2a05dc0bb09c654b433386610cd2020400140bb8cd2198433380810006095412286690e9e198433380270102019c02f81750176291463681bd016e109c09d80d519be1d5c09f81410fce31246398ce309de39f209dc6690e9e02ec522823304a902ee12a82450cd2198433380270102019c02f8175220e1efc3db876f1ffa071452b9175044202ec04681270cd254b4a5c801d0dda13bc07c9429110902ee0df866902de02ec09d8a412a5a1bb482841c584aa091433486610cce020403391070f7e05d411981c51fdd095612286690e9e1984333808100ce05d400c89f115762b3490981c10e3a0d74a6987bf0fde338c1f280f8848b19a433086670102019c0ba807d0e9e006412289f115762b3456780f9099e0b744798aaa848b0ca4334874f0cc2199c040806702ea049c03e833918da000c52288ab01f20914639407d83d619a43a786610cce006438f8aa1145e2fdc03e832906760cbc5b38beb046a05d40408127181a019c60b88ab01f23054122ca87040908d6a9287151a4208d40c4407d8cd201f460b41e58cc2199c012c08103ca009203ec66900fa3054277952c80fb19a43a78bf7145e006455086610cce12fc03e808103ca)) (q (ReplayFast.packedGroup 6 0x441a3834d06a20964123804711a631e47568dad007a4fcc7f48900807b006c63c8dad1d5a1db46f2886f075a240497f80a70e260682008c0a1014600f401f80150022220c012808d017e19b43328135206204cc16d8055018248ec27186d30dbe3c540bc83b9162207bc357842112ca0b0c08380b28183006c050803d017e220c01f813320621b0c27984df0b4a54aa05fc8830142028c01e803f002a023400d849b206204d406186f909e6009405f8d4b05fa0c0c804892b09fe39fa05fc01b026a0b6c06186f909c600949e18dcb18f2532c059c01b00ae02bc23f87bf15662a8c7f78a328143220c06180190729025600d952a8127006c21a405988ca039c1994051968e1f82026d42726010126974952f20d100a61d48ce48043000c2c1401b8e42006c02c810b00a200a466880191789006e02c826300420e9c085830b03621c542f985f503a6013402480510052066c7b88ebb1b661c1ca0493bf003602cc10188ff166a35242208223217e0c7c6d8405980420eb43968021009a1c846b685f3075a334c0768dad0aa201440c380430052066c5748f711b6e4fe4a0493bf060a004c0a290370912116c6d08f45202e3522010c19b009202840148cdd0042042c59a802100920ed404a907e80430134021819b014200a466e8021025e03e2028c0a10052066c0288cdd01260164028409380920064014819b02160c2c02881e70e4205ec00d80b3017e334202cc0a10052066c1d68d1480a310dc092802903360994194825f0102013416d8dc306ae1edc7fe8221009a03b43d1833503be1c8402485f9032e079c118871507ea1a0c193404d824a012455a805101260284024804d00b2167473c404d8336181c7268e491cae16b4026405980a2024c1da804900a2016406e809583ce1dfa02cc05101ba016402480930211014605080510052066c04a405180a215dc14b804900a2083c2744051818202840cd80cd075a0142066c02903363372060c1250182024c06e8049077208fca6a40c181da36b405080290092066c68791a50181032e1948024814303b405040bf940a025c53c40a18baa028405f40c18f46342a05fc0290336097c27b40a18032175409280a1299e52ac8e082c9033600a412f804902aa404c1ed88af07ea1c8418a40a1824a066c2ea802904be0304050804302aa0f6c39089670d9624443678ae9174a36b42ca83ad0c32076ca3b40a1824a01240cd85d50052097c06083bb0c0e098c21080a10e4e387c0e691df20fe2774572887715c22b6c19b82a88143098c21081250092066c2ea802904be0b6c0608607059217e422b907f13ba2b6443b8ae102e602fc05040c1818200a40cd8f70818303b42ea406389c637a2024c0290091013601a85ce809301242d081e68093066c6da80c10092018c2ae8da9074e08f2024c0630a82032c060823d0412181c2bf83a7103220843e9874b019a08242a0857f10421d2c40c87db0fa636ac6d48049009a0e6cabf84bf1a32127c6d78d490912188a066ccf92afe013467f8d1902ce331a065c5a101da086410081b10e420734832941100361e82060c5a11ef9025672b8cf307ca3932047c00301d501b600c8abc80c716846d9405181fe3a82027d203035e12e2024c3e5078500068a8812903b201446e18081000204ec16d80f5009e519c3dd87a500c60124123824f01e609240a082b280c70b6ca3387bf0ede15dc8a881d901ea1ca4a5c952d286e108427188d50fd2427c2f38c4f03c6404a024c12900a202048a881d91b860b6c000804f024e010c50085770276018c1bd83b1084210b446a87e91312321c60087050bd217ac024883a809f45440ec850d08ba1e8c529808f012a026402780638756556a027c08122a207646e187a3076210b4642804f00c623cc8e98ca1192a12dc0364063841202048a881d91b860b6c3d18c0906720d5c3db8ffd0f7e1dbc07a8303187254b48a184e3179a05b484f8c9b02ca315a028c50d000211740218577027604a409387a305f60bfc806958f0756018c0288da70b9e16b46d54063848e3dc46a580c080a30dec0288da700721f141458daa80a3403421082ff05e60bec0938a0105b6014403181730e32369c06581d680c70b6c0938a0105f60bcc17f900d08420144066915103b2023c068805d00c626b43b68c3b02a6369c01c87c50e6604f408a82cb0505054e33886772332325a031c5ed0e323b940eb8831106e16b43c188450fde4c7c0318be102a619c43399199186d054e34b81418cae01b644180f880c71c6433a8f9f0d2e18c42e9882309820842028c87513fe28ec52a8a2b0e3219d477288310f520a0c03682f102b1013e16d84b306020bd402840498ca63ed2000c031076a0e4c1dc842d084204ec8a8812903b20b6c3d1814104120c0417a82fb0102370c02782470002023c028815117721eec6008989131a30cc64387a90cea0122028c9a5135230246508c39254219d43dd87a900930a0c93480490096483a000c0311496294c00088d50e92018c3a892c11cdd013e0ec80f325421eec3df87bd0f521fbc4168051149645040274051812a033404c931d171d013e5258a53147601442f681e9009e100a0a0c3b507260ee4216842122a207643d1814120fe15cc3bf93771d620bcc47980811b86054c079815b1b66025440d415b8132) (q (ReplayFast.packedGroup 6 0x26c02880bd0193009c6d640bd8dda1ba47a0409b800613e42779151013646dc1e88e2b0269026e27784f90006032402184ef00a21b7c37686e90135006e00d80bc8047006c011410b803607e2084c01b023103fe00d873a81fb006c48040678036019a076c01b0965013e00d804e8133006c04c40eb80361fda074c01b10e1038600d8c7881bf006c32d40dd803621ba06bc01b1cb9034600d958e819f006c9e040cd803647b2060c01b212102fe00d8ad4816b006c61040b3803631f2055c01b17b5028e00d8ca081374b148a8900d0a1e06b48288261258a364c00d89eb013236d46d68f550c122abc04d8d0280a3028c00c80510dda1ba405a80ab04563aec83f80b2816b006c0518435080a006403286ed0dd2053c12e85c306220ed2059c21915d5028e03281ef09de14143ea80a3080a12ac4aa81b88147014437486ed09de4b1412e822b1e82021e83f821915c600fc1da407b80363b5421a405180ca07bc37686e900a213e4246801b086a242c09985a480a3006c36f86d320ca019400191b700a246542998003236e01940f786df26361b4c83284ef0a0a4b141e5811f1ea60b3c10340658036101c043942880a3155cad680fd00260572022c50d00433e8c01080430769008602183b90036011400f807b00ca005c0288043004241d469b8baa80f7006c032807b24724a3c1ce808789de10d203dc019008a005c4f580510dda1b7c8608da5028e36bc22f8da680cb0064028812d0086007c9a18111077e06d477180e71b8e000c43290d70e161c3c03286ed21820994191808680cb182c16640518926010c1dc849300ca117402892fd0086122c248845b1b6236cc6688daf1b4e368428180df0f8a14643fa8dab247a127c46440658086124c248845b20fe007c305840e80a3007c249849108b611746da860b1b4e20d43e287d31b52010c2458db32afe36ba026c55721c9011600c801f1d763dc4095807b0e161c4c34d812d117a1bb41388da71b6211b407c801f008636cc03d87130e161a6c45e8ebb0dda04ac7b8812d04e256746d3934f0f9e1d343e287f51b6211b422e804d048e122c080804528660194028907e80f704ac096807a80a31a6c37682c7168e014425380cf051101ee00f82471ee23aec4a8817e806f00dc68183a9014500de03d80371b5a0e9c051c38119f100de00d803f084200dca918c9c80f7123416c803f8276028c01f80a119a2028c1f280b307e236b46d7807b074e36a2059c7611b5501ee00a80b30a2e36da00acfa31a92028cad68015007e028403d8cd107ca36bc6e08daa80f7006c051848d007e0284231806700f636b41d38da9087a3342050d253014102ce6d9803f81460eb46d683f119a2006c92983a9007e0eb46d6925f0166011c0c994492a8e4a742328a348167006c929803f075a36b42a8925f04d624ac0e389c48147028c2bb83ad029a36b41f883ed016a3402051c0a3016636b41f683d71d0e02d600c954881670e9c6d480a3014200fcad584871f4635241c08dae814733441fc8db0814304e403bc04700ed00de01b80898c1236d2041c0470a1a24aa029c0a1003202ac22d8053011e1214247868d08ba369c6db832d1b5d014e0518019015602cc04480a101060ca402980b509ce02ac22d80f3149e341c67f8d010c66123c73d8cf6816b02d40618db501563dc49628cd11b560f9477640b5803627ac26b80e11b5a10d41d5951d178a285c5d78b5d016e3a32059c0190156368c668869301e5028600d80a301860064055808312e6512405086e70db602cc6d680e10cb6509c7b891c727f2386a050c0a3018636d400c80ab01421262059c01b014610d41fe8db7289225cc00c80ab0106014c22d86e701660eb41d38db319a254746d4868f257603cc3e987c312c635ec42a8f1720fd02ce05180190156022424d40a380321c8c27c81272296172a044c01f1b6a014c00c8089014212243058cd1014636c2050c053003202843be82a307f2028e77684d6814340241d9839d0129022600d8053090a25cc8048fc507660e7427f94988107049c37c93731aaa00646688ebb1789014e27986c300a62c6406186f880a7049c05984490d8613cc365896725c21c941ed81fb0106028404480a300a61b3a041c01b12ce1c941ed86c309e607ec84686cb0166112422180a10112028c3678c31001e4cc408083c7055d014e61883db0032015c194864b14c604b40a582770106509c00d80990202068c0298925076a15dc07440b38d8613cc90f84dd07b606b4392836d003e259a051c4f302ce487c09380a307b5022627980891eb6007c37c40898d8613cc04484df03f61b1c051c72512cd0226050801909e6035c96b85c30112413414e90710686007c2e5812d242a0402050c4f3014225cc49592d70169028605180a11b4d028e00d84f312e624aca248a8f016a007c15f82c31a521b2c4b392e1113a025439283db01c2055c1c58dad06260eb41d38e06814313cc1bf849c8123337407c40558abe012c3978580802300440238011007a024402a8883069a2c3c1e98da28123006c02a80910dc21b549a094d881230d1c09a801b00aa21bc97f829c80ab000c38f95d92892057c14e403d9106006c008803d00061994336834d16160154181804320fe0b1c0bf81751a85015600d8564807b0044048801b1106) (ReplayFast.packedGroup 6 0x2a8c0868105007a303c1028c06807b02d4301831b180e106c5b54037946602d402680af02a21ef441687bf0fde00ec3b6871900322a8c0de802b1616225c2be805d051a3f9c772860d0bd617a42a38bbb001e00dc6038097007a33ca01bcc0f0eda24dc60b823b08e6194401b8fe50fae3b841d68ed0809b0084ad18b6a807702d407a80191546045c2c685a30b322c2c0078003004a023c70f8347043e138c5f28bed015e1c740694037816a28cc1c9839d263e303a017c02116d500ae00980e0804700fc66e4013805e00ac16d81270042004c07a907509de138c441955b22a210b401b812903b2008c17d8f63060202040788dc30075008e83a802b0026556c277842d006e04a444180f922a2076416d802101ea1414271804d00460bfc03480cb1c563f0c6e183570f7e1dbc0b8816d0002096c5ca404d910641d401580132ab613bc2168037025203e40178021009a532c5b28b9b0cae36da026c04d060600aa026d0750056004caad84ef085a00dc094915103b200bc16d8127004203d4271842105f23f540408dc301461efc3de876f105a427c0628b9f155e05b4629403b81462e7c3df8aaf0ede05b484f8c52806f1f544aa87e0805f004c022802b824e0084009955b20ea00ac017800300a21bb402683691ec614fc1328923014d00be017802b0042004caad907509de141444191511c5610b46dd8801079a3ca47b18ffb1d5a51a40c880f90eea005c04f402ba0ea00ac376955b002610b42778505110645440078ffb1d5a29241779469226a38ac1688109079a22640c8877501f100ae015803b0a6e00da01dc01314921e0201bc02b002641d429f802f024e01fc1b4802122a200dc13281f6806f3d7c5578dcc805700bc093801320ea01fc1b4872309de00ac012888322a230744508f9d1c56276440090a9006e22647af8aae805f004c44191511c560b5a015d53924721afc3794013802641d4aad850521a6220c277911928d21bb46ae802b110600fc07c402baab641d42828131002600ac665842d09560474869888309de4464a348135008e1bb40938d7d076a03e434e90f50a620f2c66e402baab641d403280130dda049c2778505110600ac09a911921a6011ca348d7d012100ae83a80130db6556c2828723075a434c0989031023604740158f1b00d600ec017406b881635fa01dd0752ab6220c00e813500260d3457b82090a0a04c408e834710a600ac0238f4521a613bc88c946905b60eb4376803b1aba41d427784e31106556c210842d01f2019c50e8079017500ee6a88d5924de35c41c08e0e8057004c83a955b026a011c1d6801d024e00ac1a68af7043209bc12f402baab641d428281310236434ca4b83ad005609bc017c021010d00aeaad90750a0a220c09890d30c0217f408e84ef223251a40098135008e0b6c03287130dda1b6c194812709c610848a88273071e3b9c32691fd0686357407c840d19ce01cc4f58e77170e00bc50a4013aab641d409384ef0a0a138c4419151004a00ac09a911921a604c4818811d085a01fc03591b724a656b401d801320ba053c1218d9313d619ac04e80c701f6063a063c09916ea2e745d48b811b1e2e8a04eca970ed901aeaad90750a0a220c2779469024e1c8c8a886f31f3a031c3598d5d00ce027407c402b804a01ac01540c581322e3c5cd8ee515c500aeaad9075024e01fc21684ef11061c8c8a886f3183a00ac16a814280571bcc3598f9d00ce03e4015929d2652372c04e407fa0ea556c03f806511420b12015c02b189901aeaad907520621414869888310ca04cc035402b910a019c379802b0d660aac04ecaa1145e305404e8c0c81474a84a3380a2807706dc1604037818a221407c402981320086123818d004200dc01d8db71ee236d408c8d4926c601cc0148da7125a21b44708da0805300dc01d8021022a36dc7b88247012a03cc3478db3075a00a2079c1230032091c07941238042091c01b803b1b6a04649b1807300a635246db868d011e007432f4119804200dc01d8db700320464346874f003621846d38da108e64b6451c4119804200dc01d8db70032091c08c812300a6092466841239b6a01cc2398cc11b4d04660108db70032091c6d9868f01e703cc6684115804200dc01d8db71b6a0064123955b0d96220c039936308e611846d383ad00360e9c6d980490d1e03cc67f403ba212030a01bc1271d75008612380211d76430c2a981d48043049c08a80430042352400c80030dda022c05e8db11b4211c406c80371b4e520c01d40378962058c01b8cfe822b049c29d86ed000641d405e888880e701cc0334111807e0faa087c12304bd001604b800516b502f601f860a8137006404d80bd021354b40e5801900064d4c01286db1fd2043c7568135002e4d0a05ec0ed00ae28145938a79011e00942718329220a1efc6f38b3481371084a5c80d6800f16b495280071f2501fe03f809b24a601441dc409b80fe02f42798003236e1b7c376809b00a21b4c3748111079e0454084863d023236b40668027073a364ca6f904d119a06ca084c10902330ebc06441158dd21bb41324111878e037c6d6407f817a13cc00191b70dbe1bb40a484d50136014436986e9249238ec320807f022238ac099411191d24d64a0d8dad1b26009a03fd25300fe04241d840bda58a1bb4374825d258a)))) (q (q (ReplayFast.packedGroup 6 0x29e459a829f00c600ea014c0131409009e00980d71b590056010801315d602b40088021002600545d58019005600a47a690312232009c1ce8bd1184a0ecc1bc82f7020d009e0108013004e00da017ca15170e2ee45ce40298042004c00a8bab004e36b404980191c563d3c00980271b5a030c1ce8bd1184a012422681670e161c3c38983b51c761bc418b807b00462e5a00ac029004208a400c801300ae00142f7802b00a6199400a804509263ab44c582150aee0c5c0ee802f0c221084574804b076100be2f7882f10723ff43e09053141e286c1759466802b00ac02980210026030c6da813500863df400a8b968023004ca65912700422baa002c013000a017c5e34005802601945ee802b00320bac1aa8057005e0044511891f12362a645e5871d0852001409e81510f7e1dbc19c871d0852025c07b800480cb0044056806480bf0084009801100ca0becad18b5c8023004c1048011299600845ae402f802602aa012c2f3039204dc43c825f00ba04acace4011802602ac5e5803b00d607042148011004a0ca488287bf004a0ca400c806b153200bc6f3401180322a6401d806b03821c740328021230e0d7c3df875d0ede10a4061809701aa2d745ee81a7051a004402f847708de05aa035c013144501960098afa80c70ce4015404d805604d42d181271b6a00842c6804100321d3c04d803b0416369c17482e70a9200d4031804d19e620cc3e287cf0fa601846d683ab0126392c1fe85152571018e01088d3014d013e027859b069a01ba02cc06d0075013e0098041084203a4093802b003204d406f80cd009e094c10a88d316de411c4768da305d60202027c0cd084201041d880e901be0e840278317024e00ac09a801700b20bac031821500ca3f5403581c3051e0204940819080cb036c76c92671b920d3a031c12704bd016668682a0809f010421083b1026a3ab400c80df009714c4020839d01520f241e288d30096213c97580f90a0246dc439404180ca168c02c83a9075a00647568135008236b40b392b100e201cc02783bf00c610741b8821480e70eb402c813500e236b409383a90aa2037c0ca8345091e4f6a038c01905ae548c2478e2a80d707d419e406580b201ac032806f807600ac036c0851b45019602c95a300c901ae02c806e80d3548c04a4059875a36b403b8069008201a40b383ad075201940218551024e097c81b848f02060164a9180de80d301942a8806901fe049c12f82650056010c1d48db71b5225cc6c288e104f901a60218065024e0ea41d6855100d20e34015808304be01ac0b3848f0206551402c80de80d7049c035801301bd01a62a89565075a0ea4021855100d20ecc4b58da91e9608946ae8daf09422972034c04300d101ae12f824d254601a64b9802a80cb004c1d680210191018e1d6920080bb00ac4b988911255014603d811e809b00fc69f404ba8fe040201dc013009a00845c48a47009600ec2e68c6f017200940478329068e138c625813f00a2337a01dc02b009a004c0108b89009600ec15c8c7b004a387c0478347185e312c16f830703010136009806c8097004c523804b037a01b2025c01300da004c63f80cf009a00ec2be805d18ea291c025909700ca31bc7728831106e21143f7931f0726474c8cc948b0ce2018a032c05d002631d463f9097019e013401d857d148e012c612839d288202043388c2f29161e4c5e38f5107760194424806380c61a5a032c09709d61dbc3ae87e501aa0fec0d3847502d5018e32b802a80bb004c061802101022e24008c011004602f400884f300b900b601680c080bb4b1412f4051812e0202026c0130165012e00980b30026291c21480808077004c593402b802600aa01bc0931b5900be271808e805700bc01b82db2b4602bc51981c1016a1c7401d835d0f7e1dbc603803705b600ac1a8834715462fb404b813f08a900ae05a80af0e3a301c01b82db005628cc0128ed9230e2c2c152801917760c3c551403b815e00dc16d8329004a3b648c38b0b2052006409a8ab3002e085429b905103e623ba01bc03700760bec0108b6b007602d40158a33015e1c740a8804b177601345ad81a7035202e460791cb16de2ef414d81dd04422fb45f282bd00322aca026ca33180e025c00c8aa28097013451980b5015e05443de882d0f6e1eb47fe87bf0eba00845b5803b041200dc0158937127617bc8f3880b20a64d6c11085410abe012c046822700e228cc04b8351154501360618db4807700ac6d6802116d6532c01d403d87fa025201dcb6b016a28cc58580370056030c05781510f7e1edc3de87ef1ffa20b401e8bbb00760e4c1d3931f181e1014603806319ba13c455191cb1bce3cbc15f81ff156500ee51980b500562c2c05781510f6e3ff43de882d007a2eec3dd87a9038200ec46a8c0f150602d40578a33161605443dd8783042100ee01b80b50afa08343b682f910d200ec5f2403d8bde202c1069052806f00dc09a403ba422306a01bc0b5005624dc49d8a33003200ec551876d0e32013405781510f7e1edc3de875d1ffa1eb44168037041200f45dd85ef016e202c8f3905326b648dc684857b0af2012c04b8070807b00dc1048a33016a013405781510f7e1dbc01d876d0e32006455180f5005624dc49d803d182e301c00284eb027a05aa01eca33016a05443df875d0032) (q (ReplayFast.packedGroup 5 0xec011802d002236d40718da71b6e009c6c2836f006a4d2451887bb0f6e07440f087c5016e1e947fe82ad0c6a14742d485af04d100b6011800b02560c0c00b80050086010404680490242485c3898087010a039ca0a87fa804700b4002400b8032001402080430016082410981bb140200760c2803724fe3612005c00b000a1a34021804103762804a3b80370f96201c25e400b8056001400580431255002e0028043037600ac181811d1846015c06e80d112e6139400e800b012d007616d803b0102010c020857728ee446403d85e7003a019c22387e8803b010494f4005a996001408b801d000a006c1808045009636cc6d38db71b0a00d40c591ee803b04d400281bb1b6a36cc2a08d4905f2131c346800d801a3cbc1da801d011d00366d9907f00aa3612002c0050056466c0324007817a014401140059b4600640038005043209441db8241037636d46d98dad007e18240069549014201e4034400d837636d41238cd100c2526a004cdb31b524a343a287d32b72024a002c0070056002417a82190376011c12e826b076a42cc120800500e6085c096899a8013001c0dd821b0412091c6da8db319a2150401880031b4e0fdc1bb8009039e28dc6db80450dda520a001c3a71b5249bc9468db70e8a0114001808b0fea22e4a194007800e00ac009803b001a011c0dd8db51b6636946d68609067202fa006c007002606ec1238db51b6633446d681110c1200f403a4007801a00ac210803b0376091c023825d04d608841da8db51b6636946d3839324ba017c6d580051b12001a006ceff065206ec0158013007601f400680f5008a00e66da8db319a2009c6d38db70f7600e434784730f4a1f2c15688170c6a4d7a006ceff03760c0c123845d1bde36d46d98cd11b4e352401c800d031636c437683de80fb00ec1d380271b5201f43dd80f502ce1e9415682b31b5e20f41d2407d860600fc6d48b351a9236cc83f84a3057e000c6d088b91b5e036431c8198800b01f4002404980920012012c267004900461338010802b099c00a409784ce043a04ac0b1000902464638004811b2a04002408799920012042d1e10009020e4ae80048103472c002407f8226001203dc27b000901e639a800480ef07c4002407384da0012038c22f000901be137800480db09e4002406b83da0012032c085007500be1c9809917560e74017406395ce026202fc32b067203aa025c01b05f23bca003c3dd000d012615f80e5008a049c00b91e1077e3c8c4ae812d0e1a259c2184003800612c201bc1851b4e51dc1c340298a1a3bfa013c35706b2042a008c011000a009c2108029016e0064009803b01da) (ReplayFast.packedGroup 4 0xa6010802b04120e646d18215005200540354009830a0022000c001005d011e0008062802b000400a403f8002014a01ec001050100de0008336806b000404c4031800227aa016c00103ed003e000800e805300045bd402780022baa012c00116ed005e0008b82802300045da400b80022e6a002cba500030004ad18005000200640dd819c800b00440028001009a01040dd800b1a561bb40458db51b4e0adc2a482bb0f8a1fd400b943280170014000804d0082369c6db803523de1f3c3a6802b001608249468da9002f0eac0278dac8023000409a400b800a000402680588003002c17f802b000a010c008801700020efc9c1834d00150006008802900160bec008850d00220014068800b067e037497f8001020a04ac22d80410376010c5008da705761f143fa87cf1b6a0d841a58017048e097c668802500e202440308083020236b402d83ab00de50cc07780fc8003002c00280412296403421684ed0a1a0f2c0008cd08023001400582fb00860374179805c8017002c0148019001600ac194800501ea010c16d804100221a342d1803b1b4e36dc013803508e61eec3d28a390559004600280110426082400580410376010c50080239b6a369c01183f70a1a3342011cda7200a3612008c00b00560ca400280410376010c50080f505b6))) (q (ReplayFast.packedGroup 3 0xdc6d28021005a368c18182b5008e0c9401f8d85058e4ee404a4003800200840168da3003e36d46d985410d1a0be4001800d1a91000e0008021005600b46d1801f007603d428680450032006c01b80388003004c10480c300520004020804304263f74011801c8003006401580c300520c046d98021006a02246d680010a1a0114095812d1b6e00fc34780070015000601080310056030c0148db3006a02246d682091a9200cc07d800100063694135816119a100060618db5005244646a4821904120b6c1808db3002a01dc0108035011236b42a08da700124d2c05280010f9236dc413807f046e4a9403685c31b55) (q (ReplayFast.packedGroup 2 0xa448b18017065206943278657007e0012004c00f000f449c0004003804200d2000c01300020084015802d1b46000c021803f1b6e01046d384730009000e0008021006a00ec015802d007a519c3dd87a51b46007c6d980891b5a000c00c8031006e01f46d383b5000e03ec23982b2800f00ac00080190076) (ReplayFast.packedGroup 0 0x26000c0008021000e009c3a780110afa002417980250056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35660 : (runProg 6 (evenMask 217) (s35660,get4 s35660 0) p35660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h18 h24 h48 h68 h72 h76 h82 h88 h90 h100 h102 h108 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6177 u18 18) u24 24) u82 82) u88 88)
  have u95 := (R (R (R (R Z6178 u18 18) u24 24) u82 82) u88 88)
  have u47 := (R (R (R (R Z6179 u18 18) u24 24) u82 82) u88 88)
  have u111 := (R (R (R (R Z6180 u18 18) u24 24) u82 82) u88 88)
  have u4 := (R (R (R (R (R Z6750 u18 18) u24 24) u68 68) u82 82) u88 88)
  have u44 := (R (R (R (R (R Z7210 u18 18) u24 24) u82 82) u88 88) u108 108)
  have good : Claims4 f s35660 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z965,(R Z4777 u72 72),Z965,Z965⟩,⟨(R Z2001 u47 47),(R (R Z5551 u90 90) u102 102),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z2850 127),(R (R Z7274 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4024 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,Z5076,Z1236,Z1236⟩,⟨Z2167,(R Z5789 u102 102),Z2167,Z2167⟩,⟨(R u127 Z3056 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,Z4296,Z484,Z484⟩,⟨(R u76 Z1440 76),(R Z5223 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2396 u102 102),(R (R Z6955 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3237 63),Z7710,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,(R Z4538 u48 48),Z708,Z708⟩,⟨(R Z1733 u36 36),Z5356,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2671 u36 36),Z7150,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z4806 u72 72),Z1023,Z1023⟩,⟨Z2030,(R (R Z5581 u48 48) u90 90),Z2030,Z2030⟩,⟨Z2902,(R (R Z7308 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨Z281,Z4148,Z281,Z281⟩,⟨Z1295,(R Z5108 u90 90),Z1295,Z1295⟩,⟨(R u44 Z2191 44),(R Z5814 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3110,(R (R Z7564 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),(R Z4356 u48 48),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1495 u95 95),Z5260,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2526 113),Z6993,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7757,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4606 u48 48) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1798 100),Z5394,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2692 100),(R (R (R (R Z7202 u18 18) u24 24) u82 82) u88 88),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R Z4842 u72 72),Z1072,Z1072⟩,⟨Z2108,Z5635,Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4189,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,(R Z5157 u102 102),Z1370,Z1370⟩,⟨Z2300,(R Z5864 u48 48),Z2300,Z2300⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7622,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4414 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1529,(R Z5294 u48 48),Z1529,Z1529⟩,⟨(R u49 Z2542 49),Z7025,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3327⟩,⟨⟨(R u15 Z766 15),Z4638,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,Z5447,Z1894,Z1894⟩,⟨(R u113 Z2744 113),(R (R Z7219 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u12 12) u36 36),(R Z3980 u72 72),(R (R (R u4 Z163 4) u12 12) u36 36),(R (R (R u4 Z163 4) u12 12) u36 36)⟩,⟨(R Z1126 u88 88),(R Z4886 u72 72),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u44 Z2139 44),(R Z5718 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u126 Z2992 126),(R (R Z7515 u24 24) u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4246,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,Z5197,Z1398,Z1398⟩,⟨(R Z2347 u111 111),(R (R Z6911 u18 18) u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u126 Z3216 126),Z7657,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z688,(R Z4478 u102 102),Z688,Z688⟩,⟨Z1644,(R Z5328 u90 90),Z1644,Z1644⟩,⟨(R u49 Z2610 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3412⟩,⟨⟨Z924,Z4704,Z924,Z924⟩,⟨Z1932,(R (R Z5512 u90 90) u102 102),Z1932,Z1932⟩,⟨(R u126 Z2794 126),(R (R Z7244 u18 18) u82 82),(R u126 Z2794 126),(R u126 Z2794 126)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R Z4782 u72 72),Z970,Z970⟩,⟨Z2007,(R (R Z5556 u90 90) u102 102),Z2007,Z2007⟩,⟨Z2871,(R (R Z7279 u18 18) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4034 u48 48) u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1259,Z5081,Z1259,Z1259⟩,⟨Z2171,(R Z5796 u102 102),Z2171,Z2171⟩,⟨(R u127 Z3063 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4314 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1457,(R Z5228 u90 90),Z1457,Z1457⟩,⟨(R (R Z2502 u108 108) u111 111),Z6962,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨(R u127 Z3248 127),Z7733,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z712,(R Z4589 u102 102),Z712,Z712⟩,⟨Z1737,(R Z5369 u48 48),Z1737,Z1737⟩,⟨(R u100 Z2679 100),(R (R Z7176 u18 18) u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z4815 u72 72) u90 90),Z1046,Z1046⟩,⟨Z2046,Z5593,Z2046,Z2046⟩,⟨(R Z2909 u88 88),(R (R Z7399 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4160,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1304,(R Z5118 u102 102),Z1304,Z1304⟩,⟨Z2231,(R Z5832 u48 48),Z2231,Z2231⟩,⟨Z3119,Z7588,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z557 79),(R Z4374 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,Z5265,Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z6999,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3296 127),Z7768,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4611 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1847 100),Z5401,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2701 49),(R (R (R (R Z7206 u18 18) u24 24) u82 82) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3863,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1084,(R Z4857 u72 72),Z1084,Z1084⟩,⟨Z2115,Z5656,Z2115,Z2115⟩,⟨(R u113 Z2956 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4210,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1377,(R Z5162 u102 102),Z1377,Z1377⟩,⟨(R Z2318 u47 47),Z6891,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3163 127),Z7636,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4434 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u126 Z1536 126),Z5300,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2547 49),(R (R (R (R Z7039 u18 18) u24 24) u82 82) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3353⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4660 u48 48),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1913,(R Z5474 u102 102),Z1913,Z1913⟩,⟨Z2769,(R (R Z7224 u18 18) u82 82),Z2769,Z2769⟩,Z3635⟩⟩,⟨⟨⟨(R (R (R u4 Z167 4) u12 12) u36 36),(R Z3990 u72 72),(R (R (R u4 Z167 4) u12 12) u36 36),(R (R (R u4 Z167 4) u12 12) u36 36)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4901 u72 72),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2145,(R Z5722 u102 102),Z2145,Z2145⟩,⟨(R u126 Z3003 126),(R (R Z7520 u24 24) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4260 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1405,Z5202,Z1405,Z1405⟩,⟨Z2357,(R (R Z6916 u18 18) u82 82),Z2357,Z2357⟩,⟨(R u126 Z3220 126),Z7671,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z692,(R Z4498 u48 48),Z692,Z692⟩,⟨(R Z1655 u95 95),(R Z5334 u90 90),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u113 Z2624 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3451⟩,⟨⟨Z940,(R Z4751 u72 72),Z940,Z940⟩,⟨Z1936,(R (R Z5523 u90 90) u102 102),Z1936,Z1936⟩,⟨(R u63 Z2808 63),(R (R Z7249 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z4790 u72 72) u102 102),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2015,(R Z5563 u90 90),Z2015,Z2015⟩,⟨(R Z2884 u24 24),(R (R Z7287 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z258,Z4124,Z258,Z258⟩,⟨Z1280,Z5085,Z1280,Z1280⟩,⟨Z2181,(R Z5800 u102 102),Z2181,Z2181⟩,⟨Z3086,(R (R Z7548 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R Z510 u90 90),Z4328,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1478,Z5240,Z1478,Z1478⟩,⟨(R u49 Z2509 49),Z6975,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z7742,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z716,(R Z4593 u102 102),Z716,Z716⟩,⟨(R Z1763 u102 102),(R Z5383 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u100 Z2683 100),(R (R (R (R Z7188 u18 18) u24 24) u82 82) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3828,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1053,(R (R Z4821 u72 72) u90 90),Z1053,Z1053⟩,⟨Z2064,Z5606,Z2064,Z2064⟩,⟨(R u49 Z2917 49),Z7470,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z300,Z4168,Z300,Z300⟩,⟨Z1311,Z5131,Z1311,Z1311⟩,⟨(R (R Z2238 u108 108) u111 111),Z5840,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R Z3123 u108 108),Z7605,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R Z4388 u90 90) u102 102),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1505,(R Z5279 u102 102),Z1505,Z1505⟩,⟨(R u113 Z2534 113),Z7009,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),Z7806,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4622,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u108 108),Z5409,(R (R u100 (R Z1866 u68 68) 100) u108 108),(R (R u100 (R Z1866 u68 68) 100) u108 108)⟩,⟨(R u49 Z2719 49),(R (R (R (R Z7211 u18 18) u24 24) u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3872,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z4872 u48 48) u72 72) u102 102),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2130,(R Z5673 u102 102),Z2130,Z2130⟩,⟨Z2968,(R (R Z7506 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u4 Z364 4),Z4226,(R u4 Z364 4),(R u4 Z364 4)⟩,⟨(R Z1388 u95 95),Z5175,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2328,(R (R (R (R Z6903 u18 18) u24 24) u82 82) u88 88),Z2328,Z2328⟩,⟨(R u126 Z3208 126),Z7643,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z657 79),Z4448,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u126 Z1546 126),Z5305,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u113 Z2570 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4680 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1922 u102 102),Z5488,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2777 u62 62),(R (R Z7231 u18 18) u82 82),(R Z2777 u62 62),(R Z2777 u62 62)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4006 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1171,Z5062,Z1171,Z1171⟩,⟨(R u44 Z2149 44),Z5732,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3018,(R (R Z7524 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4278 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,(R Z5208 u90 90),Z1425,Z1425⟩,⟨Z2378,(R (R Z6946 u24 24) u88 88),Z2378,Z2378⟩,⟨(R u126 Z3224 126),Z7683,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z696,(R Z4519 u102 102),Z696,Z696⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5341,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3462⟩,⟨⟨Z950,(R Z4761 u72 72),Z950,Z950⟩,⟨Z1940,(R Z5530 u90 90),Z1940,Z1940⟩,⟨(R u63 Z2826 63),(R (R Z7255 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R Z4796 u72 72),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R Z2025 u111 111),(R Z5569 u90 90),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2891,(R (R Z7291 u18 18) u82 82),Z2891,Z2891⟩⟩,⟨⟨Z263,(R Z4134 u90 90),Z263,Z263⟩,⟨(R Z1286 u90 90),(R Z5098 u48 48),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2185 u108 108),(R (R Z5807 u48 48) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3099,(R (R Z7554 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4348,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1482,(R Z5249 u102 102),Z1482,Z1482⟩,⟨(R u49 Z2518 49),Z6984,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3269 63),Z7750,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z720,(R Z4598 u102 102),Z720,Z720⟩,⟨(R Z1788 u36 36),(R Z5387 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2687 100),(R (R Z7195 u18 18) u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R Z4827 u72 72),Z1063,Z1063⟩,⟨Z2084,(R Z5622 u102 102),Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4176 u48 48),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1363 u31 31),(R Z5139 u102 102),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R u44 (R (R Z2264 u12 12) u36 36) 44) u48 48),(R Z5848 u48 48),(R (R u44 (R (R Z2264 u12 12) u36 36) 44) u48 48),(R (R u44 (R (R Z2264 u12 12) u36 36) 44) u48 48)⟩,⟨(R u63 Z3138 63),Z7614,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R Z4406 u48 48) u90 90),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1512,(R Z5283 u102 102),Z1512,Z1512⟩,⟨(R u113 Z2538 113),Z7015,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z7819,Z3320,Z3320⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4630,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u108 108),(R Z5424 u90 90),(R (R u100 (R Z1870 u68 68) 100) u108 108),(R (R u100 (R Z1870 u68 68) 100) u108 108)⟩,⟨(R u113 Z2733 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,(R (R Z4879 u48 48) u72 72),Z1122,Z1122⟩,⟨Z2135,Z5680,Z2135,Z2135⟩,⟨(R Z2986 u62 62),(R (R Z7511 u24 24) u88 88),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4238 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1393 u95 95),Z5193,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2342 u111 111),(R (R Z6907 u18 18) u82 82),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u126 Z3212 126),Z7648,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z669,Z4458,Z669,Z669⟩,⟨(R (R Z1628 u24 24) u31 31),Z5316,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R Z2593 u82 82),(R (R Z7050 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4694 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1928,Z5492,Z1928,Z1928⟩,⟨Z2783,(R (R Z7237 u18 18) u82 82),Z2783,Z2783⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4016 u72 72) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5069 u48 48),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2153,Z5736,Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z476,Z4286,Z476,Z476⟩,⟨(R u76 Z1430 76),Z5217,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2386 126),(R (R Z6950 u24 24) u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u126 Z3228 126),Z7695,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z704,Z4526,Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5349,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,Z7127,Z2652,Z2652⟩,Z3467⟩,⟨⟨Z960,(R Z4768 u72 72),Z960,Z960⟩,⟨Z1944,(R Z5537 u90 90),Z1944,Z1944⟩,⟨(R u127 Z2841 127),(R (R Z7264 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3725,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,(R Z4779 u72 72),Z966,Z966⟩,⟨(R Z2002 u47 47),(R (R Z5552 u90 90) u102 102),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z2852 127),(R (R Z7275 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4028 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1238,Z5077,Z1238,Z1238⟩,⟨Z2168,(R (R Z5792 u48 48) u102 102),Z2168,Z2168⟩,⟨(R u127 Z3057 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4298 u48 48),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1442 u90 90),(R Z5224 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2494,(R (R Z6956 u24 24) u88 88),Z2494,Z2494⟩,⟨(R u63 Z3238 63),Z7714,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z709,(R Z4540 u48 48),Z709,Z709⟩,⟨(R Z1734 u36 36),(R Z5359 u48 48),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2672 u36 36),Z7159,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z4809 u48 48) u72 72),Z1025,Z1025⟩,⟨Z2033,(R (R Z5582 u48 48) u90 90),Z2033,Z2033⟩,⟨Z2906,(R (R Z7309 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨Z290,(R Z4154 u102 102),Z290,Z290⟩,⟨Z1298,(R (R Z5111 u48 48) u90 90),Z1298,Z1298⟩,⟨(R u44 Z2193 44),(R Z5819 u48 48),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3112,(R (R Z7565 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),Z4358,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1496 u95 95),Z5261,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2527 113),Z6994,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7758,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4608 u48 48) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1799 100),Z5398,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2693 100),(R (R (R (R Z7203 u18 18) u24 24) u82 82) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3859,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1074,(R (R Z4850 u72 72) u102 102),Z1074,Z1074⟩,⟨Z2110,Z5636,Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4190,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R Z5158 u102 102),Z1371,Z1371⟩,⟨Z2303,(R Z5869 u48 48),Z2303,Z2303⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7627,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4416 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u126 Z1530 126),Z5295,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2543 49),Z7026,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3328⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4640,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1896,(R Z5455 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2745 113),(R (R Z7220 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3620⟩⟩,⟨⟨⟨(R (R u4 Z164 4) u36 36),(R Z3982 u72 72),(R (R u4 Z164 4) u36 36),(R (R u4 Z164 4) u36 36)⟩,⟨(R Z1127 u82 82),(R (R Z4890 u48 48) u72 72),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u44 Z2140 44),(R Z5719 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2994,(R (R Z7516 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z437 65),Z4248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R Z5199 u102 102),Z1399,Z1399⟩,⟨Z2348,(R (R Z6913 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u126 Z3217 126),Z7660,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z689,Z4482,Z689,Z689⟩,⟨Z1645,(R Z5329 u90 90),Z1645,Z1645⟩,⟨(R u113 Z2621 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3417⟩,⟨⟨Z934,(R Z4710 u48 48),Z934,Z934⟩,⟨Z1933,(R Z5514 u90 90),Z1933,Z1933⟩,⟨(R u126 Z2797 126),(R (R Z7245 u18 18) u82 82),(R u126 Z2797 126),(R u126 Z2797 126)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R Z4785 u72 72) u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2009,(R (R Z5557 u90 90) u102 102),Z2009,Z2009⟩,⟨(R Z2881 u24 24),(R (R Z7280 u18 18) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z244,(R (R Z4036 u48 48) u72 72),Z244,Z244⟩,⟨Z1260,Z5082,Z1260,Z1260⟩,⟨Z2172,(R Z5797 u102 102),Z2172,Z2172⟩,⟨Z3068,(R (R Z7544 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z498 76),Z4318,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1468 u31 31),(R (R Z5231 u48 48) u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R (R Z2503 u108 108) u111 111),Z6971,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨(R u127 Z3249 127),Z7739,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z713,(R Z4590 u102 102),Z713,Z713⟩,⟨(R u100 Z1752 100),Z5370,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2680,(R (R Z7177 u18 18) u82 82),Z2680,Z2680⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1048,(R (R (R Z4817 u72 72) u90 90) u102 102),Z1048,Z1048⟩,⟨(R Z2053 u36 36),(R Z5599 u102 102),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2910 u88 88),(R (R Z7404 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4162,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1307,Z5120,Z1307,Z1307⟩,⟨Z2235,(R Z5833 u48 48),Z2235,Z2235⟩,⟨(R Z3120 u108 108),Z7591,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4378 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1501,Z5266,Z1501,Z1501⟩,⟨(R u113 Z2531 113),Z7000,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),Z7774,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4612 u102 102),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R u100 Z1850 100),(R Z5404 u48 48),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2705 49),(R (R (R (R Z7207 u18 18) u24 24) u82 82) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3864,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1085,(R (R Z4868 u72 72) u102 102),Z1085,Z1085⟩,⟨Z2116,(R Z5659 u48 48),Z2116,Z2116⟩,⟨(R u113 Z2958 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4217 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1381,(R Z5163 u102 102),Z1381,Z1381⟩,⟨(R Z2319 u47 47),Z6893,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3164 127),Z7640,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4436 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1540,Z5301,Z1540,Z1540⟩,⟨(R u49 Z2549 49),(R (R Z7040 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3357⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4664,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1918 u102 102),(R (R Z5477 u48 48) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2774 u62 62),(R (R Z7226 u18 18) u82 82),(R Z2774 u62 62),(R Z2774 u62 62)⟩,Z3637⟩⟩,⟨⟨⟨Z194,(R (R Z3994 u72 72) u90 90),Z194,Z194⟩,⟨(R (R Z1154 u24 24) u31 31),Z5057,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2146,(R Z5723 u102 102),Z2146,Z2146⟩,⟨Z3005,(R (R Z7521 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z447 65),Z4262,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z5204 u48 48),Z1407,Z1407⟩,⟨Z2366,(R (R Z6918 u24 24) u88 88),Z2366,Z2366⟩,⟨(R u126 Z3221 126),Z7674,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z693,(R Z4500 u48 48),Z693,Z693⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R Z5336 u48 48) u90 90),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2632 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3452⟩,⟨⟨Z941,(R Z4752 u72 72),Z941,Z941⟩,⟨Z1937,(R Z5525 u90 90),Z1937,Z1937⟩,⟨(R u63 Z2811 63),(R (R Z7251 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z4791 u72 72),Z1005,Z1005⟩,⟨Z2016,(R Z5564 u90 90),Z2016,Z2016⟩,⟨(R Z2885 u24 24),(R (R Z7288 u18 18) u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z260,Z4126,Z260,Z260⟩,⟨(R Z1282 u90 90),Z5086,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2182,(R (R Z5803 u48 48) u102 102),Z2182,Z2182⟩,⟨(R u44 Z3087 44),(R (R Z7550 u24 24) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z512,(R Z4334 u102 102),Z512,Z512⟩,⟨Z1479,(R Z5243 u48 48),Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6980,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),Z7744,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z717,(R Z4594 u102 102),Z717,Z717⟩,⟨Z1765,(R Z5384 u102 102),Z1765,Z1765⟩,⟨Z2684,(R (R Z7191 u18 18) u82 82),Z2684,Z2684⟩,Z3536⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3829,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1057,(R (R (R Z4822 u48 48) u72 72) u90 90),Z1057,Z1057⟩,⟨(R u100 Z2073 100),(R Z5617 u102 102),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u49 Z2920 49),Z7478,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4170,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1314 u18 18),(R Z5134 u48 48),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5843 u48 48),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3124,Z7606,Z3124,Z3124⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4396 u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1506,(R Z5280 u102 102),Z1506,Z1506⟩,⟨(R u113 Z2535 113),Z7010,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,Z7807,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),Z4624,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z5412 u48 48),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R u113 Z2727 113),(R (R (R (R Z7212 u18 18) u24 24) u82 82) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,(R (R Z4873 u72 72) u102 102),Z1110,Z1110⟩,⟨Z2131,(R Z5675 u102 102),Z2131,Z2131⟩,⟨Z2969,(R (R Z7508 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u4 Z366 4),Z4228,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R Z1389 u95 95),(R Z5183 u48 48),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2329,(R (R Z6904 u18 18) u82 82),Z2329,Z2329⟩,⟨(R u126 Z3209 126),Z7644,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z658 79),Z4452,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1547 u90 90),(R Z5307 u48 48),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2572 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4682,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1925,Z5489,Z1925,Z1925⟩,⟨(R Z2778 u62 62),(R (R Z7232 u18 18) u82 82),(R Z2778 u62 62),(R Z2778 u62 62)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4008 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1174,(R Z5064 u102 102),Z1174,Z1174⟩,⟨(R u44 Z2150 44),Z5733,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3024 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4280 u102 102),Z455,Z455⟩,⟨(R u76 Z1426 76),Z5211,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2380 126),(R (R Z6947 u24 24) u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3225 126),Z7688,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z697,(R Z4520 u102 102),Z697,Z697⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5343 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),Z7100,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3463⟩,⟨⟨Z951,(R (R Z4764 u48 48) u72 72),Z951,Z951⟩,⟨Z1941,(R (R Z5533 u90 90) u102 102),Z1941,Z1941⟩,⟨(R u127 Z2834 127),(R (R Z7256 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z4797 u72 72),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨(R Z2027 u111 111),(R (R Z5573 u48 48) u90 90),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2896,(R (R Z7292 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨Z267,Z4140,Z267,Z267⟩,⟨Z1289,(R Z5103 u90 90),Z1289,Z1289⟩,⟨(R Z2186 u108 108),(R Z5808 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3101,(R (R Z7556 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4353 u48 48),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,(R Z5254 u48 48),Z1490,Z1490⟩,⟨(R u49 Z2522 49),Z6986,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3271 63),Z7752,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z721,(R Z4600 u102 102),Z721,Z721⟩,⟨(R Z1789 u36 36),(R Z5388 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2689 100),(R (R Z7196 u18 18) u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,(R (R Z4829 u72 72) u102 102),Z1064,Z1064⟩,⟨Z2104,(R Z5623 u102 102),Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R (R Z7492 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4178,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1364 u31 31),Z5141,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),Z5850,(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R u63 Z3140 63),Z7615,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R (R Z4407 u48 48) u90 90),Z618,Z618⟩,⟨Z1514,(R Z5288 u48 48),Z1514,Z1514⟩,⟨(R u113 Z2539 113),Z7016,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,Z7828,Z3324,Z3324⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨Z1871,(R (R Z5427 u48 48) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R (R Z7216 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3616⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3884,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4881 u72 72),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2136,(R Z5689 u48 48),Z2136,Z2136⟩,⟨Z2989,(R (R Z7512 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z415 1),(R Z4239 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R Z5194 u90 90),Z1394,Z1394⟩,⟨(R Z2343 u111 111),(R (R Z6908 u18 18) u82 82),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u126 Z3213 126),Z7650,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z671,Z4462,Z671,Z671⟩,⟨(R Z1629 u31 31),Z5320,(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨Z2594,(R (R Z7051 u18 18) u82 82),Z2594,Z2594⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4696 u48 48),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,(R Z5503 u48 48),Z1929,Z1929⟩,⟨(R u126 Z2788 126),(R (R Z7238 u18 18) u82 82),(R u126 Z2788 126),(R u126 Z2788 126)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4018 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5070,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2154,(R Z5739 u48 48),Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z478,Z4288,Z478,Z478⟩,⟨(R u76 Z1437 76),(R Z5218 u48 48),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2387,(R (R Z6951 u24 24) u88 88),Z2387,Z2387⟩,⟨(R u126 Z3229 126),Z7696,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨Z705,Z4528,Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5350,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,Z7129,Z2658,Z2658⟩,Z3498⟩,⟨⟨Z961,(R (R Z4770 u72 72) u90 90),Z961,Z961⟩,⟨Z1946,(R (R Z5538 u48 48) u90 90),Z1946,Z1946⟩,⟨(R u127 Z2846 127),(R (R Z7265 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3726,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,(R (R Z4780 u48 48) u72 72),Z967,Z967⟩,⟨Z2004,(R (R Z5554 u90 90) u102 102),Z2004,Z2004⟩,⟨Z2855,(R (R Z7276 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),(R Z4030 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1242,(R Z5079 u102 102),Z1242,Z1242⟩,⟨Z2169,(R Z5793 u102 102),Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R (R Z7540 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4300 u48 48),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1447,(R (R Z5226 u90 90) u102 102),Z1447,Z1447⟩,⟨Z2495,(R (R Z6957 u24 24) u88 88),Z2495,Z2495⟩,⟨(R u63 Z3241 63),Z7722,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,Z4542,Z710,Z710⟩,⟨(R Z1735 u36 36),(R Z5364 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2673 u36 36),(R (R (R (R Z7174 u18 18) u24 24) u82 82) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1037,(R (R Z4813 u72 72) u90 90),Z1037,Z1037⟩,⟨Z2034,(R Z5584 u90 90),Z2034,Z2034⟩,⟨(R Z2907 u88 88),(R (R Z7311 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4156 u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1300,(R Z5112 u90 90),Z1300,Z1300⟩,⟨(R Z2215 u47 47),Z5820,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3115,Z7574,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z555 79),Z4362,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1497 u95 95),Z5263,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2528 113),Z6995,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7764,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4609 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R Z5399 u48 48),Z1817,Z1817⟩,⟨Z2695,(R (R (R (R Z7204 u18 18) u24 24) u82 82) u88 88),Z2695,Z2695⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨Z1075,(R Z4852 u72 72),Z1075,Z1075⟩,⟨Z2112,(R Z5648 u48 48),Z2112,Z2112⟩,⟨(R u113 Z2953 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4191,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z5159 u102 102),Z1375,Z1375⟩,⟨Z2314,(R (R Z6884 u18 18) u82 82),Z2314,Z2314⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7629,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4424,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1534,Z5296,Z1534,Z1534⟩,⟨(R u49 Z2544 49),Z7032,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3351⟩,⟨⟨(R u79 Z787 79),Z4652,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,Z5457,Z1911,Z1911⟩,⟨Z2750,(R (R Z7221 u18 18) u82 82),Z2750,Z2750⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u36 36),(R Z3986 u72 72),(R (R (R u4 Z165 4) u12 12) u36 36),(R (R (R u4 Z165 4) u12 12) u36 36)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z4898 u48 48) u72 72),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2142,(R Z5720 u102 102),Z2142,Z2142⟩,⟨(R u126 Z2997 126),(R (R Z7518 u24 24) u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5200,Z1401,Z1401⟩,⟨Z2353,(R (R Z6914 u18 18) u82 82),Z2353,Z2353⟩,⟨(R u126 Z3218 126),Z7665,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z690,Z4490,Z690,Z690⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R Z5331 u90 90) u102 102),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2622 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3418⟩,⟨⟨Z935,(R Z4712 u48 48),Z935,Z935⟩,⟨Z1934,(R (R Z5517 u48 48) u90 90),Z1934,Z1934⟩,⟨(R Z2802 u102 102),(R (R Z7246 u18 18) u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z4787 u72 72),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2010,(R Z5559 u90 90),Z2010,Z2010⟩,⟨(R Z2882 u24 24),(R (R Z7281 u18 18) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z247,(R Z4038 u72 72),Z247,Z247⟩,⟨Z1273,Z5083,Z1273,Z1273⟩,⟨Z2179,(R (R Z5798 u48 48) u102 102),Z2179,Z2179⟩,⟨Z3071,(R (R Z7545 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z500 76),Z4322,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1470 u31 31),(R Z5232 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2504 u111 111),Z6972,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨(R u127 Z3250 127),Z7740,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z714,(R Z4591 u102 102),Z714,Z714⟩,⟨(R u100 Z1753 100),Z5371,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2681 100),(R (R Z7185 u18 18) u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1051,(R (R Z4818 u72 72) u90 90),Z1051,Z1051⟩,⟨(R u100 Z2061 100),Z5601,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2911 u88 88),(R (R Z7408 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z298 u102 102),Z4164,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1309 u18 18),Z5127,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5835,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R Z3121 u108 108),Z7597,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4380 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1502,(R Z5277 u102 102),Z1502,Z1502⟩,⟨(R u113 Z2532 113),Z7001,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3298 127),Z7799,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4613 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1856 100),Z5405,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2706 49),(R (R (R (R Z7208 u18 18) u24 24) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3866,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1086,(R (R Z4869 u72 72) u102 102),Z1086,Z1086⟩,⟨Z2121,Z5660,Z2121,Z2121⟩,⟨Z2961,(R (R Z7504 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u4 Z354 4),(R Z4218 u102 102),(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1382,Z5165,Z1382,Z1382⟩,⟨Z2326,Z6899,Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z7641,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4438,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u126 Z1541 126),(R Z5303 u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u113 Z2568 113),(R (R Z7042 u18 18) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3359⟩,⟨⟨(R u79 Z794 79),Z4668,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1919 u102 102),(R Z5478 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2775 u62 62),(R (R Z7227 u18 18) u82 82),(R Z2775 u62 62),(R Z2775 u62 62)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3998 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R Z5059 u90 90),Z1167,Z1167⟩,⟨(R u44 Z2147 44),Z5725,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u126 Z3008 126),(R (R Z7522 u24 24) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u65 Z449 65),Z4266,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1409,Z5205,Z1409,Z1409⟩,⟨Z2375,Z6919,Z2375,Z2375⟩,⟨(R u126 Z3222 126),Z7677,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z694,Z4508,Z694,Z694⟩,⟨(R (R Z1657 u88 88) u95 95),(R Z5337 u90 90),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u113 Z2633 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3455⟩,⟨⟨Z948,(R (R Z4754 u72 72) u90 90),Z948,Z948⟩,⟨Z1938,(R (R Z5528 u48 48) u90 90),Z1938,Z1938⟩,⟨(R u63 Z2814 63),(R (R Z7253 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4792 u72 72),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2022,(R Z5567 u90 90),Z2022,Z2022⟩,⟨Z2886,(R (R Z7289 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨Z261,Z4128,Z261,Z261⟩,⟨(R Z1283 u90 90),(R Z5093 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2183 u108 108),(R Z5804 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3091 44),(R (R Z7551 u24 24) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4336 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1480,Z5245,Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z6982,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7746,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨Z718,(R Z4595 u102 102),Z718,Z718⟩,⟨(R Z1786 u36 36),(R Z5385 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2685 100),(R (R Z7193 u18 18) u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1058,(R (R Z4823 u72 72) u90 90),Z1058,Z1058⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5618 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u49 Z2921 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4172,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1341,Z5135,Z1341,Z1341⟩,⟨(R Z2241 u111 111),Z5844,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3136 63),Z7611,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4400 u90 90),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1508,(R (R Z5281 u48 48) u102 102),Z1508,Z1508⟩,⟨(R u113 Z2536 113),Z7012,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,Z7813,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),Z4626,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5413 u48 48),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R u113 Z2731 113),(R (R (R (R Z7213 u18 18) u24 24) u82 82) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,(R (R Z4874 u72 72) u102 102),Z1111,Z1111⟩,⟨Z2133,(R (R Z5676 u48 48) u102 102),Z2133,Z2133⟩,⟨Z2980,(R (R Z7509 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨(R Z377 u24 24),Z4232,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1390 u95 95),(R Z5187 u48 48),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2330,(R (R Z6905 u18 18) u82 82),Z2330,Z2330⟩,⟨(R u126 Z3210 126),Z7645,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4454 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,(R Z5308 u48 48),Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R (R Z7046 u18 18) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4684,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1926,(R Z5490 u48 48),Z1926,Z1926⟩,⟨(R Z2779 u62 62),(R (R Z7235 u18 18) u82 82),(R Z2779 u62 62),(R Z2779 u62 62)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4013 u72 72) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5065,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u44 Z2151 44),(R Z5734 u48 48),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3025 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,Z4282,Z459,Z459⟩,⟨(R u76 Z1428 76),(R Z5213 u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2381,(R (R Z6948 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u126 Z3226 126),Z7689,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z702,Z4522,Z702,Z702⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5345,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2645,Z7118,Z2645,Z2645⟩,Z3464⟩,⟨⟨Z952,(R Z4765 u72 72),Z952,Z952⟩,⟨Z1942,(R Z5534 u90 90),Z1942,Z1942⟩,⟨(R u127 Z2837 127),(R (R Z7262 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3795,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4799 u72 72) u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z2028 u111 111),(R (R Z5577 u48 48) u90 90),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2897,(R (R Z7293 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z270,Z4142,Z270,Z270⟩,⟨Z1292,(R Z5104 u90 90),Z1292,Z1292⟩,⟨(R Z2188 u108 108),(R (R Z5811 u48 48) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3106,(R (R Z7562 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4354 u48 48),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1492,Z5256,Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3273 63),Z7753,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z722,(R Z4602 u102 102),Z722,Z722⟩,⟨(R u100 Z1796 100),Z5390,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2690 100),(R (R Z7198 u18 18) u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1070,(R Z4831 u72 72),Z1070,Z1070⟩,⟨Z2105,Z5633,Z2105,Z2105⟩,⟨(R u113 Z2943 113),(R (R Z7493 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4180,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1366 u31 31),(R Z5144 u48 48),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u48 48),(R Z5853 u48 48),(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u48 48),(R (R u44 (R (R Z2268 u12 12) u36 36) 44) u48 48)⟩,⟨(R Z3149 u62 62),Z7617,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4408 u48 48) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1517,Z5289,Z1517,Z1517⟩,⟨(R u113 Z2540 113),Z7018,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,Z7839,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R Z4634 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1873,(R Z5429 u90 90),Z1873,Z1873⟩,⟨(R u113 Z2739 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3895 u72 72),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4883 u72 72),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u44 Z2137 44),Z5690,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2990 u62 62),(R (R Z7513 u24 24) u88 88),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4240 u48 48),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1395,Z5195,Z1395,Z1395⟩,⟨(R Z2344 u111 111),(R (R Z6909 u18 18) u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u126 Z3214 126),Z7651,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z678,Z4464,Z678,Z678⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5323 u48 48),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2597 49),(R (R Z7052 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3397⟩,⟨⟨Z917,Z4698,Z917,Z917⟩,⟨Z1930,(R Z5504 u48 48),Z1930,Z1930⟩,⟨(R u126 Z2790 126),(R (R Z7240 u18 18) u82 82),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4020 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1181 u95 95),Z5071,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2155,(R Z5747 u48 48),Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4292,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1438,Z5220,Z1438,Z1438⟩,⟨(R u126 Z2390 126),(R (R Z6952 u24 24) u88 88),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u63 Z3232 63),Z7697,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z706,Z4534,Z706,Z706⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5352,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,Z7131,Z2665,Z2665⟩,Z3500⟩,⟨⟨Z963,(R Z4773 u72 72),Z963,Z963⟩,⟨Z1977,(R Z5539 u90 90),Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R Z7268 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3729,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R Z4781 u72 72),Z969,Z969⟩,⟨Z2006,(R (R (R Z5555 u48 48) u90 90) u102 102),Z2006,Z2006⟩,⟨Z2859,(R (R Z7277 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),(R Z4032 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,Z5080,Z1254,Z1254⟩,⟨Z2170,(R Z5794 u102 102),Z2170,Z2170⟩,⟨(R u127 Z3062 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z492,Z4302,Z492,Z492⟩,⟨Z1452,(R Z5227 u90 90),Z1452,Z1452⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R Z6958 u24 24) u88 88),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),Z7731,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨Z711,Z4544,Z711,Z711⟩,⟨(R Z1736 u36 36),Z5366,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2678,(R (R Z7175 u18 18) u82 82),Z2678,Z2678⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1045,(R (R Z4814 u72 72) u90 90),Z1045,Z1045⟩,⟨Z2040,Z5591,Z2040,Z2040⟩,⟨(R Z2908 u88 88),(R (R Z7313 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4158,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1301,(R Z5113 u90 90),Z1301,Z1301⟩,⟨Z2229,(R Z5824 u48 48),Z2229,Z2229⟩,⟨(R Z3118 u108 108),Z7577,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4364,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1499 u95 95),(R Z5264 u48 48),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2529 113),Z6997,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3295 127),Z7765,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4610 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1845 100),Z5400,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2700,(R (R (R (R Z7205 u18 18) u24 24) u82 82) u88 88),Z2700,Z2700⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3861,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R (R Z4855 u48 48) u72 72),Z1076,Z1076⟩,⟨Z2113,(R Z5654 u102 102),Z2113,Z2113⟩,⟨(R u113 Z2955 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4202,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R (R Z5161 u48 48) u102 102),Z1376,Z1376⟩,⟨(R Z2317 u47 47),(R (R Z6887 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3162 127),Z7633,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4426,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u126 Z1535 126),(R Z5299 u48 48),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u49 Z2546 49),Z7036,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3352⟩,⟨⟨(R u79 Z788 79),Z4656,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,(R Z5460 u48 48),Z1912,Z1912⟩,⟨Z2753,(R (R Z7223 u18 18) u82 82),Z2753,Z2753⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R u4 Z166 4) u12 12) u36 36),(R Z3988 u72 72),(R (R (R u4 Z166 4) u12 12) u36 36),(R (R (R u4 Z166 4) u12 12) u36 36)⟩,⟨Z1129,(R (R Z4899 u48 48) u72 72),Z1129,Z1129⟩,⟨Z2143,(R (R Z5721 u48 48) u102 102),Z2143,Z2143⟩,⟨(R u126 Z3002 126),(R (R Z7519 u24 24) u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4258 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,Z5201,Z1403,Z1403⟩,⟨Z2355,(R (R Z6915 u18 18) u82 82),Z2355,Z2355⟩,⟨(R u126 Z3219 126),Z7669,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z691,Z4492,Z691,Z691⟩,⟨(R (R Z1654 u88 88) u95 95),(R Z5333 u90 90),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u113 Z2623 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3420⟩,⟨⟨Z937,(R Z4716 u48 48),Z937,Z937⟩,⟨Z1935,(R Z5521 u90 90),Z1935,Z1935⟩,⟨Z2806,(R (R Z7247 u18 18) u82 82),Z2806,Z2806⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R Z4788 u72 72),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2013,(R (R Z5562 u48 48) u90 90),Z2013,Z2013⟩,⟨(R Z2883 u24 24),(R (R Z7282 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z249,(R Z4042 u72 72),Z249,Z249⟩,⟨Z1274,(R Z5084 u48 48),Z1274,Z1274⟩,⟨Z2180,(R Z5799 u102 102),Z2180,Z2180⟩,⟨(R u44 Z3085 44),(R (R Z7546 u24 24) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z503,Z4326,Z503,Z503⟩,⟨(R Z1471 u31 31),Z5236,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2505 u108 108) u111 111),Z6974,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨(R u127 Z3253 127),Z7741,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,(R Z4592 u102 102),Z715,Z715⟩,⟨(R u100 Z1754 100),(R Z5382 u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2682,(R (R Z7187 u18 18) u82 82),Z2682,Z2682⟩,Z3528⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨Z1052,(R (R Z4819 u72 72) u90 90),Z1052,Z1052⟩,⟨(R u100 Z2062 100),(R Z5604 u48 48),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2912,(R (R Z7409 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4166,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1310 u18 18),(R Z5129 u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5839 u48 48),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R Z3122 u108 108),Z7604,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z4386 u90 90) u102 102),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1503,(R Z5278 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z7007,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3299 127),Z7801,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4616 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5408 u48 48),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u49 Z2707 49),(R (R (R (R Z7209 u18 18) u24 24) u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1096,(R (R Z4871 u72 72) u102 102),Z1096,Z1096⟩,⟨Z2128,(R Z5672 u102 102),Z2128,Z2128⟩,⟨Z2965,(R (R Z7505 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u4 Z360 4),(R Z4219 u102 102),(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1387,(R Z5174 u48 48),Z1387,Z1387⟩,⟨Z2327,(R (R Z6901 u18 18) u82 82),Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z7642,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4442,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u126 Z1542 126),Z5304,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2569 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3372⟩,⟨⟨Z811,Z4676,Z811,Z811⟩,⟨(R Z1920 u102 102),Z5481,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2776,(R (R Z7229 u18 18) u82 82),Z2776,Z2776⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4002 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1168,Z5061,Z1168,Z1168⟩,⟨(R u44 Z2148 44),(R Z5728 u48 48),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3015 u90 90),(R (R Z7523 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),Z4270,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1412,Z5206,Z1412,Z1412⟩,⟨(R u126 Z2377 126),(R (R Z6932 u24 24) u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3223 126),Z7682,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z695,(R Z4517 u102 102),Z695,Z695⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5338 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3456⟩,⟨⟨Z949,(R (R Z4759 u72 72) u102 102),Z949,Z949⟩,⟨Z1939,(R Z5529 u90 90),Z1939,Z1939⟩,⟨(R u63 Z2815 63),(R (R Z7254 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4795 u48 48) u72 72),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2024 u111 111),(R (R Z5568 u48 48) u90 90),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2888,(R (R Z7290 u18 18) u82 82),Z2888,Z2888⟩⟩,⟨⟨Z262,Z4130,Z262,Z262⟩,⟨(R Z1285 u90 90),Z5095,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2184 u108 108),(R Z5805 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3093,(R (R Z7553 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),Z4342,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,Z5247,Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z6983,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7747,Z3264,Z3264⟩⟩,⟨⟨Z719,(R Z4596 u102 102),Z719,Z719⟩,⟨(R Z1787 u36 36),(R (R Z5386 u48 48) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2686,(R (R Z7194 u18 18) u82 82),Z2686,Z2686⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1059,(R (R Z4824 u72 72) u90 90),Z1059,Z1059⟩,⟨Z2083,(R Z5619 u102 102),Z2083,Z2083⟩,⟨(R u49 Z2929 49),(R (R Z7490 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4174 u48 48),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z5136,Z1343,Z1343⟩,⟨(R u44 Z2245 44),(R Z5847 u48 48),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3137 63),Z7612,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R Z4405 u48 48) u90 90),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1511,(R Z5282 u102 102),Z1511,Z1511⟩,⟨(R u113 Z2537 113),Z7014,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,Z7817,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z751 79),Z4628,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u108 108),Z5415,(R (R u100 (R Z1869 u68 68) 100) u108 108),(R (R u100 (R Z1869 u68 68) 100) u108 108)⟩,⟨(R u113 Z2732 113),(R (R (R (R Z7214 u18 18) u24 24) u82 82) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1112,(R Z4876 u72 72),Z1112,Z1112⟩,⟨Z2134,(R Z5677 u102 102),Z2134,Z2134⟩,⟨Z2981,(R (R Z7510 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z408 1),(R Z4237 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1392 u95 95),(R Z5188 u48 48),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,(R (R Z6906 u18 18) u82 82),Z2339,Z2339⟩,⟨(R u126 Z3211 126),Z7646,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4456 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1627 u24 24) u31 31),Z5310,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u113 Z2575 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4688,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1927,Z5491,Z1927,Z1927⟩,⟨(R u126 Z2781 126),(R (R Z7236 u18 18) u82 82),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4014 u72 72) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5068,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u44 Z2152 44),Z5735,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3037 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z465,Z4284,Z465,Z465⟩,⟨Z1429,Z5215,Z1429,Z1429⟩,⟨(R u126 Z2384 126),(R (R Z6949 u24 24) u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3227 126),Z7691,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z703,Z4524,Z703,Z703⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5348 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,Z7122,Z2647,Z2647⟩,Z3465⟩,⟨⟨Z953,(R Z4766 u72 72),Z953,Z953⟩,⟨Z1943,(R Z5535 u90 90),Z1943,Z1943⟩,⟨(R u127 Z2840 127),(R (R Z7263 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R Z4804 u72 72) u102 102),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z2029 u111 111),(R Z5579 u90 90),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2899,(R (R Z7307 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z272,Z4146,Z272,Z272⟩,⟨Z1294,(R (R Z5106 u90 90) u102 102),Z1294,Z1294⟩,⟨Z2189,(R (R Z5812 u48 48) u102 102),Z2189,Z2189⟩,⟨Z3108,(R (R Z7563 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4355 u48 48),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1494 u95 95),(R Z5259 u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2525 113),Z6992,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7755,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z723,(R Z4604 u102 102),Z723,Z723⟩,⟨(R u100 Z1797 100),(R Z5393 u48 48),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2691,(R (R Z7201 u18 18) u82 82),Z2691,Z2691⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3848,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1071,(R Z4836 u72 72),Z1071,Z1071⟩,⟨Z2107,(R Z5634 u48 48),Z2107,Z2107⟩,⟨(R u113 Z2946 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4184,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,Z5145,Z1369,Z1369⟩,⟨Z2295,(R Z5857 u48 48),Z2295,Z2295⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7619,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4410 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1528,Z5290,Z1528,Z1528⟩,⟨Z2541,Z7020,Z2541,Z2541⟩,⟨Z3326,Z7842,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),(R Z4636 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1892,Z5436,Z1892,Z1892⟩,⟨(R u113 Z2743 113),(R (R Z7218 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3978 u72 72),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4885 u48 48) u72 72),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u44 Z2138 44),(R Z5717 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2991 u62 62),(R (R Z7514 u24 24) u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u1 Z426 1),Z4242,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1396,Z5196,Z1396,Z1396⟩,⟨(R Z2345 u111 111),(R (R Z6910 u18 18) u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u126 Z3215 126),Z7656,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z684,Z4470,Z684,Z684⟩,⟨(R (R Z1631 u24 24) u31 31),(R Z5327 u90 90),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u49 Z2598 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3399⟩,⟨⟨Z922,Z4700,Z922,Z922⟩,⟨Z1931,(R Z5510 u90 90),Z1931,Z1931⟩,⟨Z2792,(R (R Z7241 u18 18) u82 82),Z2792,Z2792⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4022 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R Z5074 u90 90),Z1235,Z1235⟩,⟨Z2156,(R Z5748 u48 48),Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4294,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1439 76),(R Z5222 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),(R (R Z6953 u24 24) u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u63 Z3234 63),Z7706,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z707,Z4536,Z707,Z707⟩,⟨Z1712,(R Z5354 u102 102),Z1712,Z1712⟩,⟨(R Z2670 u36 36),Z7135,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3505⟩,⟨⟨Z964,(R (R Z4775 u72 72) u102 102),Z964,Z964⟩,⟨Z1978,(R Z5540 u90 90),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R (R Z7270 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35660 ok35660)
