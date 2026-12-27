import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s35731 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 1315106069458231300) (lf 127558314950719) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7583965263) (lf 666607514862911496) (lf 7583965263) (lf 7583965263)) (node (lf 16040943823) (lf 909828284765110308) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3375481) (lf 5033517067) (lf 5033517067)) (node (lf 15906349227) (lf 1004403881905946644) (lf 15906349227) (lf 15906349227)) (node (lf 12617996332616565440534) (lf 7231970428395444469768) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986667575) (lf 1098971775351783466) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 131951865233436) (lf 5570256915) (lf 5570256915)) (node (lf 7852040213) (lf 882810541734133802) (lf 7852040213) (lf 7852040213)) (node (lf 1135028616763703452) (lf 7305739392490930634764) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067180253) (lf 7305739413381651562546) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 8855446061760190873654) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 1004413780731969604) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 9002857866071852417044) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 9003074060844199149628) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583082487942) (lf 882810539452432392) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12470512453668838203410) (lf 801715503818375176) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 111225898279994892218925104) (lf 1062957271447273508) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1206980094170578948) (lf 3539327) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 131403384971407) (lf 1062954525352886292) (lf 131403384971407) (lf 131403384971407)) (node (lf 16644833494) (lf 9002902895471056437256) (lf 16644833494) (lf 16644833494)) (node (lf 13872528070710259515448) (lf 945853783786012720) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 172037) (lf 1376296) (lf 172037) (lf 172037)) (node (lf 7010591510958326464662) (lf 12818448432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450596896) (lf 81369229459476) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445872513899808129212) (lf 1044932977064804402) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638229) (lf 2064508) (lf 103914654638229) (lf 103914654638229)) (node (lf 5839052807) (lf 1004418178912763974) (lf 5839052807) (lf 5839052807)) (node (lf 9150666052579048063144) (lf 1044916484390387732) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375389) (lf 945864778902536262) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128485) (lf 860268902083624972) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995625029) (lf 747672310303211528) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 1044956066809085988) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 136349106503696) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 122608700391460) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 666609713886167052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018089) (lf 1044938474622779440) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838921751) (lf 8265069178910537269288) (lf 5838921751) (lf 5838921751)) (node (lf 16644513974) (lf 909832140035276850) (lf 16644513974) (lf 16644513974)) (node (lf 1990891) (lf 846758097833033748) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 8707746009480191049784) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 138554572243056) (lf 270359) (lf 270359)) (node (lf 7047094341) (lf 120959097602128) (lf 7047094341) (lf 7047094341)) (node (lf 15906726059) (lf 91264834125860) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 9003074072938827055186) (lf 3326245) (lf 3326245)))) (node (node (node (lf 73733) (lf 3342697) (lf 73733) (lf 73733)) (node (lf 1044936279962468488) (lf 1062954524816015372) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785989) (lf 1062924286098276360) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 828753596270444582) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44533509398537) (lf 100066027552796) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852204083) (lf 134155384815652) (lf 7852204083) (lf 7852204083)) (node (lf 12839366271999406669852) (lf 882782497342259212) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846250171) (lf 120952453726256) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 138550143057966) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 990896933730746424) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443613413) (lf 6936804515414115024916) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 7305793462074738245692) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564823) (lf 138552827412566) (lf 1564823) (lf 1564823)) (node (lf 128656686538890) (lf 1099005865245966440) (lf 128656686538890) (lf 128656686538890)) (node (lf 16980484331) (lf 115454224236580) (lf 16980484331) (lf 16980484331)) (lf 3391797)))) (node (node (node (node (lf 155659) (lf 3424585) (lf 155659) (lf 155659)) (node (lf 10846928735012546469894) (lf 666607518017028104) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 62127843434513) (lf 7231790284410349322248) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 1062950674377408548) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 15839232170) (lf 1004410478975811604) (lf 15839232170) (lf 15839232170)) (node (lf 16577650899) (lf 8560136001704948105224) (lf 16577650899) (lf 16577650899)) (node (lf 16712130743) (lf 7305793452179133595690) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 8043708243428550230044) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 1044940128319766570) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 9002857861673805905932) (lf 778331) (lf 778331)) (node (lf 141304224719069) (lf 9002839868166017318962) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85835946946058649289785356) (lf 123157785346106) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 1004418178778546244) (lf 1564855) (lf 1564855)) (node (lf 8121098345) (lf 7748515297854340235284) (lf 8121098345) (lf 8121098345)) (node (lf 3293453) (lf 9002902928456405270596) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 1004413776705437704) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211795902611) (lf 891787497707962376) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837160) (lf 990900775847247908) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537246859) (lf 92368640737296) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260750) (lf 105014500835364) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278171) (lf 990866690986868744) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554793) (lf 846777889042399280) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117108525670533) (lf 123156577386536) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 129755190755376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1098959680723779604) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 9003056040948131495986) (lf 1056887) (lf 1056887))) (node (node (lf 121508719763613) (lf 138552290541646) (lf 121508719763613) (lf 121508719763613)) (node (lf 118211393151111) (lf 1044957722384859206) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621449384) (lf 9002956945263654748180) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3490077) (lf 8560235114981610897478) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 1004393985764278284) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734814781461) (lf 7231889363602151653384) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 1099005860212703268) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 117657408552976) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 122609103093796) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 7453151215494289850380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812360888) (lf 909834881834975280) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 9150666016837537234984) (lf 14429642887) (lf 14429642887)) (node (lf 94902964506261946789871642) (lf 1044940128856637490) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7852597349) (lf 945837291111579668) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 9002902921859335503928) (lf 2023647) (lf 2023647))) (node (node (lf 778263) (lf 123159127523406) (lf 778263) (lf 778263)) (node (lf 1477224662940811272) (lf 134153237332048) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16846250155) (lf 93461709930532) (lf 16846250155) (lf 16846250155)) (lf 3309863))) (node (node (node (lf 92918464454791) (lf 3342701) (lf 92918464454791) (lf 92918464454791)) (node (lf 1342130966965370923) (lf 122605478903828) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 134704470319253) (lf 801715505831755784) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641205973) (lf 8560181054193896308774) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88520417976457) (lf 116558702215196) (lf 88520417976457) (lf 88520417976457)) (node (lf 3422855189) (lf 1004403883113906214) (lf 3422855189) (lf 3422855189)) (node (lf 123709890977949) (lf 1062926485121433612) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558109) (lf 990907372917112880) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537361555) (lf 116560447045686) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 1062972119954849848) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 7748461254658811691028) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 891816085681651772) (lf 17249018097) (lf 17249018097))) (node (node (lf 8191210140627507527822) (lf 131956428636256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535523139655) (lf 630578717038575624) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 134148203610148) (lf 16980484325) (lf 16980484325)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 1004393985495842824) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192721) (lf 7748299118475156291592) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 990895278289027108) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 15839232140) (lf 1004413777510744084) (lf 15839232140) (lf 15839232140)) (node (lf 15101255893) (lf 882780299124572168) (lf 15101255893) (lf 15101255893)) (node (lf 16577781943) (lf 9002902914162754109482) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 6715398561528040243240) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 105015306240048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 1044912086343876620) (lf 1827035) (lf 1827035)) (node (lf 141304224522429) (lf 882803388868755506) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663780156267462668) (lf 8855446063959214129210) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377182341) (lf 1062957277017636932) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803303) (lf 7453376399873705295892) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457297) (lf 1098986069003206724) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061863) (lf 1004423672310235144) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605092909203) (lf 990866690986508296) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663525096) (lf 115454224498724) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537246853) (lf 95667175669776) (lf 10537246853) (lf 10537246853)) (node (lf 62125695688745) (lf 12818186276) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510733439179) (lf 8560235080896750436360) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 101160438923312) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 116558232961156) (lf 113260972589096) (lf 116558232961156) (lf 116558232961156)) (node (lf 3825655849) (lf 1004403883919212594) (lf 3825655849) (lf 3825655849)) (node (lf 942183) (lf 9002758786880050085908) (lf 942183) (lf 942183)) (node (lf 974959) (lf 846777890384609336) (lf 974959) (lf 974959))) (node (node (lf 121508719730829) (lf 123159664394326) (lf 121508719730829) (lf 121508719730829)) (node (lf 126458200121478) (lf 1004418179181199434) (lf 126458200121478) (lf 126458200121478)) (node (lf 7315742795) (lf 9003056024455457079316) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 1044950569250865232) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 1004403881369075724) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 64327672045589) (lf 828737101985349640) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 882796790993518630) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 136349106503696) (lf 1187857) (lf 1187857)) (node (lf 102266796662930) (lf 122609640030244) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555816989) (lf 8707529812508821061644) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255135803) (lf 1044942872669356080) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450144256008) (lf 102266258800686) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 94905178124557991190806554) (lf 860290895269298232) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7315693637) (lf 1098959680723877908) (lf 7315693637) (lf 7315693637)) (node (lf 1827007) (lf 1044936275599687736) (lf 1827007) (lf 1827007))) (node (node (lf 1319055) (lf 117661971955796) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 1098993770618060882) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 1044928579017981988) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195179))) (node (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745452171) (lf 1004396185324437524) (lf 11745452171) (lf 11745452171)) (node (lf 16443416773) (lf 6936804508817045258248) (lf 16443416773) (lf 16443416773)) (node (lf 1135043461982863572) (lf 9003056034351061729318) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 87970662170764) (lf 131951865233436) (lf 87970662170764) (lf 87970662170764)) (node (lf 4094107669) (lf 1004413778718703654) (lf 4094107669) (lf 4094107669)) (node (lf 139103322218709) (lf 828739301008605196) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727329235005) (lf 1044956066809086000) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 138550679928886) (lf 12550627475) (lf 12550627475)) (node (lf 8389107771) (lf 1004411581171810364) (lf 8389107771) (lf 8389107771)) (node (lf 16040927463) (lf 7231970434992514236436) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 990895278289190972) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 138554572243056) (lf 6509830173) (lf 6509830173)) (node (lf 113813078204559) (lf 7231754255613330292744) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 891810587452260388) (lf 7584211023) (lf 7584211023)) (lf 3391803)))) (node (node (node (node (lf 80273610948740) (lf 3440975) (lf 80273610948740) (lf 80273610948740)) (node (lf 100617059360903) (lf 860285394489851912) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026183699) (lf 9002677715489687502856) (lf 63228026183699) (lf 63228026183699)) (node (lf 111225898279995991999184976) (lf 107757508788260) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887580933094851559428) (lf 3359103) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943850287122137102) (lf 990896931314827284) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 136354475983060) (lf 7453376393276635529224) (lf 136354475983060) (lf 136354475983060)) (node (lf 66528440393833) (lf 828760191729549360) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 107764957872176) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695248) (lf 828743699055018004) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139104127525053) (lf 8117459203021131530290) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572230805) (lf 1785946) (lf 121506572230805) (lf 121506572230805)) (node (lf 125358554259588) (lf 1004413780866187334) (lf 125358554259588) (lf 125358554259588)) (node (lf 132506789388457) (lf 909808493958610964) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424537) (lf 8707854102468317904964) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 1098953083654234120) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089988771796639890) (lf 747672308155727880) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986896979) (lf 134148203872292) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301739535) (lf 117657408552976) (lf 5301739535) (lf 5301739535)) (node (lf 1369155862660497448) (lf 122607894986788) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 121510733373595) (lf 8707908112678497615880) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283577) (lf 1098979471933243440) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 188435) (lf 123156577386536) (lf 188435) (lf 188435)) (node (lf 8120639529) (lf 882810542271004722) (lf 8120639529) (lf 8120639529)) (node (lf 1925349) (lf 8560054943508725055508) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 882806687403638840) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 131956428636256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4765294601) (lf 1062960575552520266) (lf 4765294601) (lf 4765294601)) (node (lf 7181262891) (lf 828753594659684388) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 1098999263142838352) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160329) (lf 1004411577950584844) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832804051) (lf 74772159791112) (lf 14832804051) (lf 14832804051)) (node (lf 8121131093) (lf 9002812839971183280166) (lf 8121131093) (lf 8121131093))) (node (node (lf 26939175837705) (lf 92369446043676) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089973376620322962) (lf 127558314950692) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725987057749) (lf 76969035464716) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 1044943972181000240) (lf 16980598971) (lf 16980598971))) (node (node (lf 1261038684136980488) (lf 117659421818926) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 103916399583387) (lf 891817741928415288) (lf 103916399583387) (lf 103916399583387)) (node (lf 6778560549) (lf 7305712375291212873748) (lf 6778560549) (lf 6778560549)) (node (lf 8658067569) (lf 9002956965054864048184) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 136353669906516) (lf 1269903) (lf 1269903)) (node (lf 129207314800843) (lf 1062972122370768988) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441399517284) (lf 107756703318052) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359023))) (node (node (node (lf 1812045835) (lf 3277173) (lf 1812045835) (lf 1812045835)) (node (lf 15771984011) (lf 801722103908155412) (lf 15771984011) (lf 15771984011)) (node (lf 134704470204565) (lf 8117396129536604045320) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 891806189405732906) (lf 8121147507) (lf 8121147507))) (node (node (lf 1812111379) (lf 116558702215196) (lf 1812111379) (lf 1812111379)) (node (lf 7852204053) (lf 1099000915765919782) (lf 7852204053) (lf 7852204053)) (node (lf 1135030266232520916) (lf 990868890009862156) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792886373586534460) (lf 1099005860212703280) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 131953610063926) (lf 14698373275) (lf 14698373275)) (node (lf 16980091067) (lf 1099000917242314812) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 7748479269057321205780) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 8560280145480326545468) (lf 3260675) (lf 3260675))) (node (node (lf 10805813393) (lf 9298239993616737894484) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998050958) (lf 9002641686692668473352) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194347) (lf 1098976173398310948) (lf 16175194347) (lf 16175194347)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 860264503768612872) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 6567707497755597504520) (lf 5436465169) (lf 5436465169)) (node (lf 16040943791) (lf 101160438923300) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 15906201741) (lf 860290892853379092) (lf 15906201741) (lf 15906201741)) (node (lf 12618104422856248672278) (lf 7305757404690416893960) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 9002812842170206535722) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 136349911810076) (lf 5570453523) (lf 5570453523)) (node (lf 11363464596172407341076) (lf 1004410480452206634) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1135030266232471708) (lf 828739302619283468) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067180221) (lf 7453313365971596410930) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237020685) (lf 9298167919530025418806) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 107764957970500) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 7305793440084505690132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 891820483728162884) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3227987) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981128999046) (lf 1004410478170505224) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12470512453668972421138) (lf 828737101985251336) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 132507192107241) (lf 1098986069003108388) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1206980094371930116) (lf 85771570872336) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 131403384938639) (lf 1062972117538930708) (lf 131403384938639) (lf 131403384938639)) (node (lf 16644833492) (lf 8560199052099731406856) (lf 16644833492) (lf 16644833492)) (node (lf 13872496543863466164280) (lf 1044932977064558640) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 696341) (lf 113260972589096) (lf 696341) (lf 696341)) (node (lf 9076653869361651925158) (lf 115461539381296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821469) (lf 945837291111481364) (lf 17248821469) (lf 17248821469)) (node (lf 9335178535360133824700) (lf 1098976173398556722) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506840682645) (lf 123159127523406) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687883271) (lf 990900782491205702) (lf 56630687883271) (lf 56630687883271)) (node (lf 1080992019110461608) (lf 1062930883168305172) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391773) (lf 990900775847329862) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 1004384090159480844) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045651) (lf 8117315064743311228936) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 1062970465587003428) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 138548129792016) (lf 13892722831) (lf 13892722831)) (node (lf 3959873587) (lf 108864469516324) (lf 3959873587) (lf 3959873587)) (node (lf 8191345281055680184474) (lf 6936642381429482881036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956185273) (lf 1062952873400696880) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 8855364989270316662824) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475176) (lf 105015306485810) (lf 136351858475176) (lf 136351858475176)) (node (lf 133056612319460) (lf 882786895388868628) (lf 133056612319460) (lf 133056612319460)) (node (lf 2056415) (lf 9002893914660080746552) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 138555109113976) (lf 270351) (lf 270351)) (node (lf 5436383241) (lf 122610311200848) (lf 5436383241) (lf 5436383241)) (node (lf 16040943819) (lf 990883183660941348) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 9003056064037875679324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 139273) (lf 3178861) (lf 139273) (lf 139273)) (node (lf 127555698237576) (lf 1098983321835044876) (lf 127555698237576) (lf 127555698237576)) (node (lf 134705007206611) (lf 1098953083654111240) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 8560118003799113007142) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907356971112272592904) (lf 102265050841116) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094058533) (lf 860285396503117862) (lf 4094058533) (lf 4094058533)) (node (lf 12839492372788973043740) (lf 76971182948364) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846119099) (lf 127550328799280) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 8265069182209072152622) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 1044940129259290680) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906676933) (lf 7231952420594004721684) (lf 15906676933) (lf 15906676933)) (node (lf 17249050873) (lf 882808886426894396) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826967) (lf 123159932829786) (lf 1826967) (lf 1826967)) (node (lf 128657491845258) (lf 1099005867393450088) (lf 128657491845258) (lf 128657491845258)) (node (lf 139104396091621) (lf 120952453464100) (lf 139104396091621) (lf 139104396091621)) (lf 3424565)))) (node (node (node (node (lf 1161938600137375748) (lf 3457353) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144907794660253702) (lf 1004384089891045384) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7584096337) (lf 7305577260705321746440) (lf 7584096337) (lf 7584096337)) (node (lf 8855513644349823500462) (lf 1098979471933243428) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 15839084684) (lf 891817739512496148) (lf 15839084684) (lf 15839084684)) (node (lf 16577650887) (lf 9002857859474782650376) (lf 16577650887) (lf 16577650887)) (node (lf 16577880279) (lf 8117450191423830261802) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 8855392004271011168284) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 1044957720505810986) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778327) (lf 882782498147827724) (lf 778327) (lf 778327)) (node (lf 141304224719037) (lf 846774591849726002) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127537679366701088780) (lf 131953878499386) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 1004423676336767044) (lf 1564847) (lf 1564847)) (node (lf 7584161833) (lf 8117450179329202356244) (lf 7584161833) (lf 7584161833)) (node (lf 3326221) (lf 8117477227315245695044) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 105012487913480) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361361107) (lf 909801896485879816) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507124990184) (lf 1044943972181000228) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 86321394720901) (lf 92368640737296) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 122606686879780) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978123) (lf 1044909887320621064) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130805) (lf 882806686598234160) (lf 16712130805) (lf 16712130805))) (node (node (lf 85771907383428) (lf 131952670539816) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515577) (lf 134153237332016) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 747678905225494548) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 9003074055346641010738) (lf 1056879) (lf 1056879))) (node (node (lf 103914386137229) (lf 123159530176596) (lf 103914386137229) (lf 103914386137229)) (node (lf 126458200178887) (lf 1098987173548294214) (lf 126458200178887) (lf 126458200178887)) (node (lf 1925227) (lf 8707854076080038838292) (lf 1925227) (lf 1925227)) (node (lf 3522845) (lf 9003002008747719229510) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 57728186064937) (lf 105012756086796) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135158293) (lf 7305676339897124077576) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 1099008059235991588) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 119856431841296) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 12818448420) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 666609716033650700) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 107757508788272) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 100067235512366) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 1044957721042681906) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047258181) (lf 990873288056373268) (lf 7047258181) (lf 7047258181)) (node (lf 2023615) (lf 8560199078488010473528) (lf 2023615) (lf 2023615))) (node (node (lf 86441664369572614215221262) (lf 131955220676686) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857751449608) (lf 1004423677276291154) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 15772246187) (lf 828755793682972708) (lf 15772246187) (lf 15772246187)) (lf 3326247))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 1342130966160039946) (lf 860278798225293332) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14832804037) (lf 8117369107938839773192) (lf 14832804037) (lf 14832804037)) (node (lf 139104664461525) (lf 9002902911963730853926) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 720655664502898824) (lf 117658213859356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852154917) (lf 1004406082137194534) (lf 7852154917) (lf 7852154917)) (node (lf 139103053766869) (lf 1098955282677268492) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926889492573) (lf 1044950569250865200) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10537361547) (lf 117659958689846) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 1098983324787834936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 8560117993903508357140) (lf 7047274567) (lf 7047274567)) (node (lf 17249018081) (lf 8117459208518689669180) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929465358) (lf 630578717843881992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399416036) (lf 828760191729549348) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3506487)))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 860280996443275272) (lf 127005338443943) (lf 127005338443943)) (node (lf 12396716473473078771728) (lf 8117233999950018412552) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 70926084186161) (lf 1044938474622779428) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 105013293219860) (lf 1433647) (lf 1433647)) (node (lf 16711868629) (lf 7748515291257270468616) (lf 16711868629) (lf 16711868629)) (node (lf 16577650871) (lf 1098971775352045610) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 6862972514117985091624) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 105015708942384) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 9003056020057410568204) (lf 1827031) (lf 1827031)) (node (lf 139104664527069) (lf 8560172053591711318066) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736230924) (lf 1687630) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15302557893) (lf 1098986074036666436) (lf 15302557893) (lf 15302557893)) (node (lf 132506789404841) (lf 891794095449096212) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522833) (lf 8117513256112264724548) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 1044957718224109576) (lf 26940786663433) (lf 26940786663433)) (node (lf 133605361344659) (lf 1044909887320260616) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 120952453726244) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 100065222246416) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688721) (lf 105015306240036) (lf 62125695688721) (lf 62125695688721)) (node (lf 138003542139091) (lf 9002956938666584981512) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130745) (lf 990893079265738800) (lf 16712130745) (lf 16712130745))) (node (node (lf 954848892909928580) (lf 116559507521576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120639543) (lf 860290894866645042) (lf 8120639543) (lf 8120639543)) (node (lf 942187) (lf 765693303735009300) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 8560136028093227171896) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6936696433977169445004) (lf 131955757547606) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575865442438) (lf 1004423676739420234) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7315742763) (lf 9003074038853966594068) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 1062964968028782672) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 1004406080392364044) (lf 101716168335497) (lf 101716168335497)) (node (lf 64327135043605) (lf 846751500763267080) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 91264834207782) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175854093) (lf 138548129792016) (lf 26939175854093) (lf 26939175854093)) (node (lf 133053390700723) (lf 120959097602084) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725718605909) (lf 9002677717688710758412) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599027) (lf 1062957271447273520) (lf 16980599027) (lf 16980599027))) (node (node (lf 1261025489326342152) (lf 8855274920576303972398) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 103916399648939) (lf 1004406083345154104) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693605) (lf 6789203541226405904404) (lf 7315693605) (lf 7315693605)) (node (lf 9445859000902036996286) (lf 1062950674377605176) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 119860995244116) (lf 1564833) (lf 1564833)) (node (lf 1486237360290619402) (lf 1044956072647655516) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13429788193594314408036) (lf 97859890708516) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244331))) (node (node (node (lf 92368171745412) (lf 3506545) (lf 92368171745412) (lf 92368171745412)) (node (lf 15772016811) (lf 105013292957716) (lf 15772016811) (lf 15772016811)) (node (lf 14295802005) (lf 7231952413996934955016) (lf 14295802005) (lf 14295802005)) (node (lf 1117027414004498644) (lf 9003074048749571244070) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 87970662170760) (lf 136349911810076) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852236857) (lf 1004418176765280294) (lf 7852236857) (lf 7852236857)) (node (lf 123709890928797) (lf 846753699786522636) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419772) (lf 1062970465587003440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 116560447045686) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 122608163618876) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 7305757411287486660628) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 1044938474622943292) (lf 3195139) (lf 3195139))) (node (node (lf 270353) (lf 138555109113976) (lf 270353) (lf 270353)) (node (lf 131405532684431) (lf 630578719991365640) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 97861903990820) (lf 7584210991) (lf 7584210991)) (lf 3440955)))) (node (node (node (node (lf 1089541) (lf 3457359) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 860288693024784392) (lf 127005875364007) (lf 127005875364007)) (node (lf 12470512453668972429395) (lf 747672307484622856) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 111225344864161882050265136) (lf 945863679390810148) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9887580933094851559428) (lf 3383707) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 91277957943849737030778894) (lf 1004423673115541524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15034138836) (lf 891787498379329544) (lf 15034138836) (lf 15034138836)) (node (lf 70926621122665) (lf 846774590507466800) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1946329107) (lf 8855256902879259574312) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669479) (lf 108864469516336) (lf 135802102669479) (lf 135802102669479)) (node (lf 12986944728738600452128) (lf 846758097832935444) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445872513900345131228) (lf 9002902918560800620594) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914386186381) (lf 1835104) (lf 103914386186381) (lf 103914386186381)) (node (lf 125358554259588) (lf 108864469598278) (lf 125358554259588) (lf 125358554259588)) (node (lf 136904835899561) (lf 9002920916466635718676) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490073) (lf 9003002007648207601732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 1098983321566609416) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970819895442) (lf 6789149491433807593480) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 7718199347) (lf 990907372917112868) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 119856431841296) (lf 5301985295) (lf 5301985295)) (node (lf 11216124826914795094032) (lf 105015977410596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003542139035) (lf 9003056017858387312648) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712114409) (lf 882808885621522480) (lf 16712114409) (lf 16712114409))) (node (node (lf 188423) (lf 131952670539816) (lf 188423) (lf 188423)) (node (lf 136901614297257) (lf 1004410480989077554) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990885) (lf 9002776801278559600660) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 7748515317645549535288) (lf 2105567) (lf 2105567))) (node (node (lf 8117414155484147122316) (lf 136354475212896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047094343) (lf 1098989372571549770) (lf 7047094343) (lf 7047094343)) (node (lf 16040960235) (lf 846767993437601828) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 1099005860212703312) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 101166412513416) (lf 1004423672578670604) (lf 101166412513416) (lf 101166412513416)) (node (lf 14295916741) (lf 945830694041813000) (lf 14295916741) (lf 14295916741)) (node (lf 8389566549) (lf 6936804525309719674918) (lf 8389566549) (lf 8389566549))) (node (node (lf 44531361882121) (lf 92369446043676) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094107699) (lf 129755190755364) (lf 4094107699) (lf 4094107699)) (node (lf 53332555767837) (lf 801717702841630732) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315739) (lf 1098987168514752560) (lf 16846315739) (lf 16846315739))) (node (node (lf 1261038684136964104) (lf 123156980039726) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 138001394393259) (lf 1004411580903374904) (lf 138001394393259) (lf 138001394393259)) (node (lf 15906709733) (lf 801722102901522452) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 8707908139066776682552) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564827) (lf 138552693194836) (lf 1564827) (lf 1564827)) (node (lf 129206509461643) (lf 1098999268176199772) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441600868452) (lf 108856349163556) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3211569))) (node (node (node (lf 2885787659) (lf 3309941) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 1004400583371014164) (lf 102816082649227) (lf 102816082649227)) (node (lf 9003002017000365523092) (lf 8560117987306438590472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 93463857463338) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 117658213859356) (lf 3422724115) (lf 3422724115)) (node (lf 4093943829) (lf 105014769352746) (lf 4093943829) (lf 4093943829)) (node (lf 1008927827197329564) (lf 1098955282677366796) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139105067245805) (lf 1099008059235991600) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 136351656640566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 891820491177246788) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 8117414150532183326740) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 9003002003250161090620) (lf 3285391) (lf 3285391))) (node (node (lf 15100813469) (lf 8855446081551400173658) (lf 15100813469) (lf 15100813469)) (node (lf 1071978770998018190) (lf 666607514057605128) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194343) (lf 846777889042399268) (lf 16175194343) (lf 16175194343)) (lf 3178821))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 666607515869544456) (lf 30239724216359) (lf 30239724216359)) (node (lf 62128917192783) (lf 6789068426640514777096) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911055) (lf 945857082320945188) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (node (lf 15906349197) (lf 1004406080929234964) (lf 15906349197) (lf 15906349197)) (node (lf 12618104422856248573974) (lf 846751502105542664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 6936804527508742930474) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 138548935098396) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950966112276) (lf 945860936517435434) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1826911) (lf 9002839847275296391180) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 828760193340211250) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569877) (lf 1523770) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 122608700489796) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 7453367392674450538516) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 7748524331441874059332) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 891817738707189768) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410953392339) (lf 846751500763168776) (lf 120410953392339) (lf 120410953392339)) (node (lf 141303419347177) (lf 909835981346619428) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321394720907) (lf 85771570872336) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 1098983322371915796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794139) (lf 9002920909869565952008) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 1062947375842476080) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5704491029) (lf 116559507521576) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651925142) (lf 122610311200816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304993) (lf 990873288056274964) (lf 15101304993) (lf 15101304993)) (node (lf 9445872510601273245884) (lf 8560280139982768406578) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914654638221) (lf 131955220676686) (lf 103914654638221) (lf 103914654638221)) (node (lf 12027736550504854511622) (lf 1004423676470984774) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1117020816129425576) (lf 1098959680724140052) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440925) (lf 1044943972181082182) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999397) (lf 105012755988492) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995624981) (lf 8560036922513145774088) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 1098999263142838308) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 113259361976336) (lf 11745222795) (lf 11745222795)) (node (lf 7717969971) (lf 122608834625572) (lf 7717969971) (lf 7717969971)) (node (lf 9224371956933029675162) (lf 7231790286609372577804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018041) (lf 1098981670956531760) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642899) (lf 8855419032465845207080) (lf 14429642899) (lf 14429642899)) (node (lf 16644513960) (lf 990896933328093234) (lf 16644513960) (lf 16644513960)) (node (lf 1876069) (lf 909808493555744788) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 891813886658396216) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 116562057658446) (lf 221207) (lf 221207)) (node (lf 7046995977) (lf 127556167467088) (lf 7046995977) (lf 7046995977)) (node (lf 16040943787) (lf 1044926379994693668) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 9003074078436385194076) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2751602697) (lf 3244397) (lf 2751602697) (lf 2751602697)) (node (lf 1400875) (lf 1099000914021089292) (lf 1400875) (lf 1400875)) (node (lf 121510330785941) (lf 6789203534629336137736) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 8117450189224807006246) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82209907429036952849072136) (lf 1277980) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094058517) (lf 1004400584578973734) (lf 4094058517) (lf 4094058517)) (node (lf 123709890978005) (lf 990868890009763852) (lf 123709890978005) (lf 123709890978005)) (node (lf 9298289549712696230074) (lf 129749620490288) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 102266795671606) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 1044957721445335096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443547845) (lf 7453313349478921994260) (lf 16443547845) (lf 16443547845)) (node (lf 17249050865) (lf 8117450201319434911804) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564815) (lf 131956025983066) (lf 1564815) (lf 1564815)) (node (lf 1053962173398212746) (lf 1099008064269221996) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16175177957) (lf 127550328537124) (lf 16175177957) (lf 16175177957)) (lf 3359031)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 10847144912192706764806) (lf 105012487553032) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6510223377) (lf 7453151213295266594824) (lf 6510223377) (lf 6510223377)) (node (lf 1974385) (lf 891816085010481188) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 129754989936780) (lf 1004411578487455764) (lf 129754989936780) (lf 129754989936780)) (node (lf 14430036119) (lf 7305793433487435923464) (lf 14430036119) (lf 14430036119)) (node (lf 16577880247) (lf 8560172049193664806954) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 8043744272225569259548) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1098983323848310826) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 8117450174931155845132) (lf 778319) (lf 778319)) (node (lf 141304224653533) (lf 8117414167024857743410) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280084) (lf 136351925076026) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 1044942878508122180) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 8560172037099036901396) (lf 8121032745) (lf 8121032745)) (node (lf 3375377) (lf 9002920942854914785348) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 122604673957896) (lf 22542605918217) (lf 22542605918217)) (node (lf 133604958691475) (lf 74772159692808) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663541484) (lf 1098987168514752548) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731940485) (lf 8264898028930557345808) (lf 9731940485) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 105014769303588) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626072694859) (lf 1062924286098538504) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554745) (lf 891813885987192880) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 954848892909928580) (lf 136350717116456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466999) (lf 860288695843356722) (lf 466999) (lf 466999)) (node (lf 942181) (lf 6936723450620822208532) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 7231970454783723536440) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 131955623329876) (lf 121506572181645) (lf 121506572181645)) (node (lf 117661570228358) (lf 1099000917913403462) (lf 117661570228358) (lf 117661570228358)) (node (lf 7449976939) (lf 9003001981259928535060) (lf 7449976939) (lf 7449976939)) (node (lf 3359007) (lf 9003056051943247773766) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 860285394758287372) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672045637) (lf 8560054936911655288840) (lf 64327672045637) (lf 64327672045637)) (node (lf 16309182643) (lf 801731996492890150) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 123154966773776) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 14965932068) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332555817045) (lf 7748299120674179547148) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389615707) (lf 945863679390810160) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870385950048390) (lf 100067235512366) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 1098983324385181746) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 1044916484390125588) (lf 7047258149) (lf 7047258149)) (node (lf 1958111) (lf 9002920936257845018680) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 136353267253326) (lf 1319067) (lf 1319067)) (node (lf 1477237857751433224) (lf 1044950575089516626) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 9224444023324234301610) (lf 891806189405683748) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424553))) (node (node (node (lf 756683911430455428) (lf 3441009) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1342130966965346314) (lf 1004393986301149204) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16443482325) (lf 8560090965708674318344) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040563618513108) (lf 9002920926362240368678) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 720655664502898824) (lf 119857237147676) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852154901) (lf 1004410480183771174) (lf 7852154901) (lf 7852154901)) (node (lf 121510733455517) (lf 9002758782482003574796) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329366109) (lf 1062964968028782640) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 131953610063926) (lf 12550643867) (lf 12550643867)) (node (lf 1548349) (lf 1099000916973879352) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 8707691946493453205524) (lf 7047274535) (lf 7047274535)) (node (lf 17248952545) (lf 8560181066288524214332) (lf 17248952545) (lf 17248952545))) (node (node (lf 270365) (lf 138553498501216) (lf 270365) (lf 270365)) (node (lf 100949364644900102929432590) (lf 6789032397843495747592) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 846774590507466788) (lf 1957999) (lf 1957999)) (lf 3522871)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 1004396184519131144) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728595) (lf 8559955857719852957704) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 1098981670956531748) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 122605479264276) (lf 26941189349415) (lf 26941189349415)) (node (lf 16711950551) (lf 8560172030501967134728) (lf 16711950551) (lf 16711950551)) (node (lf 9150697582724241866934) (lf 9003056036550084984874) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 95668786282536) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 122607894986800) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 81367081975828) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 9002893911361545863218) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86322065875085) (lf 1736788) (lf 86322065875085) (lf 86322065875085)) (node (lf 14228693124) (lf 1099000917779185732) (lf 14228693124) (lf 14228693124)) (node (lf 136904835915945) (lf 8560181044298291658772) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375385) (lf 9002956971651933814852) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3473751) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 1062954524547579912) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089990970954121427) (lf 1062924286098178056) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 7852679251) (lf 127550328799268) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 1179664) (lf 1171471) (lf 1171471)) (node (lf 62125695639569) (lf 122607492284452) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510733439131) (lf 8560280116893024223240) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283625) (lf 1044936275599491120) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 116558702747780) (lf 117659019165736) (lf 116558702747780) (lf 116558702747780)) (node (lf 466985) (lf 846774592856358962) (lf 466985) (lf 466985)) (node (lf 1594336947366314084) (lf 6936741465019331723284) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 2105595) (lf 9002857885863061717048) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 138552827412566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436399685) (lf 1044946177043005514) (lf 5436399685) (lf 5436399685)) (node (lf 7449960523) (lf 765703198936973348) (lf 7449960523) (lf 7449960523)) (node (lf 3522847) (lf 1098993765584617552) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 882810539720867852) (lf 128105521160359) (lf 128105521160359)) (node (lf 12544308438262509879316) (lf 882780298319101960) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 1044926379994775590) (lf 8389599349) (lf 8389599349))) (node (node (lf 44531361898509) (lf 9298113855443775946768) (lf 44531361898509) (lf 44531361898509)) (node (lf 133053122240658) (lf 122610311200804) (lf 133053122240658) (lf 133053122240658)) (node (lf 51133398294557) (lf 747674506507878412) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 1098986069003108400) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261038684136980500) (lf 1425454) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 103916399648923) (lf 882810542673657912) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852564549) (lf 6936777493816350752788) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 1098979471933440056) (lf 2105473) (lf 2105473))) (node (node (lf 1826977) (lf 123159530176596) (lf 1826977) (lf 1826977)) (node (lf 1486246156383641610) (lf 1044957723861254236) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1639371844329750628) (lf 101158828245028) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3309867))) (node (node (node (lf 92368641532038) (lf 3539313) (lf 92368641532038) (lf 92368641532038)) (node (lf 12550758539) (lf 122605479002132) (lf 12550758539) (lf 12550758539)) (node (lf 16443416725) (lf 7305739390291907379208) (lf 16443416725) (lf 16443416725)) (node (lf 1135041812513980628) (lf 801734195516145706) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 87970662154376) (lf 138548935098396) (lf 87970662154376) (lf 87970662154376)) (node (lf 3825508373) (lf 1004423674323501094) (lf 3825508373) (lf 3825508373)) (node (lf 139103322218653) (lf 882782497342357516) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 1098999263142838320) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 119858981978166) (lf 12550627467) (lf 12550627467)) (node (lf 8389107741) (lf 1044940129527726140) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 7453331363877431509012) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 1062952873400860732) (lf 3219847) (lf 3219847))) (node (node (lf 794657) (lf 8265105228598277226574) (lf 794657) (lf 794657)) (node (lf 1071978770998051014) (lf 7748263089678137262088) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449960495) (lf 990889780730806308) (lf 7449960495) (lf 7449960495)) (lf 3506491)))) (node (node (node (node (lf 872488965) (lf 3490127) (lf 872488965) (lf 872488965)) (node (lf 819750800968704134) (lf 1004403881100640264) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12470404365078758055954) (lf 765686706262540296) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 111225898279995991998988336) (lf 990899676335603748) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1206973497100812292) (lf 3408255) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 96218744414351) (lf 1044940126843371540) (lf 96218744414351) (lf 96218744414351)) (node (lf 136354475983060) (lf 7748524298456525225992) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872528070710259515496) (lf 882803388063301680) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 237589) (lf 102265856147496) (lf 237589) (lf 237589)) (node (lf 100617327796375) (lf 122608834625584) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 882786895388770324) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131196) (lf 9002920932959310135346) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506572230797) (lf 1966192) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 122608834707526) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 945837291111841812) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522841) (lf 9003056050843736145988) (lf 3522841) (lf 3522841)))) (node (node (node (lf 882786900221427845) (lf 3391835) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31339370061861) (lf 1098953083654496264) (lf 31339370061861) (lf 31339370061861)) (node (lf 1089990970954113170) (lf 7231871349203642138632) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577896691) (lf 1044950569250865188) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 123154966773776) (lf 9731956875) (lf 9731956875)) (node (lf 1369155862660497424) (lf 122608163455012) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 138003407855819) (lf 9003074032256896827400) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238713) (lf 103359462211632) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 450583) (lf 136350717116456) (lf 450583) (lf 450583)) (node (lf 12416630952) (lf 891817741525762098) (lf 12416630952) (lf 12416630952)) (node (lf 1925351) (lf 801722100888240148) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 8117450199120411656248) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615890572) (lf 138553498501216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5436399625) (lf 1099000918181838922) (lf 5436399625) (lf 5436399625)) (node (lf 16846266603) (lf 882796790993436708) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 1099008059235991632) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1140924423) (lf 3228009) (lf 1140924423) (lf 1140924423)) (node (lf 127555698237606) (lf 1044940126306500620) (lf 127555698237606) (lf 127555698237606)) (node (lf 16443416787) (lf 990866690986606600) (lf 16443416787) (lf 16443416787)) (node (lf 112434676557187077582389332) (lf 7231952430489609371686) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 44532435656717) (lf 95667980976156) (lf 44532435656717) (lf 44532435656717)) (node (lf 3825623077) (lf 129757338239012) (lf 3825623077) (lf 3825623077)) (node (lf 68725987057693) (lf 828739301008506892) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 111056043720752) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 131953073193006) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1004413779926663224) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443580645) (lf 8560090972305744085012) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 9003056044246666379320) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 119861129461846) (lf 1826971) (lf 1826971)) (node (lf 128657491869899) (lf 1099000919389798492) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104396091627) (lf 111055640854564) (lf 139104396091627) (lf 139104396091627)) (lf 3244337))) (node (node (node (lf 5033271307) (lf 3342709) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064422538) (lf 860288693830090772) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1761367) (lf 8707691939896383438856) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 945849385739485226) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 119857237147676) (lf 5570207763) (lf 5570207763)) (node (lf 7852236837) (lf 860285396771553322) (lf 7852236837) (lf 7852236837)) (node (lf 9298167940976811344028) (lf 9002812825677532119052) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067245789) (lf 6936804531906789441586) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 1004411581708681284) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 8560136008302017871892) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 8707908141265799938108) (lf 3293443) (lf 3293443))) (node (node (lf 15100813457) (lf 9298240000213807661152) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092016033906830) (lf 6124985639985762959368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 882806686598234148) (lf 16175194319) (lf 16175194319)) (lf 3227973))))) (node (node (node (node (node (lf 155655) (lf 3375433) (lf 155655) (lf 155655)) (node (lf 56627600613383) (lf 860268901815189512) (lf 56627600613383) (lf 56627600613383)) (node (lf 53331750412305) (lf 6936642379230459625480) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911023) (lf 1044936275599491108) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (node (lf 12617859212) (lf 882810540257738772) (lf 12617859212) (lf 12617859212)) (node (lf 14430134471) (lf 8117414143935113560072) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 8560118005998136262698) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 7896134290838605381660) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 1004423674591936554) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 846753701128798220) (lf 794719) (lf 794719)) (node (lf 141304224719085) (lf 8707691962986127622194) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569869) (lf 116560715481146) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 945863686705791044) (lf 1564859) (lf 1564859)) (node (lf 7584161895) (lf 882786896194338836) (lf 7584161895) (lf 7584161895)) (node (lf 3244301) (lf 8560181070686570725444) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3293523) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 1004411577682149384) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 882780298319003656) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837160) (lf 108857020432420) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940491) (lf 6420223621556246741008) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664260774) (lf 1099000914557960212) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 945830694042075144) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 1098976173398310960) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 117108525670547) (lf 117659019165736) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 127556167467056) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 1044916484390027284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056891) (lf 9003001997752602951730) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682637) (lf 136353267253326) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 1044943978019749958) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465768) (lf 8117513229723985657876) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3473693) (lf 1098987168514834502) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 122604942032908) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 9002758780282980319240) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 1062977062656868388) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 116557896908816) (lf 13892706443) (lf 13892706443)) (node (lf 7718002739) (lf 111063492804644) (lf 7718002739) (lf 7718002739)) (node (lf 9224371956933029609626) (lf 7305577262904345001996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712016057) (lf 891820483057057840) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282159239) (lf 8855446054063609479208) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 1004423675128807474) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 81369229557780) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 8560181064089500958776) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 119860592590926) (lf 188431) (lf 188431)) (node (lf 7047094281) (lf 127558314950736) (lf 7047094281) (lf 7047094281)) (node (lf 16846250187) (lf 1062940778772611108) (lf 16846250187) (lf 16846250187)) (lf 3227943))) (node (node (node (lf 335881) (lf 3309933) (lf 335881) (lf 335881)) (node (lf 1342104577880973322) (lf 105013292859412) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 134704470319301) (lf 7231925392399170682888) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 8560172046994641551398) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724190736521) (lf 113260167282716) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852236851) (lf 860288695038050342) (lf 7852236851) (lf 7852236851)) (node (lf 139103322218715) (lf 1044912086343516172) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072701) (lf 134148203872304) (lf 2072701) (lf 2072701))) (node (node (lf 85232590957988797898440714) (lf 1490998) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 1062954527768805432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1099008067021611204) (lf 828743700665794580) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050849) (lf 8560172059089269456956) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826959) (lf 138553095848026) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 5460866824533992112136) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 129749620228132) (lf 16980517101) (lf 16980517101)) (lf 3408183)))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 122604673597448) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965201) (lf 666607517010395144) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695761) (lf 103359462211620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 129754989936780) (lf 909832138022010900) (lf 129754989936780) (lf 129754989936780)) (node (lf 9076798001593970114710) (lf 7453367386077380771848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 8560181056392919564330) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 8855446047466539712540) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1099000916034355242) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 990868890010124300) (lf 1843423) (lf 1843423)) (node (lf 141304224653501) (lf 9002857882564526833714) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280076) (lf 138550948364346) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459221260487139332) (lf 1044957722250641476) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 108807751488355205487820840) (lf 9002893894868871446548) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440913) (lf 1044942872669454404) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 1004418174752014344) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361377491) (lf 945830694041714696) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541480) (lf 1044946171204288548) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537279629) (lf 8855193839290336739344) (lf 10537279629) (lf 10537279629)) (node (lf 26941189333009) (lf 122606955348004) (lf 26941189333009) (lf 26941189333009)) (node (lf 104576584825608357357961242) (lf 1098953083654373384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130793) (lf 909828284765110320) (lf 16712130793) (lf 16712130793))) (node (node (lf 116558702747794) (lf 138549740404776) (lf 116558702747794) (lf 116558702747794)) (node (lf 8120639543) (lf 828760194346844210) (lf 8120639543) (lf 8120639543)) (node (lf 876647) (lf 8560036929110215540756) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 7305757431078695960632) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730837) (lf 138552693194836) (lf 121508719730837) (lf 121508719730837)) (node (lf 126457663250566) (lf 122609103142986) (lf 126457663250566) (lf 126457663250566)) (node (lf 8255283307) (lf 8707908119275567382548) (lf 8255283307) (lf 8255283307)) (node (lf 3408159) (lf 1098989367538090058) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 860288693293219852) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132995510293) (lf 9002776794681489833992) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056519836713138) (lf 828753594659766310) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 131951059927056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133603213598867) (lf 115461539381284) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 8559955859918876213260) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 990899676335603760) (lf 8389615675) (lf 8389615675))) (node (node (lf 3825377289) (lf 8855256906177794457646) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558541550600218) (lf 1099000916571226162) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 1062930883168043028) (lf 7852630117) (lf 7852630117)) (node (lf 1958079) (lf 990893079265935416) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 138552290541646) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 1044957723190165586) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 93463857414180) (lf 1941613) (lf 1941613)) (lf 3162411))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550791339) (lf 860280997248581652) (lf 12550791339) (lf 12550791339)) (node (lf 14832803989) (lf 9002812823478508863496) (lf 14832803989) (lf 14832803989)) (node (lf 1135043461982863588) (lf 1044926379995037734) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 79724123619464) (lf 123155772080156) (lf 79724123619464) (lf 79724123619464)) (node (lf 4094107685) (lf 1004411579695415334) (lf 4094107685) (lf 4094107685)) (node (lf 139103053766813) (lf 9002776796880513089548) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366077) (lf 1098993765584617520) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 136351656640566) (lf 14698127515) (lf 14698127515)) (node (lf 4094124061) (lf 882810542942093372) (lf 4094124061) (lf 4094124061)) (node (lf 6912794663) (lf 9002839851673342902292) (lf 6912794663) (lf 6912794663)) (node (lf 1157563659344281824) (lf 9002902924058358759484) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 2214830097) (lf 136355548954736) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717255) (lf 6936606350433440595976) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211051) (lf 882803388063301668) (lf 7584211051) (lf 7584211051)) (lf 3359035)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 105012487651336) (lf 127005875314855) (lf 127005875314855)) (node (lf 50033618231379) (lf 8707529810309797806088) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129454063665) (lf 891820483057057828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 1004418175557320724) (lf 26941189316623) (lf 26941189316623)) (node (lf 16711950549) (lf 9002893888271801679880) (lf 16711950549) (lf 16711950549)) (node (lf 2039929) (lf 9003074050948594499626) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 105015977410608) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 801722100888141844) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 891810588123512882) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186389) (lf 1753174) (lf 103914386186389) (lf 103914386186389)) (node (lf 15302434948) (lf 909835989198389318) (lf 15302434948) (lf 15302434948)) (node (lf 136905372803301) (lf 9002902902068126203924) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408153) (lf 8560280149878373056580) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 1062972116733624328) (lf 31338833174537) (lf 31338833174537)) (node (lf 981902380739747986) (lf 1098953083654012936) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7852679219) (lf 129749620490276) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 116557896908816) (lf 3154255887) (lf 3154255887)) (node (lf 1369121227842846736) (lf 105015708942372) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 138003542139083) (lf 9003001974662858768392) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018101) (lf 1062950674377408560) (lf 17249018101) (lf 17249018101))) (node (node (lf 1237015) (lf 119858042454056) (lf 1237015) (lf 1237015)) (node (lf 991289) (lf 1004406082942500914) (lf 991289) (lf 991289)) (node (lf 1892581) (lf 7231889370199221420052) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 7305793459875714990136) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 123159932829786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047012421) (lf 1044957722653294666) (lf 7047012421) (lf 7047012421)) (node (lf 8255266859) (lf 91262686642212) (lf 8255266859) (lf 8255266859)) (node (lf 3178789) (lf 1044956066809086032) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 891817738975625228) (lf 128104447402121) (lf 128104447402121)) (node (lf 12544308434414017740820) (lf 891787497708060680) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131109) (lf 1098969576328527910) (lf 8121131109) (lf 8121131109))) (node (node (lf 26939175854089) (lf 9298239956233342550032) (lf 26939175854089) (lf 26939175854089)) (node (lf 133053390676114) (lf 127556167467044) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725718605853) (lf 765688905285795852) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 108857020432432) (lf 16980599003) (lf 16980599003))) (node (node (lf 1261038683465875464) (lf 116559910174766) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 138001394393267) (lf 1004410481391730744) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564517) (lf 7231925398996240449556) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 8560235107285029503032) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 131955623329876) (lf 1269911) (lf 1269911)) (node (lf 1486246157188947978) (lf 1062970471157170268) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1639378441600868458) (lf 103358119936036) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3326251))) (node (node (node (lf 92368641532036) (lf 3228021) (lf 92368641532036) (lf 92368641532036)) (node (lf 15772115115) (lf 860285395295158292) (lf 15772115115) (lf 15772115115)) (node (lf 134705007206549) (lf 828737103596027912) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982748884) (lf 882798990016774186) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1204243) (lf 113260167282716) (lf 1204243) (lf 1204243)) (node (lf 7852204069) (lf 1098983323579875366) (lf 7852204069) (lf 7852204069)) (node (lf 139103053717661) (lf 76971183046668) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672121417788) (lf 1062977062656868400) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 123157516910646) (lf 14698111115) (lf 14698111115)) (node (lf 12685107357) (lf 1044957721713770556) (lf 12685107357) (lf 12685107357)) (node (lf 15638257831) (lf 846758099175309332) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 1098981670956695612) (lf 3227907) (lf 3227907))) (node (node (lf 6509830161) (lf 8265123246295321624660) (lf 6509830161) (lf 6509830161)) (node (lf 999912930287337614) (lf 8117197971152999383048) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449731119) (lf 1044932977064558628) (lf 7449731119) (lf 7449731119)) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3293521) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531660455) (lf 1004406080123928584) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12470512451469814947858) (lf 74770012209160) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 111225898279995991730552880) (lf 1044942872669356068) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1206980094371930122) (lf 3506559) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 131403384971431) (lf 1044957719029415956) (lf 131403384971431) (lf 131403384971431)) (node (lf 16644751572) (lf 8560181037701221892104) (lf 16644751572) (lf 16644751572)) (node (lf 113643749955258445950943288) (lf 97861903990832) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5704491029) (lf 102265856147496) (lf 5704491029) (lf 5704491029)) (node (lf 135801968418983) (lf 111063492804656) (lf 135801968418983) (lf 135801968418983)) (node (lf 106390194929471084095471648) (lf 891794094777729044) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872513900345000124) (lf 990889780731052082) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 88521223348365) (lf 2031736) (lf 88521223348365) (lf 88521223348365)) (node (lf 5839118407) (lf 945864786217418822) (lf 5839118407) (lf 5839118407)) (node (lf 1117024664621465828) (lf 990873288056635412) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244315) (lf 9003074065242245660740) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3244381) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 1099000913752653832) (lf 26940786647049) (lf 26940786647049)) (node (lf 1744981) (lf 7305658325498614562824) (lf 1744981) (lf 1744981)) (node (lf 16846332147) (lf 1098993765584617508) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 131951059927056) (lf 9731956871) (lf 9731956871)) (node (lf 1369155862660448272) (lf 107764957872164) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 138003407855771) (lf 666609713080860684) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712114361) (lf 990895278289027120) (lf 16712114361) (lf 16712114361))) (node (node (lf 712727) (lf 138549740404776) (lf 712727) (lf 712727)) (node (lf 136351858475176) (lf 1004411580500721714) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990887) (lf 828743699055116308) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 8560172056890246201400) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 136355548954736) (lf 270363) (lf 270363)) (node (lf 7047012361) (lf 122609640030288) (lf 7047012361) (lf 7047012361)) (node (lf 15906726091) (lf 891803990382395428) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 9003002015344788996178) (lf 3309861) (lf 3309861)))) (node (node (node (lf 73735) (lf 3309929) (lf 73735) (lf 73735)) (node (lf 127554691580040) (lf 1044957718492545036) (lf 127554691580040) (lf 127554691580040)) (node (lf 14295916693) (lf 1044909887320358920) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028083) (lf 7305739406784581795878) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44533509398541) (lf 100066027552796) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825623061) (lf 134153237332004) (lf 3825623061) (lf 3825623061)) (node (lf 68725718556701) (lf 846753699786424332) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250203) (lf 115454224498736) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378259) (lf 136351119769646) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109995) (lf 105015709139000) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638241477) (lf 9002812830075578630164) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 9003074058645175894072) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237135) (lf 136353804124246) (lf 1237135) (lf 1237135)) (node (lf 119860593516682) (lf 1062977070374420584) (lf 119860593516682) (lf 119860593516682)) (node (lf 16175177963) (lf 5369102372) (lf 16175177963) (lf 16175177963)) (lf 3326257))) (node (node (node (lf 5033385995) (lf 3252619) (lf 5033385995) (lf 5033385995)) (node (lf 12684976269) (lf 828743701672427540) (lf 12684976269) (lf 12684976269)) (node (lf 12618104422856248672326) (lf 9002839845076273135624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147447) (lf 1062942977795948586) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 123155772080156) (lf 5570224147) (lf 5570224147)) (node (lf 7852236821) (lf 860288695306485802) (lf 7852236821) (lf 7852236821)) (node (lf 1135030266232520860) (lf 6936804511016068513804) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245757) (lf 7231952437086679138354) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15944730714125) (lf 8043708257722201391158) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198940) (lf 909834889686761540) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 8707709960891962720276) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 9003056046445689634876) (lf 3318163) (lf 3318163))) (node (node (lf 123156108116112) (lf 122605479125012) (lf 123156108116112) (lf 123156108116112)) (node (lf 6510223439) (lf 6272559592575707807752) (lf 6510223439) (lf 6510223439)) (node (lf 16175194287) (lf 891813885987192868) (lf 16175194287) (lf 16175194287)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p35731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130628884c087ef14541fb43f58a2a0fd21fdc51507f50c8e1c48322864f0e24193432987120ca21b5c38706d50d961c3836486c70e1c1b1448f8a26123a190c38906410c961c483248993144426444c58a221312261c5110985131e28884c68a4f143c2935031871240c2894c03910213fee01d8ffaa24f157433751258bfe18ba891c0f32243013c110511f82aa44764248799910a1e62154c21d044615ec15447af8f5e072a88dc4750ce1446629f866e8f9b22143e64837909e20da3f4c8850fd1445e02781e8a22b17fc314511384de0d8a888c16d0365443e23780768aff15fc2bb86c8a21b158c1cd510b8bba178c2a1510980ae16041d951078192031400c5105a0f243ba75fcd4b1d7e060467c4fd982ea3f62881c38b0182404a880c16103193e4e2258f92a1ff05dc87ec0bd03d143ee2ad85a48f571fe43d550f982ca1b4420b84ae8a43141c29050f7806a0e6287ac5770b4943ce2fd85f90a8543c64248883910a220a877c50703e2136c28e4fbf86720ccc48b4f9b9b5a3e6c2248fbea1db1cdc39f871aa1d705ac05481b2a1d31d942f3871ca1cf3b546a884491ddd43962e5854286cf0e1c1b347d78fee1f5a871c92d066225ba870c10b0875437e289850f093943760258222a1b714442898434a1b315fc2bd8752a1af09bc1b250d58566257a869c10b0871434636c8366a0b71d9482d50cf806601ca866c327028e01ca865c575075d43262bb821ea18f02dc14c50c58a6a08343c1885886d30e1c1b450c3870e1b641b450c182da06e285fc7570caa1bd285ec1f9015e03c2155c38b055542ee03d8266a1730a9c85bc6070c06150a85ac07b04d92fb65f68c5101b633c25f6c0df01c22fb2859c9e513e2133c4f450b18eb21bd2857c029215142b61c3863f0c860d92855c08104d942a62a8838ea14f15442d9807b005209b43e7838e9003210c40050a58d7e0d12851c5610e2a19ba850c717213f11b4338509d8a7a14fc3724fef8b023fba092c1250319426e2ad857720e9426606080f0a12f141c3b084110a3d1c9605780a90e4a013c00c509580f64102849c8250f6d424683a87630ea5423e28a8513076542360fe90728d871ac4361875281eb020413540ef81ea0744077508b856222c27cfc0c301d9388671085570aa63e7a710ce210a9e388a844c23f046636f2728cdd9045a3942843c5430cbe17aa842c11508790c3e1c1830ea1070c4c7f7508180323fcc1668324a0ff02241ef507d8a263fd400c816903d11f6644d87d8a0f7141c28f818b20f3211c83bc8930f4541d636a86d30a8541ce06080f2a0e3377c729822d18b141be2e1860aa0db02241f0506b8aba199c2d050698dae13bc39043f98a2a03341fc506781120f8a832c6db08561312831c4ef06fa1c8a830c0c101dd2136427884ca0bf1b440b2834ca0bb0e1c370905b8bf21d4a82cc511070e1b8c3a9505780760e5a82ac64d022a0b520dec63d0a861a1433941bb837607340de503b8a6a40ec2ec50538662259a828c08f0a7a09f40b88018a09f17fc316504d8eca1c6a825c2010bae412643287baa08f0554822c82f11361e52821c53907c5410600e80db013940fe1208200a07b14dc1d7503b90c6222c42950398b62175281bc5b30ba940d62ec90338ffa219643f8864a05b06940cd81e88f9f40b43e750318d26052c192502f8402162c2ea480d901a40b644587faa057003c1cb50298aaa00b4229838ea04f18943118752a04b192c37182d6a04720344458784a0431aa435a8752a03f04fc33e8159203b1a9480dc79b109e221a80cc47500ed405e2fe862ca02b07440e782ab0e8e0c9a809c5ff055540461c1813d0cfe0c4435281358fca226c440412f8dae131203bc135002204ba03ac077001a01d2807c6af0d821d4a2edc57704aa0c6402982228baf176c29585d68c634024095462b8c561ce4318500d8b621762805c5cb01260f82804c107020a07a21fcc60907f1401e1c582a89f97145430483fc8e4b06540cf80a903d204147e547238e461cd43924fcb816600640ca819f1f951f2e28a83f88f071e0c3e5480590862012802c88b1019216e2b6820a904b222c3e7477b8ef620923bac77510b5400e2398394a00316c41ea4fff901e21fc4114ffd8efe1f523e2c88d0f893fee2b284789023157c1cb447988f20e62152c38b05491dfe3bf88108fa31f1444687d099cf11cc1cc4ce199c2157c67347c391161f0a3e9c87f0fa53fe6085845f02653fde425879190e21e427fac145029200627f9c147028600627f8c62d0ab618ba7f7c05704453fb63f7889b111d3fae08482d48cef01a403580188ce319dc29d86709fd30cdc196896e9fcf185c30a8f5a9fcb04247f1c64305a93f860e781d703713f7e0b5816f07c53f760e881d903713f6e18983409faf14fc16582249d873f4c7618fd71c2a0b747874fd98e7a1cd413a83689fa73f4c17982db05de37e27becf7d05e60bbc6f44fd785c20bdc6f64ec39fa63b0a7eac10900313f4e7e982e705fa37aa7e9ce0b05c63c227becdd505fa3ae2761cdfb1dfa0bac79a4ec19d8618543078ec09d873b0c30b8f7c9f9f3f3c7e8c40b080227227e7c9e9081a233a7e6c04f1f97014c0f44fc980720e6a7e3c0370265007e00f8fc7003a008465f4fc7803e2fec0138be6803f007c012802b17d1) (ReplayFast.packedGroup 6 0xca2912c06302b1487682a921d05a5488e08e81ed031948861878159243f1e6c3f551fb82aa0d343f88796912f225c0c949eba3f60632481c9eb09ba240a90ec64b0989486e019806ea433050c19052179036212a90ac2c320bd483e0a0920ea427042416852118a3a438e87186f4a41f142c1c0868105861cce18787ed0e65483688382aaa41703341555209838e0392903c681061d47a620691e8a40b01bc901c015025544ee89d8188a30f461c40c520182821a0484451ff82e607a28fec7370e7247ca8fdc7a90fe91bde0b086cf0dee063a8fcc7990f3d1e8e26e87a2a3ef09c480351f587021fbc3c0834d026e0b0419251f1841e0a9c152874723e11dfe3bf83d6a3e7083c15591f183be0c9a8f7c2d305a2044483251ed84de44c60669130a3d71e2c401415f8efa1f5208dc11b02bd47a61969182a3cf016c101858504c147962ff900723c70a0c82751d3a3a6096a8c6c1fb2319478601c910ca3bf402409851a7870e469a8eec033217200628edc1d901e5476601a8394a23b179c316418b83da047c0ad913b031543be0f8811f223a43ba8ebc1090261475629c85410ce5474e0798263017e164c112854323a31a3445051c984ea47228a4c7672291473e3b285e7209d47363a0915ea39708648e4c2c90031471e0b4816b0ced471613790c2815702ac83e518f82c2463a8e1c16902d600628c7c373231d470609e8158a37f0c7416a50f98b16019487c51bda2fa03928ddc169024e06da8dcc521223b44740ad51b78e6e1cfc39051b58f1621a28d9c27d051d46c623a8130a35f1d9c36c8720a35b042c22f8130a3571a2c3a951a98bee0faa8d3c6dd06ce46963238752a32b05b48ca477f8efe1ec28d1c02901414686026806ea33f172413e519d8dc20da28cdc26f22be07648615199909220241e5519789ba1d6c28f519584de464e8af91918e820da28c7c6cf069d46363b68526a317202c4255189841e0c9c0ef9012a30f20cc242518580c603928c1c1f700c64606290911d02b145fe01c8394a2fb1e643c7517b8f82200a8bccff70a4145de13985cca2eb01ac05680eea2e73fcc193517181760fb28b7c6e30991057e0af818ca2db0a14077516b8bca150a8b4c0ad014e00628a0c5f12281459e29d82d4a2c71b748b15165817e03ca8b1c171059e0daa8b0c0c122bf09bc80348978f4a1e640aa47afa0ee1eba37bc6f70f571eac44b515d83fa456e06180f2a2b30594368834ea2af0b24190515584fa0a2a8a9c2650515454606090bca29f012c110514d8aee08828a5c563072545260fd84f50a4d444e2fe80c30c5e3fc488983faa28f05bc263484d8b020ec2395c1d901d91876426861c8c4305e437184c68c371884395861aa28b03048035143818244ca8a0c0b907d544fe2ae85a4a27b17c41cf83eca27741dc3cb484d909a148289cc39f079544de85c8070909b21344395087a10e039289ac0c104de44ce2ff9006a2631824803512f89220ec214cc5f7053144b62bb90dca22715d42d250ff8abe0e4a87cc0e5210e187a871c86b108d435e11d8de4a19b1f5c3d950c78f02211285cc047009207a2845c77d0f6142260e58854a10f1e4c43a50818bfa0fea036c01300d9189e2fe8626a0f702e4072505b9bb215546f4503f888e350a80ac0c5054940462ff82a69f7f045432682d69ca3003400a81328e4b00dc39248a18712420244fc561210d22761c490cc91370e2c85c489983e241ea449d0891ca122461999010911b0e1c889488b8a2243fa442c50921f121fe36a905a90f30e1486348718716435a427cfbf21c5210e15a908a81eb16e407a481d83a640523fcc54d207d147e283851e86230e0c1884299870a0a62186c38306190c2e1c1830a86970e041a5429b870a0a6a1f5c50d07d51eb63fc87ac8fdb1fe43f6479d8ff21e723c9c7f90f25072e42781ca8f53213c3d447f7909e20723cdc84f0f35002e3fb800a8fbf1fdc3ef47c18fee1f023c5c7f70f151df6421877c903f210c40f478990861e22413c843104d21be438886e903721c440d480b90e2202a416c88510591f8e44287e2906722144194809910a2022435c893112120f6449883c9057224c41547f191261fc23f0c8930fc1214e44d88528f03226c3c0483b913620ea417c89b105d205644d88148fdf226c3f747e591361f9242cc86b10f12106435884082cf21fc0b3483f90fe20fa407c87f101d1f7643f87dc8f0f21fc3c347db911a1f6a3dac88b0f691dc644587709043222c410473391421cca42bc89d0e65215644f873290a72264399453590aa14d23dac8530a691ece42c85348f63215c29a41cb8f66072a3d6c7b503951e7e3d881ca8f031eb40e541678f3e059a005c78100151df63be800a8ef31de400547778eee002a3b9c77300151dc63b8800a8f4707c4283851f108e224c3d18161031a224436786f5108a226c3f782ed06990d461c0835086930e041a4434d87020d321a7c381069d12be28484ae88ff142c23f44838a16120a240c50b09011216285848487db14341f6451d8a0e147228cc5070a31146e283851a825f144409750d1870e4342841c5812105425e0fb9096a15716e485550858c9a421282fc38120bd41962889064a0270e2c809512b80720e5a673c55f19cd400e01d9002854f0e2c15342ad87160ab21fec51507f9)) (q (ReplayFast.packedGroup 6 0x255a4b2c5bf20d90b164b282c4a13f0e2419e4bab87120d025c3c713213d2cf62a0866e92cb4b5c1c3902f167a2dec55f8b3912ca0b8c17482dd17262dbc92f8a8716aa158438a928f25d60dfc510846903560a040108043170e295496f8b0096cf01ec96e4b3da5ae2cf49728ad696a31904085846908712cf60178b3d16ce0b8c16e925f17564b8c5a88281050a08043df8789070e0dfc0be92ab15fe2bdc52752eb87120e2c33a853f044a4b9e006801502614b8e38a8b51a5562d42947c253251d2eae96b8bab076e2f8292fc227251e089c1c4925f067a2d8a92fc241048e285a5b3d02f25ae2d9c51a4b3da05e4b5c1758b3d16cf0edc5a442c5858a40bc4b28b6724be2b5a5b3d2d725ca40bc96b82eb076e2cf24b2cabf05d62ce2162c2c516ce2592817c38707120e2c5d3c2d305a214fc00a8224946b0e1c1c48a34973f0e1c1c48b9e96cf0e1c1c48b67173f2e4c9588b38972f09f41444b67a5ae0e1c1c483b7146b2cf49588baa92cb0e1c1c48be125622d22162c2c512ca2e32509c08704f9259696b8ba7076a2f123d9c07b01390b1697192e7058a28849478253058f0b745aa42c5858a28d4947825305ba2d9a162c2c512ca4b8416385b314264a3c12982dd15fd0b1e3d986330c760b1a4b2d2d7076e2e5a163c2c7044e40ba163d2d712ca00bc16392d707120e2c02582250a6e08043dd87b910ca1dd45cf861125d30edc58d4b9f8b1e174c1db86970dce2eac5cf845d0cd91ece01782c70f661f048178227040140be96b928f12cb0edc51242c5805e0b1c2d882c50f6614d43e08865205d0b1e96b8389071615a42b5822500962892162c38707120b1c1628964a5cf4b5c55f92e5876e2b0a971d2d7077e0f145bd52e1870e0e2c57ec5cb012609f2464ca6b25ae23242a2855f0aca158c1c583890a6e087c113822500960e1c29c80130a76005416c92e1001a0e549718afd15862cf41758baaa5c72b5c5f0925f85d62d2257ec387071609f492f8aad161a0bac57e525fa4be2b7c559847305da299a92fc56b00424b8c5a68be508b616cc5e882010c76497a971c2eb08e60c0453b52e1947628341758a18974716cc3da4a8f801a0e5a464c8c920ae0e5c1c9803508e2281c506830114752a2e159895494af00441cc48c9919229ac96b83870e9e07941c4838b20ae44ac1cb8393001a003c008845b08d64b64112853d0a7e15dc1f182d907fa2a3c54581d303b606d45d18b9f14ae2f3625388fc95170e7c1df89c7179a129c5e948c98726016c53592d703c207940e9874b08b6123c895806301d6232252bca571516060c5d152df80f6040c96e8200968318ec3da4a8f951e2b1c1748b40a5bb1df43df52db88d6149a96cc74503b6116c23584c4a5af0e241c592d58b02015c11252d38b7e419a968c06f259f004c05952cd8f6e1efc3dd90050f1221941ea809d08121752965c48707614b2603e87bf0f120282963c487258b01341d84081810216e41eb52c38aca0e4a960c7eb0f36055295fc46b22194af6320866ca5770e1c1c481150c9a0b6295cc5bf0bd54ade2af929099cf00ec67352b590ca174a554c9bf066625b2535ca6b15514ace30885d4a563190c1694af780f60282573c01702612b8e3c387ba94d729ac57182dd15ce0bac9558af6a55f1b1c1a052ad8aba19ca955c38925531afc1a052a7835a3f1a952c6410e2619d2951c71906fd4a8634b8340a1a7121c869529f890e4a762ba83b0a53718ec081841ea53311a494bc10b02614a562b2847121ed29ae1c3838905a6484c3218a6b06022bda949c6e702fa0dfa948c035072d4a3e1c4838b043b012c10e528d87021b3c429517ba2f60802945c53f075e4a26218848ea50f1da42ce8628a34b192c8d252859ace3d541808e02a3ef006488391f6a507159489552818eda49fe0fe8526a4fb198c33590b6a4f7401c15582730426150a34ec67d0d3949e62f9840f0566187a93bc5c10bd546a605d91a8a4eb1cdc3a38628a4e719f409f8484a4e305e437184c4a4231d6c908526f83ea018c20691b8a4db02f405f8018a4d70584367834ca4d30de486152678d220ca20bfc1ef108a212c3c0879102fe038a932c1f7081a1482931c13f0cfa120a930c7f110ad497e3e087b2a4bb3b641dc8ed0a4b73bdc65c823f1c8d49661218de48def0dcc37b5257a4ae4964703823f1d69496612682471ba9495e6288c7b0482308a3f6c52124a61fb4428525588ba123a3d3c86f0f4d49261999248a4a70ccc09e83118cfe0c42928c58d1121493e0a5848ea49b07d40ac524b8cfa1a82924c13d2481044e0b481b2821f044c08781e8a48f10942505245806a01ca921c00f002601ca920c75f230307d48c0523f8d9a134c858523d870e05b40f4523b89d2149a91cc16d06d148de39a86dd0dc23fc42a151c180c647024d3c8c1080e269a8dfcfd7237d0ab610782aca46b182406683faa40f0504903523383424022918d2131d8548be20589eea38b05b486851bd8c8619ca2d3c5a70a6e16a28bcc16d238908660648219055503960fb917901c9431e0f7811d00c646f40ad40d78a0e04fc863852081a705841c081ef01ae062406980d90f3f1e7c3cc815081af1e943d087990f02035c0a8521da43a05cc168522d8ac219ba915c041041948a63a084c4a4171824905522783be) (q (ReplayFast.packedGroup 6 0xbb41e38df294c701f4800478386021e0c31a80fd0a7614e42a2853705fe459c16b823b049e0efc5cf87d5104e107c210847d094a0ec41f18a62973f2e7c18992568f0714dc2a283010c6a03f429d853905fe0be416a82d70f0620a420f842108fa12941d883e3077e298e1a38dff1c1a389418983531b7e37342b690aa8f070d1c18387d70f06298c5cf83131c1237ec3e283531b952e7e1a38dc70f8a36ec1a98db48f8b16cc85a47738c6a1f143b94b678626088a531c56d24551f1618082ff05f20b5416b8ce919be3374183831306a6335466b856d047601042d990c48ee70bb41808cda883b14ec2a2801b002210746758bf90ee60ba467e477399d60bd4682824705aa0c1c1898ced0ada01041068a630401107607e853b0036004420e8e4b197a091c17a8f5f05d23cac17d82d505ae3e04183831306a639cc74b856d008201ec10687c50ee5107629d85450036004420e8c3716670ba417d8c6f191614c416b8c47068e0d4c1178b33189d14c617a82d5062631fa20ec53b0a72151429b841d078e38e220ec0fd00360044007800d048e080417a87b7200a208417482fb0a6200140208043173e0ebc1d883e708fa107c20e8533094a0f8c1ea8b66973f3d2478d8adf1cd52d9e7a68f1d1cda2b7e18982d48a6320843e1801b0022003c006877100f601f456f82d505ae0c1c1df8b67076211f420f841d0a62129410683e31cda0c4c7a64b679d220d4c7b74adf801e003478e83e3094a107423e83b1077e3c6a0afc53b0a8a006c0088b2d01fa057c7248d131976006c00882e905f60bd456f8f291efe3d7418982d71ce20d4c11680411d2a2d9c100415f803600440af83011c8d057e29d815f060233820afc0fd060230cc17682ff05f237dc7098e0705aa0b5c189834706a637146e880410b6601ec0af90b4965b36bc6d88d27182a333c17582fd05ee2cb46ae8d7d1ad60b5c189834706a634bc69c822d166716cc100909321692cb617582d51ab92b7e17482d51e512b4e349924e959f009c0108bf0950f09d40ba83628f8f082c15d87dd0f8d29de114820094c71f143dc4a4d91021a92520c87b0ba6290459c82e9150d2906531887b0ba629dc52682e914812a6635f90a094ef2b4c54c8a77089e114c5a28acf16992a6656982e915be2a641758acf15492b7e2268aa525560b7453e4ad395be2b4c53b830116992b7e56982eb05d22a92569c559005e2b4c53b838f10061f0456f4a8382062a0a56fc559005e0b141c4820105ba089c1178a7d067e1af454e4ad385d2156401782c507120e3c40187c104020bd4113822f165a0cfc35e8b48959f0e1c0d8871706fd2a0e31d842094c721ec2e98a6316660ba45414abb8ac219d2531c87b0ba6298a559c5d314cf0b8c59c4a6385c60bec53b4a458b66176251ac5612549254635f8670929b1b1c2cf487b8ba621ec4a68abb156e2acc1738a34929b174c5598a45058a0e1c1c5827f155a2ac414a8951058a09fc5568ab1052a0e241c582c3129928d69558ade90f72acc52282c506120e241c582db157609fc5568ab1052a252a433c575258d174e51a8a63148a4aec5678abf070e0e241c582d124260b4c00b8a670a7e18cc2a0853b0c8609f456f8aad173e219c1bf81b1050a174c56986ed15b5219e56f8acf157e299c37385d388920a1456d85b325e60b14433887b0f62174c32e856d0c1a1a5c2cf8ad6a5e720048144b9f95be299c17f8aba961b1f0c1054a63946a298c2aa8abe94c728d41c3838925622b7a51ac2c1146a15642ab8b9e946b2c3497b92f3146a298c97992f7161a28d41808a40946b28d497f830125f62f8297fd30706021b1c97f530797560c0497f530580624b42981c011002e02ca97fc38707120bd497f4a6f871e40cc2ea4a35870e0e2454e82d3146a29f43638a730a822eec537853b0a7e00bc162822904021eec3ee859f0c1a0ae251ac38707124ac41958a3515494c061c380af06fd298e97d8a62a5ff4ac45b552fd8d8e0d0a97dc38707124ac297cc39d07f54bde1c3838924250ae614a82b897770e1c1c58a12961b0e1c1c4921325e62c341e08a92961b4bcc01782c50ada4aec1c3838907160c0416882d301ee005c31985410c8609f45318b0d17a211245dd87f916552eee3db88210f6a10842d985b9094a2f949698bbaa5e70b041c3838924262e7c1808a86a5df129c1eb52eba09217528d8c0a109ae4032501ca030046007452a4a03944200a4501502f8f0a40141ea4b938c8210e2561c55d14d711c41cc4a3585ee0c0453e4a19870e0e2c97648c987720f0c5cd42c594d6232416292eb25de2e4c1c4838b2192095c96b8ac307120e2c864825725ae0b748178a35077228625c9d2f325de0e241c58577044a005400691b117254bce97792f325d54bd635d859ea5e70e2497a82f525e62a9297ac38915be4bce35d8fe895872b0c1dc8a0ca5df4bac97782f7157d4bc603d807d16024b845bf52ef87120e2c864825725ae4bbc1dc82f715854bbe17b8a0ca5db0a4414385c104f94bae1c4838b219209545aa83890716432412a825714364b5c1dc8b58a15716e486690aa97af2f942268bd6858b232416292e5a5ca15342a58abea5cb2e342ac8ad6858b23241628a6aa5c714f42f552df8ac219b496ec5410bd54a3e09f924b24bf406c0aa49578566) (ReplayFast.packedGroup 6 0x1c643878c130a6230341f083e324e20b5c29f91a5095a17f44a68c148a63332436144ad87c20fbc60783bb1815099e01d8035180a1f0c4128a051412282c5038c030aae18d404c801b0022003c00684150bd60a04133860d17fe300429f86470c96409c60a87f904821ee43ba85310f6a163c2dc85b70d36303425683e308d62ff4938831323dd14c6297856d04d62ff414983130449099e14082d705aa2ffc60083470626099c14a8bfc895b082c10685f50cfe1cca103c00b17e200d401d801b002216ac2568207020603f46018bfb181a14c43db90050f631b0c31cc46b182514c62ab854105ee0b54602831317fa08041d1c2291801081e5f8800b095a15042d58635087e00d401d801b002200342988bfb181a155c03e83a30f6e14b417e82f705ae0b546038c05068e0d4c1898bff17fa42d410090ab0faa081c3be43a38a7a16ac41087b50ee2107c23e83a3199514c65f8800b060200d425685ab0c6a30ac31c8823101e14c4361c07d25dd18e621f80350842129c29845a98fe20d32256c00d0022006c01d8035013210fc256453188d630c2256c4ad0a5b14b417582ed17f514b66018301184112b62e585bf0a8214f431a82d705aa0d1c1c384ad17f630d460e80fd05f201ec3e28c230faa0c4c413877d1836107c022847d076230a2256c5cb0b8e170c2df853d0b560c042ab82f71416305c5ff8c050f8a0c4c41287d317fa1edc29a82010ada089c3d88c148017026401a803b00360044007800d183230dc51f8a3b095a32940058cbd0aa60bec645852d0f6e080459682e905ea089c65d8c6f18fe16a4298853d0b86171c3d84531844e28ec51f83e107c617f481286c321ea311c1148c628a5b00d401d8c1901fa30dc5f8843f001632f417d8c8b095a3294008800f104a20841748c6f0a5a0f8c25284210c6621f2296c5410b960b5c62783470f89002e01a84ad194a30dc01d8c1901fa2fc421f8011001e16fc1f184a5001620944108421150614cc3198c6f05f6322c1408c4f216a0d1c16b400b97e2003c01a84ad194a16fc1f184a5186e00ec60c80fd147628fc21f80990036004400687b705d20bec17a8c6f191631fc8128281165a14c46278cbb0a5614b403d842110521f5c00590b50c720d1c2a182d10c8e409c2d4833b0b3d1ec636185a4895b00d461b803b18320bec64584ad197a01f45f88099003600440068a390a6214ac4348785200a0f5c25387b090d3006c01a8bf10076306403e8868947301f43db87bf104a1e24050817d030632dc38c8281189e16e485a834706fd14c617a8c7f05f6322c1748c6f147628fc59682011976089c2d486230c4a469463185310452311a256c07d006a00ec60c8c3717e2026400d8011001a0bec25688698142060c3d8c46b196d18e62bb8575188e011465045a98b4616a429f857105ae0d5c36144ad8b62154c03e8a39147a1e143c58789200a21a43df8a6307ae17542ec8b2d0402129c256860d0eb217c48588cbb044e168c447856910a618e43d84ccf80fa16c4966487d85ae0d1c1a987c5189d0f4e07e8c2d185630c403e8183094e108441488230f16203c41f809b07a6101c27048778aae333c34b865d10fa21dc3e088650402175c113860d0b45333e2d2859f044e18348254ccb8762302a664c5b905022ffa409c5b900f60f5c40987d70f161f04135809d055e08025f8c09907252fa625389d297cf1a3c2a14b2d8a9a080417482f5044e08bc6378c7f188e0c4c298853f04451e0e2df83e0872314f4110415f8b960f8a04cc039006a00ec1c685650ac60e442af809902bd161e1be82908133003400780110036048c04c454581b6028a20ec07d0139026629d854501322cb21eac4a30f061da43a94099883a151429b83d50b0e02645cfc3c71b49026629c85450a6e02641e38d20813302641e38d9881330f8c1f0824704021edc1df84a5104218d404c842308fa0ec41e38d928133091c10083bf0f7e1e242218009208202646c9478389461a1c24d4099848e08043df8789208214441d883f107de2a4c6cf84b9096e123424581e90ea6149404c80d91a8d026604c817d0a061d8c25145878f06161c5cf900510c60e846904b9f94c60f9c1d783bf1a3d161e2d8807d048e08043db87bf0f7640143c4886507ae410405085d9094a134c0be86e70a02367a1eac3c719950e862d8860f0ba9057e29c85450a6e006c008800f001a057c1d0841d0b0e334465f8cd30c6a2e7c3db900510422f9c66485b10f6a15ac66383af07620f9c23e841f00120f525f3c3e3094a106c1df847d0762331a5cfc2470a8a08022c3c5870f070f1c6d145878a72151429b83c71a420f1c6d2824704021eec43287b70c6a1e0c2c383bf173d161e2d887b50b0e17525cfc635048e08043df87890f6e20846c883b108fa107c004809d01b235123c1c635048e08043db8821078e0f8c252841b08fa0ec41df8d92883b305c5fd8c1917ce18d420e477385ae0d1c1a987c517fd107629d854505d60bf417b8c03180e301416a82d706260d1c1a98bfd17fe15b42d990cd0f890e8629d85390a8a14dc00d8011001e003407e841d0c6a1dcc1808c3517d20bfc61283a110521f5c1768c2105ae0d1c1a987c518390e8620f842108fa12941d883e3185230ac2b5807d0b620e8484547738a7615143b987830602)))) (q (q (ReplayFast.packedGroup 6 0xb5c09583770371040e3c081030ef1281e01982531403012c03949f78a26145457c9109175925fe65e8bca90c71ccc080847317160f045e14813807644323fecaf522122e921ebc3d70e65119e287851109aa136c4f143d7820210fc23a8a9b15220f5c55187fd08ce2a242a58029071e200c3e08a750ff229a23feca9b012e07540ee81b50a222a5c2538a690a9a1ff4542818711f91ff6013828114e2204c53a4781894e2a0a1ebc07d087e04042a385b110c62a5c2338a8900520e3c3fd88030ffa40143c588650f020f5a431c5b102021b0c80288630b62151c9598a74921b190c47dc10905ad1e0603e91b08ef70c4c7f241018e6604044fb897f0f022e3c56c855911f6297c0148733087e24343bd838e921b1ccc23681008ef723ec5008bd5153e1e045c78a5f0052200c3c5890d01422c2c03e877a94031ccc23a810093ef11d454f497f91f6297c3998101030611b45ea490d91f6297c3c08b8f0052060c57b490995ee47ac85448fb8e660404288851508ba11b45e78bd51212292447d49098a261e045c78515075a2ea41da8bc691f704043998475153e143c28984a10d7e2d940a78a3311f6078c3a485110a2a01340258ba9064e0e7c196897e91f7144428a8a3d02021ccc2368bd508ba2f3c2898511094e27723c0c73308e204023bdcbff176d04060808b8f0ef621a45ea873308b62f3c5e385110a2a41fc5db84a70f0121a601c846b221a322a3c0c5110a2a271c28783ff13c51dee0808b8f0ef630ac5d48a5f0a1e144c0ea81dd0a22145424d846b08b611cc5ea8bcf153e06d40c18781176e129c484839f12191e06288851507ba14e4948477b82022e3c3bd8bb714b211ac5ea8a5f03aa07742398a9f036a060c289851511ee23ec503839f17511dee52f8a33003a04045c7878117c601f44348bd50e66116c2398bcf153e18d425380fd0842017c3bcc77b0ef121a60808b8f0a1e144c420c46b093520fe289851108c210dc86d80150a7e423a3c0c43f0e67143c289849a82032f8c080843f16590406080802f15b104065f1810106022b62271d0f10d4904063998a9f17c6138c08086550f022f542538869176d1e065f1910f035e2ddc17e8ad88e672f8c2718635020215541c787ff10b219743998a9f0dce2f54287851108de13e2399c4a70dda2f7c5db44e397c6144c28884e282032f8c28985110202138e5e79085169632f4537410197c615541c787ff10b21fec41086350836108407e8a9f02022f5439984e30cba1a5c37447338e761d2419586c90dd311bc86f44e397aa2a7c287851109c611bc4fb44e3827e07d43ad84e1a23e1472080cbe30aaa0e3c3ff86350ff6208420d842101fa2a7c08080f7001204fc42088030f162804282873300b600cc41f812b02ae05f43ca84e309c21ba437881f523022ddc3c081ab14be035404d4733946615541c787fb104218d421080fd01ee106c09f87ff108220fc39986e9153e144c28a8cc909c205f41dc812b175200341d64cc983ea05543cc884907861482399c8590aaa143c28987330cb932f622f87d2994b01348474b2d88a6111c5968a9e99171d0c39d850f0a2213e427d8c4f83621c7252bc45b0a22144c21b90db0a76295a623c6bf21bd30ae28985150a6130762b1912a980711b46014c17802210da609c563181b11ac1c94c038a1e144427c4bff8a22145404985cb07c92ff638b84fc97f7190c16b4bdf8c722f7a596c7d3179d29be1768a9e94b3144428a83df07ba003c29c83989493129c51ed07f176d28e628985112109281e28985110a2a0eac1d6853d00260f92502c02f22f60e3a4a6c329068121f601d8473026121de2878513094121a6288851520fe0f7431c8a5f0b562f7c2a89035215d20fe17b8ad8904f0df43904787813a1e1c3bb48238da2498490a480f875a0eac0068537072d1f5e38984770ce11f4e28985110fa51f5632090da8fa7042c21b47b18e3206bc27e47738a1e144c399c69709411cae52c91091491191e23785b68c73144428a85f58b7e0f722dbc50f0a221c6427c4531809a0eb2256c6e302f20da21e9c5b107471544537426780ae2132103d0f10d4102660e6872a801700e401a803b0022003c20a8bf1087e002c31a820701322fec07e852d05fe30942358c310306099c16b864b074630ac1f083e3094a131421081cd1fbe208c41f8c2d1f3e229420684e0874700d401d8bfb08d618d421f801b079e0f4a133cc31082a0d4c9388c1d07c630ac25385b908423ffc361409980160c0404c40ff808a082a04cc00b006a00ec296800b006a00ec04c82f718090266007803b006a081c04c800b0aae18d45f8843f0036004400680ff04021edc4108421094a0f8c60684a70c7103fe113826716ce03fa133c53f05aa0c4c07fc3a317f9026600580350076006c006810301fa300c04c87b70aae0bdc6028201044e30043fc8229182a2ff42bb8b668133003c01d8035040e03f40818c03000e002c5f88011104a1f0c802882105fa0bdc6038c0501fe305c3b9853f01320f8c60685b10f61026631a843f013200d401d801b0022003420a84a5083611f41d88c0b08d6304c93886ed05a221dc1838313182a2ff42b5822f041903fe07e803b006a002c5f8820705ee301417e8c07200a003c0818c031416281c07f800700120264008841504ce) (ReplayFast.packedGroup 6 0x29ae5168c8c94bf28cc1e38f82945f28bc7c74a33878628ca52cc3b70782389a52bca57076e0ed47dd4a579f5a0f047d34a499be638e41768d209487290c17483011e45290e6d282eb1ab528f651e82eb05d2365a51ecd5906023c6a51bca371e520c046ae4a3785d60ba46d84a33878a0ee47d24a2f878e0ef47c34a2d945a32ac1db8c9a945b0f041da8c9e94530b141168229142d289e8d282d69447145406181e8943f160483a4a1188ba493a4fcc11d024623a24fbc2c3060927d62e5809309de0f8a4eecd9f1c660c047dc49cb8c02150a4a2c0b9081217c41f64869812212e41f148638e721d0438d483f8a2247fa41bc1fd01e120360f8818c90071d7c925473387d2272a154c30105da2ad20f3c6430cdd026e0f382a9170a0eec04d472b85e22af21e8c2270689079e1db809b8136079a154c4710e65079e289851507a1026e39982a913ee079c41b8585078a026c239830109550aa62c28803000e12ac39584750a6a0aa4406480385ea27fc406409b8a26145404d42a9806e0bbc16e82a910d206ac08481328ea30eb4006839888d30c4c19f42a98a2614544ee41e798562e7461581e716e2161457789f5158a0aa417d84aa85530b8c17788690ef620320f3cc2b163a185c39d85850e9a18bc57789f5100614f42888ac50482079c00384ab0e5611a42da883f10c62e945cc84a7128a085c1298fe5101a0b7443441e798562bbc562804b100614fc3a881e705d20bd4434880d0626094c1698353055127d66158ac513ee0c0457788030a7e161425582eb05ee21a440683131fd5200e6528ac5142221a44fc880d194a2bbc2c289f505ee0bbc00384ab13ee2dc4401872a94233294508880d05ba2b12508cca5158a0ba45084a15928e0ffc4a14a1195de161450384aa93f332944fc49f585d20bd443489f5101921a6289851510d127fe35f887693f32bbc4fac25300962d9a4eecb7122122baa483c1ad09f521a659f910915c9218e289851515e644245d048558a2614541d548378a261454513910914212036289851516b64424574472b8a2614543954803821206ac23a8fc68a6b1afc29a47d38fa60b741778b368fa72d4c1718b308ba311045f445358a1e144c23a849888d311a43e944ab800e0404521853509562a8a2b5c31305a512ae2558c1d151114d64068aa7100620dc0808a690a9a15ac0038a430a6a21942558a8910d22a6c54a86ed0c1e1742406c00714860404255880d0aca2a2241fc5110a2a02241f248378b6216cc5488bff14e120362558a89007229aa401c5130a2218d431b8a97210a29ea3ffc1ad0ff3143c28887b188de13ea3c5c1af00ed1e062a38ba28eff118c3ea47798dda19723b9c65913f118e600b8132895712ac1db8a8c800f001c5ff86390de3025c14546398c72001a361c50f0a221ec234dc109025508ee01387f8800f001c11d846f0e651a660d784fa8b6f153410045b5835e143c288847717f914161e283b707822e746158a2c87af11943e943d195564424562423b847604041dd8a9484772a440038101151a0f441eb8a8904762a8c2b184198a26145454783ac84771454289910914da30ac50580410476007441f8a9700fa15ac2a385b108321edc1008a6888331dc420c87b487af141454643d1951a07540ee809707a206cc1eb8a890a0b0404255c3c51856282a1ebc07d020215ac2878511107e2a5c23584f90b6e1c5c5518aa70a8e16c431a877e87a304045468c2b14160f441e28a8887a3143c288846b09f5001e08083d7000e2a6c54886c3154e2a6c544809703aa07740da83d109562a9c54d8a89089a144420a847b13a512ae2898511152e421423fca7b05d629a21e8c56b089a1524014838f0ffe2164401878b0ff601f44ff85130a0a144425384ab152e421453d86370de21a6434d87b50b6a0f4442a88370ee60edc23f47738a1e144c28a89f509a2241a2b5c5130a2a15b42b58a6d22122a32378c6370cba135c05046c38a26144428a8a57152e129c01f8a8d13ba0e7c4e3403f8a2614544074007800e11cc399400790c60f5c0808cbd007e152c01480070d862ec45de84410c6a0e3c3fd87b50a2614542b6856b15e244245cc46c38202152c36183c50de11b0e01484410d8620341c746f1820232f4378400790c60f5c01f8101197a001c1e286f1945e30ac1db8ba0800f218c1eb803f0202001c37883c514511bc61eb800710c600fc0808c2b076e2e62003c86307ae00fc01481010a9611041c787fb10421f0c299852f012e1cec287851303aa07743a485b9094e1e04210800701ee1bc45878b4f15c20f1451f803309421b24503812b15f206e4117820d06a60c1c16846f18a660f5c431803f088200a4080854b071e1fec41084a7084203dc2dc85b10ffe2164401878b0ef21dcc32e86f1078a287c50a8281146d1de603e8033025605f40504103880e02e4072403f807e2e0204dcaed22122df201fcb95197a2e2422186350202152403e873b0e9221dc364803f16fa0efc2b58a23140e2bb4022809b167628cc081409b940e2bb4019807d012e07540ee8109025605f40dc877905a2026c519c0271581026e183833b00ea0344560809b045e1e143e1820c8ef30d1c1a990ab160500fe65e8b8900fa025c28981d503ba14541d583ad0a7e003401f8015009a288c00e81031676)) (q (ReplayFast.packedGroup 6 0x448a91bc241046a37026e2c24d046608fc6e24d2f945a34bc12f522b809601ba90fc13f02a547fe3358206a3f313bc8a3504580c641128f7d25f0d41208e33f8509104539ce08e8e72a3d71d7c29051e9882a123a8e0c017002a033a8dfc6cf2421447e88f851aa373036458e4899823a0cdc3af8899196146c60a58328963b04741ba8b1d09ba2124423879920ee054c0e2880ca32f132422c85029ce70dd47394df7946e28f41df81be89070504241490b823a048c4854d1f8caa3eea688c0d90311208e1c188229493083c12e4a43849a08fc5214a37946e290e68f8df71c911dce5218a48837f06fc3b94d0b8caa1d5c3cb879b10d6221c379c6f30e5a1a825f9cbf31a220f146854df785da0c046fb5195876a387a8c5c40b2111461e3cd8887013d28d62058a34a03b04f480e50c582c243128c1d18707d9459e8b3871e999305c46648366a2f7296471a517983f2288a822c13f219a41140ac4a3583ea2f3a40dc34104b9070e09e839f0d02121441a883910361e7451a81c302b1459e278849ea27b1ce4293513b94ae3e4252cca591c31433609f90cc9133071444c4c959c3e08fc64a50dba1b609341208c2ca21304f457650db9c6a08fc65550d38ebe1fb2862c13d023a4312866c39f0cfa12123f6c1f50fd9349e3b085209a3f28dc6934a3d947a347a862c1ed2276055285ac4e7098d42c612f820f0682098a849c1c707d93e3e2c48f8ea11f29d4516508b985a38641e28e34a11316245e75085805e0e3a83cc74f0e9a1d1c194904b86ba07a2823c67f06661a925e7c761179e1482820d1f902a940d6073806b00d214e429b874f0e9a1d1c3058225201a19dc7f98325204b04440f4500d8186403280ec76108164602806c0850112288c6e583f6a003371c12f4fffa48e128a7fbc75f1fcf056480d86a09fbf487c9294fa982960c9a7d2c65b0bad3e7e237878a9f1f1d744484b0d961a1eda7c3c01500dd3e0e206875f01c53e061bd87209eff4ad43dd4f6f82823382071c1f70a423fdc07140ff8ade03fa7a6c7f707d93a5e0d888629b8f083c1a04ae39e7231dc1dc8f44912b04446e346f9804e14b43d94001804e0004296cae3040106fe2968c1905d231ba0c8c191037e064a34fc6550eb21e943d48883112a42fc37c872d0d3d0706015820082b71a9c443879b02af056c0e081569d2307140c64e7389ba2c7483c81928d3f184434f47a38eb61e8a736c3af01920a92735cc9100ae182453a4c9b8a7214dc84c8c9a9c5b128c2508459091d389e0b886769c4b10044914deb9bd60bb468c4e0d849608c46e24df19fce3d4c3088f50983709241188c1a9937326c0784dd188d60e5268fce2d1a3e0bb46f84dcd8092123a674ca11094132860bc836a9923015c11049a5983608d46194853934a0ffc4dc47778cfe40745c047738a5a30da1f5cc2d19d23862103c7410e7232420b3c655040e1482090c655249503e632a877280ff328465d83b7192d017632a8757017214340f986a1110e22043cd87f703964a34429815502b20fac07c807f0d9a0474090805d02ce1dda6e5c055091a0ec26e3c35505ad1fa60fa87e89b7f04f48f447e98cfe04f43af852110921e643f4888315da055417686a095f32be46d7c6170c2a36ba57ccda30c22368252fca5f15f136ee3ab86550d4136d633f813d2111367e02580490651366667180d9185936463af8d6b83ea148266bcdfd19ae308a6aec13d23011f46946888084171f441054d59887e01da69cc46b22fd34be02b83ae9753003c5d44ce98772389a670c39f22721214417880699bb015c8654cd7877237fa66ac4a10946334622d8ad29997462c2904c8d8ebe3232664c10d03d132f608e8cb1a23e1482652c39f0909327e3409047090932760ef80ea9937030c3054c9189e21c6a44bc11d03da225a646c4e30a41322e107832697fb1e2420e4be988da128a051c6bf0945027e33f86a48003028c000809e97c701348654bdfa1e214825eac0c105492f3e425886f0c312f1e36385a6977b0a7c3054bb781822ec60fc80f29753004c0374ba3862a043416a4ba183f206ca5cec2c906512e6602683ae971f42dc93d4b8983ea46e23bcc741246d035e0fa80d68a8b153c3bc401d803a15125c2c053237d2e060f991c096fb10348c147a386e21e8a547c571151d2dde013820096e300a41c745478aa240321d0c54707412d9e1bb9194946b100489e446388c628d2535c14714d528463498a10959f00bc5674b658d164a225a5c37324d52cfe22f90d296770de48bc4b2d83f648ea58ec1f1232d2c3e0619080961707340ec80f096070eec1e08e1695f3495c11e824b18652bd603d85b304d504ce804813295e700cc0984af1809a433a577c5710ae61d4a574c4ed15d12bb633f830e95d709bc256451f8a3e485c1f64ae9884a2b960b784c495b300d40374aab8e8e1d0432790f295472a8c1e383bb19392a8e7d483bd19612a7e02a83ac952f075c0e781b4952300540a2928a951f16ec2ad854294f7096403a4a758af20eba538c05103d129be5378a33119929be20683ff118927a64f48a6d881a102c46749e9919a103c4f44a6b842a0c9a52fc05b24ae093e124824f24b128ce20189a2945f07e405f81e8945b297c5168a33077e28ba516ca5f145a32441dd8c9494bf29ac5198a5f145d) (q (ReplayFast.packedGroup 6 0x2bc2dd874f1fa24da4511826304be07ac0fe84a1094610b42f590890ac615844dd8a2d1fb60fbc1d48487099245a408b81191a3e243c4fe89fb11e21b3268fc9bd0b124e2468f442d8c0a16ec2f492b30752272c4c89375085a45a2844d1db0e9e4c7c0c885bb1fa2288c9b48263065607ac05785cf0bda42249a789bea113102c844899e861704f41854f759eea18447b94cb9823a237a656d1c926fe4e124b7c96f0c2e1844656496f9956185465c430d9fd223cc4c690c512dd04d633f809f026a0c324c5c0c307ed23c64c5836f11e14e4e3af89b88f5702fc02c442d8e821d1c21687aaa7231d0413f836727094e3e1bb88faa71b014c4c8538b866e4c429c4c40b13354e1e12a894ca70b171413e4e91823a3a424dbc9ab09aa26da9c1c55d25fd4e062af92fea6ff005c16b4e918ec23a429bec579075532760e78c9ca6d702fc0a38058a6cb14dc9b2522f8026003410a8ff300b106469b5874f0e7206440fe9175263e476c0798527144602fc9b38a751ba228b282fc99104bd406619b899e83231d1c25084a301de029c9be86010186064498f83f7091e10941f14191a6fa030c300860501de029c05680af094612849b5874107de372c1d4848723b603cc26481eb20324bfc894855d003206443a0873905121c7413e84ff245e0d9a0c8d2ff0aba44a43a084c9012e128c250836d04fe417c0c8837906d613fc917c10908f506461b687410e720dfc38d84cb221e045c160899b245e1d7c0c8851ca0bf1d1c9bf825b1322417c818537f84aa0d04194905f85820424164847b0996266c28dc51b0323211442387ef20ee0644471905f11d940663a0874704be098c4c880190626045c80c84730c9e159c4e5537d81de4dac9b38fd10a7a14e4697d12b1a5d4dee02b8a74a5671d1c959537984ea0dfa959d2b313954dde53588a0a6d703bc2fc80a7015a18ac2cc936b263e4dcc0fe91d301de18ac2cc936b263e4dcc0fe80f3017e09542fc85fb0e8e0d0419493758a860b348b45373a6e2128298fc1cf263d4dc63a392b321e54dae077862b0b3244a42fe85f9014e02b405780970bf60e7453a8dcb0756015c9ab8015090e03cc2a181eb03fa128c12d85ed0e8e0d0409583290c860b2c23d827d09960a241b6934d1336146c4228847102a41dc0c8936aa6df0a2c148837704f94db60f688eea6d723748b888e6832304740c85255894612843a392b324aa123c22d856721e53f4630593670af6097a429cfd110a54da62ad92fea6cf1d3c3a0874d0e722bbc97f93658a72182a9b1c7ef06914d76264935ca6c319ac43153518e821d1c327842d003126463a787410e9a1ce49a849818b860f82411c98113f6208c4c8535f936a4c44475535d89fe11ea9adc74f0e9a4d66042808303d14d5e02883aea12719f41cf909309094d562c6892aa6a70b0c9035351a1b208929a7c9c1262223c28edc1cd23b5495692a84a0a69b266c9a5c3ff13254d261a0825315a6052c95d8328a60f07f441b8b0b017a17f43a7874d0e8e43cc7fa8a91260d4d1e236845915554d160fa83370d414d0e199933aa68313cc940531b839e4c6a99fc11d03da1d5c32a91eea3cf10bc8f347ab8cc6193a366c6cd09ae058c3d546a18caa1d7c3504ff7827a19fc0fa86550fd203847fb525f8cfa04fc92f86a4a67b135c4cc533b8eae07b408f865323dd4c760f6931ca673047432a815aa66f132c0c652b3a566123a99ac11d11e54cce33184a2a5e713b497944e3a3d619f4271532f880607cc031932ea6631d1c5359031029629d495d848e89c31d6c2704c41988208fc6e0532f873e04fc8b888190f322024419815307921124240518387fe0e7c8c18520a42f15c42d15183a42e45c289dc0bb07fe460a0dfc773037e0ef451e4a5794ae44ea996c42f0c9d4cae0fb84070a414ca629f85410c154c9e0e78526a17f052c24f47ab831a1eac85f53258a1a04f406951ef827a19fc8f7532389d64192990c3250646051c110531f83be03ca98ec11d24bd4c6e0ef80f0a61f1d043a382cb21e34c3c19447ed83ea47ac87887eca6331d7c98bc11d24dd4c561b780d28fdb1d7c3f653118eae4c42989c22504b54c460f89308824b05841b7812489c307d409184d909c14c3e0eb836aa61b00dc095530ba1e21a8a984c37526113a460f6851d1092211c3cc90771d220552984c4dd0caa1a86350851ca60f49b40f44b4b875e2b4a4f5cb4b06e605844f552ff8ae2167a4e5c605139541160f99044a5df052c9778ad2a5e710ac57250cd952219da526ca4d21994bbe3268328997b04f40fa832d19794b36107825ea57719342a151e785a2193a3f6c7ed2492479c04f4a43948606fa95ac03100e512be3688165095d293633e882f14993dbe3408f6ea567109c25146a7824619640ad46a38d4e1ca435152a5801a0892946c0cf03d11a864248847110621ac350872d217d4a2e1bd871ca23f048c0fa813d223d4a2605d91838282460a93dc6cd02c61bd43d5818ca4d719544cf52618406097292cc6cf06951f4633f87d1013d494e1ff89308de719543795183873e1a048c1524f88b2132291dc4a12476128a622c24104523112923c75b23013d167a88f45076e3ce291bc45b091d295e52b8f9d07763e22737d2371cdd3d361ce8f4ca47710945694e6f9c6a08a47375123a29e) (ReplayFast.packedGroup 6 0x4724065907892b303e49b393690ae2167c29d93832702096412a80a901621d1c1a084a309423fcc4ac9387003232b40938115051206c423d495981963fd40c9c3a900b103e62c2825926d209549c185710b3e14ec87e8193013e3c2c19587410e721d1c1a0806301f247fc38e849f26060de40a582d7270d03e60f989b9219a256424889f900ee03e460c50cda03e1d5c4e049b985661d7446e933912c11a7e4e090cd12d9064e1958097013e1d0439c87471e1626e4248834102960ca40c9871d26060de416b4193917e228c45b89f9118607b426f83750d3e064a87ec097013e43541958f0b12b6038e3af8063081a2df40e380e2a1ab027c45a5035a06a2572208c411133943365c08757230d40d63ae8777129526e604f8f0b065622e433e813f117e1d74451931d0d4926ce4ac88b892b7256c45e495992b20acc4d9495b92b626e2785c8c121aa26fa4adc2b312b52e761a087390e9e1d343a08aef0e8e171404393850a860b2c9c881d7270d27ae1bf930f0681253600692ce90374c0c16b430d8e9e1d34145826304be0d0418c8b9d03d106460dc846f0365027e1868191013e206c2fe85f9250217ec0348a751142253424f89eb106e02f49a390f319370b3433b49eb8bfa17e494085fb00d229d4450894d093e11b422c937515550c3604f881b061a0644450806b260e029c2fe8747219a43ca186c09f103606443a0874f0e9a1d1c94081fd061a409c785430d893e2284034830d268e27ac98d828b06a643f24f5c0e7197245a240dc191013e206c03485fd14ea17e42fd89ea973b0d6484449eb914212844a6c74726924cc2450c5990bca18aa186c291014e03a4073830c904f0b0c4f5481b8322027c40d80690e821d3c3a68747204e326a411c3b71479206e0c8809f104601a44c8881b00d217f453a859926364dca411c0690bfa29d403580a70c56166425086199fea4dc20c7c5bb1fa24d3a04fc09f0b76064430c81fd031e02bc7e89365238e17ac27a837d0371063e30c81fd013e064403587390e8e4cd44118253104e063c293931b01e21c644a6418f832201a4035809f0c324cd44118253031e4ca40fe88270b762e7430548238b76208c0fe806b00d21d1c7e8818f014e40d445089caa6bf1c642934b9d850e32b498d9266929b49b45ce837e904f01ac053894c831f07f42dd806b0e7218140618fd10a4e029c0c788268f8f01143e3534fa6ca17aa99ac191013e4da4785c06919370d0478546198c3226724a6c0e71fe6209e3a7874d0e8e0ca466481e88c33209c30c809f0b7646044114619a0321862413c09f032201ac034832b04a618640fc80af068225341be82871936075c0a188271fc1326e0fc87470652472487e494d815e07e42dd8c9b0bd5186604f819100b617b44a6875d0b9e4cd447785892712047430c81570f3a21d299ac1f5231525364dd933512994cde2b085ea99731d3c3a6810d2049209e0d984f7026114863a0873909ea209a04fd34f0322027c29081f9266e32e29a7c5212303030c85e4cb980d60a2c1488cb921f9431613a80948a434314290809f1fa24ca49b2918106f207f499b828b21fb1d3c3a69385211243f299bc09f2635389e0ba8e26a3031d0439c871d0e4213c433950c58322027c2908fd100d60a441bf8cb98e8e0a2c2e2827506a632e44114fd183fa332e06180f09973094c1a0895f9fe60ca2290c99d0a420cdc4af45218322257c3ae809f00b6332c7e8836d06f24c6c1458265270a02f407881eb0a4216244778989023a05840ab815b0f2e194483b933710c514863ae87470816016c5c48521230232e442281c50fde43141a482c125670c941298328a18b04744715089811e4e127e8c7410e721c745f4cbe90e41332e0c8895f013e016c5858fd126360a2c148837f04ea0d4c66586769fa31d744de85890caa056c08e88ee99971d742058b89230204644fc813f022e10a49af4cb9997204743f488ee92bf26ec99a81f5137e06444dd809f00b617b43a38761129a0cac7f4895f0816148442488450f321f640a981c7026e0c9c1019153053525363b0840b1711208e9b3860b0af609721e5cccb0795027e0c880a700d2027c41181d7199225343a383251e17264412e494d8322029c4118cc903ae1d1c129894c9993044433b48238322029c07480e7061a09fc04f80af00d61d3c3a0874d0e7207a466488230a4e0d040a58315093e0dac278837e9047064403580a7013e1d3c073874d01d207a44118cc984ba3fcc9c648238e9e0644073874d01d207a4250814b06810c366648676813f064407380e9014e02bc035874f0e821d3439c874715de4bfc12c825726ce4e0c04f85390a4e19dc8048cc9031e07a4193811102e20dfc7f491ff13f2354c68c82eb1add063e7fa8dcb093e0fdc2729066813f064407380e9014e02bc04b874f0e9a17b43a3858504b2095c9c18677201233241b68f0b03d20c9c41f815d02e20dfc7f4886309964a1404f89bb27124e4c411409f9fd207d4186875f0a3a2124423888320ee027c0c788de9e1705142504cc98e9e1d043a6828919924e1268fc8ef13120dcc4de49fd89a22662481c90313e527ee7bb890f9e460b8c71c442d9c1e3c2c1758f76832303bc0c8874f0e821d343a3842d0bfa17ec2f290271a5d10b60c882850e820a0c8ed8369263e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f1e65c82d88f3715bc3e347978ac2079a393c37d20d11bce63f80d91a09059e3af81668d9b1d7c5ef88028ca71d3c3a685c504fa422404581e88a432bb40e2834c88af13ac38d40e38ca61364908409fa1aa027c9bd80e30a4217f44cf89a10eae07cc2f6899301720cdc32a8063080641144cb8491132a048c35393a323de1e543cb8967102a20ac1f6839d076e2b4c20a8456880f10bc24f40e381c6266a186c4c909f1038e86a937b01c6179c2e785fd2676267c18689a1066e07cc8f5884710d62124441875f266a1bca186d37b0bca188c04f85fb0bf21d040b6837706ce150c165932681c7027c0718587133643549bd85fd2676267c19b90d5133e07cc8f5884911064dec4d086551175027e472840721aa027c4cf937b0bce047419b81f30e821ce49d187970f3641dc44386cd06da1c9c186871a8e4f132c273818d02c62662366c5e70e8243a4186c6511175027e393833711ca4dec20385e721aa1c9c04f81ff0d9a0c3445c836d0bfa17b408e93191312258c4d18a330a1a41149d180d313621e5409b881507da0e749b848b9a6f6101c2fd85f90e82230a186d37b01c60c3445c48dd86f20a4245dc8bb0d451c9e86a80e3080e4dec2f385fd0e8e26ec47988dd0e4e0cac7f48a6b14ea12844f5814b24a91c9e08e898d00c649bc1b7816102ae1c9c3ca87ef22a60d3a46ed37b01c6101c2fd85f90e820de446e48df8bce0a42186d37b01c6027c2cc828b270a022c5d4830c91bb22e4461c8c321d11b369bd84070bce0de436648c3a666150a45cc5e50521101e472899f066e22e42e7899f1342101c08e83751a164e8a45cc99f066e4dec4cf840713421d5c32a811d117222ee2c2862a9173018c0ad46cd81c60a4228dcd0301b231da203c99f03da101c9bd85fb0bf2027c28d88df11861d5c47385430caa0474366928f117622e42178491195a19c446e8aab05960dfa473c8a126f5230e04f88c291bb235446e48df86ea230a02ec3370cfa04fc02e48dd80ee19c46c048bd9f7e2b4a203c4071335228e022820c880f17b404f937b0bfa228c45e875f11ea269c46e88e7016e101c99583370caa3fdc424884511be220c40a924b0d460fb44758585073a128c66a8a1114ad269e9bd85fd013e228c45e8337013e4dec2fe88a3117a07d447a875f261123d63af8337262e23d245ec1f511e6270c4d391b91ce5228e45e851b1146230c98888c0a17f11bc25145a9823a04f419982c302c24c54884872f0b521f9a459c4f10e3d1a7e34f88b29a5f0dbc1b888f481c74e049bd85fd1a5e07ec071809f273646345ce819d273e42fc9c3539f8e9e1d349cf53a380c6055a9d0d33513414e7e10a90b904bd4e765098288a28f13a48a345218bce14829cdc0e3264d4cd61b889849a5f027c9bd8d2f273617942fe85fb266934be9bd85fd0bf6038c9cd85e51a5d4e6e9bd80e30c55258e05c80b712c54e6601880b2a72f0dd43665395823a055a99ed33d13414e4e2f3862aa71b098c18c825ea70f1d3c3a6935b25194e0604f937b0bfa17ec0719305114234ba9bfc2fb1b494c9e1a09326a6f7267454590d492af255c4d6537383da228a9b3c8811b75209e0f6811d104d4d3e2dd85eaa69307dc8f5533b880e264a476c4cf11d94ce66b08efd05d237ea99ad079173201249b953318bd2150a993c26304ba012c4c8531d9972006288bc74f0e9a4e3488b8224a59f048c32d8454a30f098c37bc25d006248aa30cc6150ded138e084930c840f1d7c27140f9a6064c32071d2cf0bf203e430c859901c6188c4f590f3093e2e748c386430596081c989ca13260f0dfc14452cfa1aa03e43a3861914d6027c3a7874d1e164e0c83c825b066e018c63f8c2306020bac6028c6502121c9498651878e8e1ce41929347264d433608a843a9f4f31fc1dc8f4281c703e430c80e313d6128228dc3371181038e04b809f1e16256c28d833701c5146e04f80f90a361862554c3eb05ee26e67c88fa7077232ba28dc95b26d24e0c7858585012e1d0439c833703ea12842519031058222fc2058d271092220c351865511861c6c38e84cb09ee13ac1b683790a351fb64cc8417132d1a7e4dc896c8c3315c407c869f0c3217f42fc8623013e1d343a38aa9016202a40fd918d09e606c40ce849f0512284c9c88ff520aa123c9ab923c8c331a7c07c809f0c311a7e07c85710b0a027c9b487ed0d3e1484554469f9e161a7c45a47ed9fd21fb281ac403132527064e082b312c133862018ce09553253498293128d3f2aa481a82b30d3d2aa619989b9155141e6018806e93d715c42cc85f90bfa4cc23f6c09f12b63c2c04b80e30fd9186625085710b3217f44f5825b175200c45cc861893d717f49bd938d26e51fb607c809f1e16256c4f487ed116526e6159894a91ab195432c88d481f327ac07c89b9094240b624f8b9d89e646324dcc34113d603e42fe85f90b32188c2b8874f0e9a1d1c4dc8b9d02964d5c816828893d703e404f907913d532b645988c3116e4cec45149eba19a03e42cc862304aa127c656828921e627ac3318206a1fb073429350cd81f2027c25090798bfa17e42cc85710e8e26e44a683ae995b16645ce49b98682052c56992bb270d2566280852681f34d9c9b480f912b207ec39c80a9016209543a383411fe64e1c4dc82890362149a4dcc6011426) (ReplayFast.packedGroup 6 0x150aa0ec1730031506e0ec83f109911dde1998776a8334a44077541783be123a8b7c1d9099143f60bc916ea16b1d9c27390fd216927ce32c865b13e5505626494138db61b7c2a154118bfa1f2aa07c0c307f5503604883e2a8171d1c1f7848e8c73003c31c54098ae61a2c2a15407806a4682a02c039011202caa01c0cb00315006068806ea7ff1a2c5f344e38356138a9fec0e914454fee018906707e2022425c81e901d202ca9fcc1ad221d4fde0448018a7eb4d640749078a7e7021c00c53f1810602243e553ef887e43fa9f6c10b0031189e3b68626902711cc40953eb802a08541684a778ab229da96ec56125ba428a9f4c65f0cca272a9f3c3890d121d4a8b5c5df22d54f962ff936882bf024c0af53e38bfe18bc316857527a244c41fc85c101260f8c28985ff07163fc487291a50c7a191434586db0c9d37be02b8deea7c3165c2c885429f9b1a1c3644e8d8eda17f429381d107f5355e7e682249a3b347418082eb1aad3a2660e9003036931267448e8d077e31226f7c581075d347668e82ed1bdd4f7e29e85390b494f768d282d28c8b19243228752a7b71a2c3a98649091d386e2218e1a9c77111c71d53d993b619544ec53d78ac60e5a9eac78320164f4e062900693a327141cf89d0a7a3432c2ba935700ae404a9e7c577044518f631f863d0ea54f3612a90f4a797049c0949106a1c71da482745198eb6136432d86cf21c6146214cc0bb05314c268a1876d23c64c22352c86d0e621a929e4c55b0b3d4f1e34286830a854cc62f09330a78b1da488586830cbe1b22811c41d2046298a9e1c5fd27831db4317522583e648929dfc7630e35336e65f82ed19b54ef60da93bb812e29029d9c43309914c260608836a1f317cc05b90f892af4ecc49548b792ae22da72ad3090473395412282391b6d4ee62be8752a76f2bbc2cf53afa75e169a7d3cfa71e914ed61dc8ed4a767245415988a8a127099c155860926f9398e00c910700960aaa47ac229047a398a439c371130d21b63ae88f48c3f17c43ae85890c3e21b4439883321254c5698a8da0a1271fdc84953b19d963b842278d46a75f096c2bb859ea75b15d42cf53ab8b121a929d4c53f26ad3e867d08ecf1dea114c6a553a7889e3b32038c071008e01341fd53099d6a4c246ea53a5876201443e552e996324ba459353a39dd63b442248d4ca73f3b3c77484491a954e6e01d8394a713199c9c3c4f70e454e063a087350c514dee7608ebca6e71d0439a862ca6e3165c2c89074a6db164c2cc90748137026c08053698b3a4cee3b4862ea66b15d42d1533384aa2f1a995c23f23f14c9e2b892f4a633060c0c38d40a62f158c2f553159b0e0edc6c948d991b224bc1b9891c9e8b3d144d18f3f076a3d1a5c2c10d17092ef62e28bbc99ab1d9c66a45518b9e1542988c1f326e542d636b90b4a5e7188c9b452ef8d264bba8b8c5f722e12a463458a90a3f3154c5bb51c58db64bca7d4c6d723f132463498fa896cb16046484145828a2d921bdc37b23892cce0138b32a1f3103c87c4dcd809a373272ace5504563792735c57b1cd541a63119068a61308bc72752bf8af2150a6b4cd6906730ce44cf525d802200540395255806a3742925c5c307b9329e7378ca6a46f013453a51ef8ae2182a5e7c58b179d47ae01a92bea3730ed41e08f6ca1cf158c94850898af20fbc5cc4fb180963d62763d0991eb1348e6918ec71a51348e22384531a45230e84488c321cd28568a98a149f433e846a8844d1a853e86228844f1da9329e6ef8ee3045e394a551caa31f623e841df8ca698bf15ec10f496b827e25aa4d2c9a518bd2ef62bd8bbc98c331841238de6a2a724e42028930a213030407650d783e223627d6c06702b13716226838e99b30f141dc8fac988b336468a81831bc526966e28c451349416e2aa8e489ad30cdc49e4d639ac635bc2238d689873090c61c4f598af6088279dd05b0aae156476a4cb39966114c2248f5899673d0c2258f3a9927324c6048c11088e3062649cc9308a611246594c93992e112c6494ec7889238fa62fd0d718be3b1c60f50d7a212435c6db5109848e08b472a50d598be091460f5089a112439a866cd451a96350c2e88d48a113112c2298ecc9d8f091c1178c3898af386c68e844b1c45274e4e98ecb1d8e31524e9c9d31d8e0ed462b49d393a63162763c3bd07863b1a834c5710ab6168a7fbcff718b23b8c81fc3c51d953fde7fb83c1078e31527fbcc5f07863b4276cc48f0935369e98f91db01e6288c9ab4d8b9b16317c62b83b718a9362e92e83bf078a3b1a685c60120ce262a682cf3918ee0f147a84cd589e2149a4f7c58d0b1627ba656cd8d078630525efcbdf191232041e08c8497bf2f7c1e383c51ec52f7e7b383c31ee528ce32690cc93d7155c37c45518aa238824e9c3b91dad270e7558ead0772314245dc9c311763b441da8ed893873b2c76b83b71dc526de9c4899c9363240420088f6935713444e949a7894648dc25049a39e8a0f041dd8f36931b047c0f6833323dd26260fa936c92c71d3c3a6810f086d23d62c4861e91e723bc4d589b71f36047c475cda7088e362a406c16309a22032473c48f0941230e81f8d4891770eec1e08ec68c3b1d8430e48b984e2029c1454887894610a4250486b84de05b41bb8368905709bc1bc828890071d040b88cb906d5)) (q (ReplayFast.packedGroup 6 0x190433a53ed86fe0a1a9ecd0b70a861704803504b863a412a9d5d1c303f207a407880a51fe54d9e2dd85c1228946c6905898123614d5645a935512412cf629c8b3ca363402c153496d865a25b27bac0c7236126fe32f86650a85230649689bf056a2302760d20b2015399e7608f749b7b1d04153485b809a00c49f9426b852a16cc42d800504d5358e3b494388f6700a406f87b292bb25746de82351c3d257612082291ccd22fe2a08d629087210c45f895ca6ab0ad44ce48bf855e22fa98cc0c3017a0f82978c8f51b7208d470352e18eca18ba47ac24111e94a8e2ff809ea5130a440438288a4a31cdc3a3862ea3630f6c3e551ab8e264cda8ccc0c105552fc65f88394a27f030ca08505b881646646935025a7d2199484850058b124d527b3c69323613c3e75382e91aa1253e4a78e229c9f09dc370836a9ac709cc44d439187c631441c84d558b8e12dc1f14cb38b2e4f1a628c15f22620f7a61cc53f0a76167a606c2232192013c8034bfd8abe30325eec2eb05fa0c046aa4bd997b20ba417d8f0e97b336041718d5e9797083c1554bc38cfa4eaa5d9c5fd07520fea45ec8bd20612e9629c85410ce92e46007803122a92e3614a8af491c7060469788e297173fec1044b71889a2dc25c1c1af25452dfe1618efc96f7026c31e4b6f8a2646aa5aac53f0a7616925a3c43f00ee3e8259cc53b0bd52c960a5869320620ca4107834496330d5416c4b0784ae4bcc1554b0180664fb256ac2c5141a08cc5584abf8d1a296a559c2ed1bd12a6e62f90c90c5d0cbe1b8832e845b08ac1168c5094cf30e472742059342267c490896712aa1d5c1024a639966358a102c20524a127ce4f993d8946728cc5694a5b868a0c9a52ac7471f620c9a51cc5bf07c528c6196896694431674315497f9ece3d8c1dd8f6092a716542cd8542856324844aa82b11339253e68e8f1505d2363a489c54b20b524462c489d6914f14f429c859e8fab0e2c3b685ff0ea51bc61c48143204a0b1e344832484d3470c0d9420ba1e618a2104cb19058a24441638a210466010437885d31672082c5c888a7160216cc3ea8abf0aa6008410087b7104a1f0c13482c30411244637885d316722c6445387d504162e441c3874f0e7a0e241c58b8d0c5218444a982c3129d0b1e51c8b19114e1f541c3838b058e09644888912858f2afc37885d3058e2ce2488c8a70de2174c59c8b190faa0e241c582c312211bc6453820b0de1229e55f8b19114e29544bf80d9144228e4518838b070e2bf45bf820b172216c416291f914061edc30887c3200a2e3407f8a6316f60f9c5f1497f92fe28e658c82c504522afa518c2c5071228c4102896694630e2c1c38afd16fe082c5c888a714aa16c458c897f05662afc501c55325d647e24bfc8a714aa0e2c1c38afd16fe082c5c88abf23f2009c4a5cbfd0f7d229e55f827f114e2dba458c017001e04aa105cabf04160e1c1c588b11602170413e801714ce0e1c1c482d091632afc1b68265050e229e04b8ab284172c641628b6f05022c043ea820b14420104119828514aa280c2948abe84172c645b788b105020b143a781e5050a295455f88a725e2009c105804516f61f2c5f148b196322dbc14087d5058a2e3411a828514aa2afc11d87bb0fba0adc06f8b82914f4b8404b8abf004e4bc416281e503a60e2c58c87d50452082c0228b7b11622d545c180f104b2037c453420b96020b143ea8229041522c697087d5170625fc16283890716252c458830901be174c59c497f97c61d3c0f287cb058a07940e9838907164b8407887d5012e252c2e9830916711ff63a781e50f951f56162829516011dc635d913e8a0b402457944798bee4a2220cd3191982061467943dd91f2276c26e89d480f701ec3b8404395aa2f0c021810107ba2e9461583c714610f76021810107762f0a07dc5130a2a50da021c505171644a402185051715010e0218a3101f64adc5a340fb94b6010c51880fb17160f7494a830117b90f7695b800681f7296c013855904021efc4008b710a1e10fc07d8bdd0faa2f2c2249435000d03ee229844712fe2a6a021c04317661ff4288851507ba0f7c29c902a808710645ee855714b6010c11f8b24808701f40218027040228e43db8b8b0ee203ec54d8ce7000d106652d8027164a08fc06c8419174a0efc080855d160e2ecc03e8a391716027402187850ee203ec54d803b08f12c1e288851517fe2c1c37c85530bea2f6220cc4190ffb28e45c544198aca1062021c5130a2a010402187fc9473144c28a83c507720404a1b8ba48a0b14545e18505076a0f0c0808ba517c628c207dc0fd01f628e25a3c10104822c9251ccb4714722f2a586c563257114a603d820b961a14ac294820b04d52c3610085210f6e14bc412826a8a432c34100432f865e0b0c33f86cf26ce1f943f78520a8872d940668deea88313740f89210907b05bc0fd84e9036d20c641e883082ab048c0fa8154a87f19a43308542a87b0e2c3038752a87707e405781b8a87343cc31754378aea0eaaa0ec4e7025d05de0bb941ca7ef00c49fb54358d76128aa19c55d0b3d4cfe19b933ea8631dac3b38670a85f0fd4a0d87caa82f505c1fd542d887e127aa15c37f0a0649c20bcc17928531b8c1b354278aea4b12a12c43f0945508e2ae866ca8430664096541fa8261d4c3e5868b07b2) (q (ReplayFast.packedGroup 6 0x52de273927ea96b1d6c5be406d801e01b289bc031226d52ce12e8074a963116c87f54af8aba1af40f34d53876228b257bc3011aa51e163c28af6a95b3d9c1a054ab9d3e3b9c1758ddea9533ae46ea82eb1d31529e24b8130a94b354469e82eb1a294ef60ed81d32779528e2ae867494e3015453854a1a38606d2a4fd2d307c6171c390549d9c2a0bb46f640e383ee038a890c36b03d20a74890549b816202a47fa549996ca0fe46f743ef8b7e158c2ba8397001a003c1d783b107c60fbca049413204e1d4c2cf87631619252e06c802112964caaa4bc0fd084152562bb857500b20062a49c6d70e39524683690fca91f22f46f78c90a91b1d1c39c86c8a7a7150c43f859ea77316744ab508783e6018c843886ca4970df40dd4ceb8aee157435a90210c7a17242a148318af24ee2241c83109051a762c4869c99b70dc490a4649a016314492593d28967336c675443d8c9212cc21e548ba0421724a1f54778dda175a7c6c29f05153e2e81c85d71f1a1bb47c54ab39566374aa2bc37702554ece097837e9f971d0431741f183b63f2a092c1f10249466e1bc919aa7230db4a2b4b7b858a2dea116c22904592f0e3ae8bc288af1b5c22b4a77805e29da993c55d264d4dde04393909697109c5a54ad582e251da451c02f114528a65148ad49767032c5d94bcb8bfe2f2a58cc11116312dc62aa8b709227156448952c388e24b0a3eac50f0fa905ce0b993b29eeb18047ba48f388f623ca599c54d166536d61c18db4979f102c5e745a986de16a293dc4d724f52c760f88b1c913307d444c46a7866e1a9a685cd0b281d268e2c289a29ce71a349bb4b4b8a7e2d2a581c1ed1ce529665818a58a22f15ec88b548986662e023f4c3370fd108de5338db71baa08dc60f548781861f2a277c4ef287552163658720a9073d9c250548180522bdaa3fcdf31c060b7c690547d9ece127a442c497068920c64188884a8f73dec70882eb1e193326061838902961a4c9598a2319920214078547983f613cc0da43ed873e205441783ed0e623292a3bc2c906d551d63048980a1bb15dc12b90dca8e7121c13354718d561adc3a9546f8d0a160aa36d14b0c5151ae3b486c70c5d3afe36e86e127c1106620c8ebe92af17f499d48439086255aa34c14b0d2638b2a33c55b0bd519a63308669171d51961df8f369047253c4118a36a8c707e40c8488da2be0764446513b8bee44eaa30c59d04c531d663a83b718f53d1e1dc83c51e8d120e3408482824b136c092545f8ed216743644fcd9f9a126a533c22d14cd51563a0871e9d1f0f1474754538d120c9a28ec75b0a394bae36c837921d1484639f871ea2031d748804483882e120a406c11d101932c60fa8cb0a30717dc8c151018b121dda841c76d0c590dce1b99100987f08a461f5025873e45c22dcd0fd09fd09b603e85b904d93f2e0ee87529eaf1a24191456f8f8615ba502c559140914a601385289cab00842a992eb0401228e2ac82008adf15bc4514e058d921cfc38e4bdd91ea39525eccbdd17b11ebe09e83830f5e488a350c1f50d4120a60eb81cf036d1f7e2fe83f4885f03347e5441b97f63efc088812e841714dc29f859104150e467f7920a857b013495a4205840a44b423e90251a3a18341c582931856013484194551bde1604921921128a643ec8b5863300ea0344984913f289e0e4439a84a5085e0d141ea843f1c0a106c41487df057938167ab8e3d049638127abc241047a3d5aa29c205204a5154a218d1d22be013403a90bd239e4ad49f1c37f0521484610290251a3a420ca278205204a5154a21912d1a3a490c8af85811bde420c02687350eda1d9403a92b5199644fc58590bd03d64f8c148916b072210bc26284cb125e2474496892911b21b3c90853e3a88642f43b2837ea6673d5471c82ef1eed44b6133920b0a61420e03a876901824f8c8495025840a40942d3857517c64cd470692c524160334304853b225a052c8af925d05ae4ccc1925025840a0134a29807504ce3fbc102902521062c9481286bf210601340398035006651763b98a370782253aa2bd45705fa2f62a2bd4571a520b9c68b545785ca0bfc6fc50259cd6510c6f782671fde052c102838b28ba288c3e581f9206201346159131218a4ad47e88073006a00cc92e92430b02121c812916105ae0dfc29d92b90521409681890250946517c165835f21ca515c3a9545f85ae4c8c1c8545d809a4ad4585545ba41629d415544bd8ea612f4a2854598e1a1c043a950258ec640947e654578cd611ec3868566a8ab08140269453a41629d415580c100e90abe4aa82af116908161028074a8a3191421d544f8c5a18bc2ba90faa4231954908511186ee4442a25d44b036551368628326a89705b49764205840a2482a0fc48708f543162be869325890816102941f16ca0d1447a4b9182ea43121e5c7610b120f2a102d41f16ca01342d3857527be43ec68e85a51fe21cdc3b292b500e64c6c148828b17220d4c1948204a8931d8c364866709354bc692187829c1b15f434392c486b717241ad827c91eb23d470692f0a48b0134922541f9856013415887691a3a18bc7f8862d0aea2f8c96280c3227e16fc95a924301e2074ca0f83e2a88f12f423d4d1d8bfa48da4a7cd1d129d51162dd85bd0ea5493609e833324994a369ac928ca5c714dc97153f38ac2) (ReplayFast.packedGroup 6 0x22b61968b7e80e3503c03843ff87fe102c20088ad281e25021ffc947115e0ffca0789428dbf0f6436f916f07f909ee13d817523252a362b193d89513156c99a4a5194a208fc1208cba950b15648424a8180a6013c0f4464d822a193456f4a718066119a475c8eb14e236a42268d8894e311042218d8e91d723ac6d64a6996ca4b5419d903094cb1d7c823901b2499294e04781e894a337a477c824718c50f7e1f083df0b8e1312523d09b28cd28fe14f9384945f03a407382a903d1289e3a3857d143b521c1d74007800e4482507c00714e1282e003913693ff001c6754831800e20c24fec00727a50fbe00383ee9393001ca45494b800e51c2484c00727b9241e003928c90ff001ca2244bd800e12f243bc00728a1215600394589083001c82547ff800e4eaa3fcc00723bd1f4e003900e8f03001ca1e477f800e4fd2282c0070a091bc600386f08ea7001c9fd4751800e4f6a3a6c007144d1d2600393b68e87001c9ac4645800e191231ec0070c791cee0038d568e57001c9f34133800e04ca392c007145d1ba60038aee87ab001c1ea46c3800e469234cc00724651a16003923c821f001c0874675800e4772323c007234d18d600390b88c63001c43f4515800e4362289c0070e49144600390908a1f001c81044ab800e409a23bc00720b9119e00386308767001c80442db800e1d4a0f4c00703d1093e195824f14be4352154c007032a18c204ec00714e20eba004c0070b8a522a001c009000602720f1c04b04ae45320ead049207106c629f853b0b45040629d85a081f718d43c0409b8a7e19ca021c6c7279900fe19d84a0800f001c0ea80431f3e026c01f80fb10ee1b1c08083bb159903ee0ea80430a1e144c420809b0d0a078c08083b7007f0b6c0d880fb18560404154803f078a078a16dc1d50086144c28a8ac501f630ac0808a0f078a2b0442a846b0a6e1d420d8c1b1151a0c045d642a9836228fc1808a0a83c706c45ca8301151106c634c8007800e0754021846d000e311c04d400783622b845bc82fb05522d3c553810901360754021846f254e1ba453286c7000d06c604d81d50086143c28981e3157a0c0454281b1157a0c0454281d50086001c9fc8a5283c7075402182fd05fe29a40f180070ffe291a0f1c2fd05fe29a404d81d50086143c28981b18d8e11bc24e409b8362026c5b681e316a60bf455c41e38766078c14581b115720aa4598809b16da0c04540810903aa0b6c02143b383620754021809b16da2ae418086471501078e0d8809b16da2ae41808a8105522cc41a988fb0a7e1d240f19213064e2ffc5ae810907661d3458a827f050229445b4894b143a00cc025825723ee453a1d9c1b101362db41548b3103aa010c55c83011502001c0848a5105b711bc953409b83620aa459881d50086078c28987490a2a190c16d81010136080c1938fe505aa0054395871708ce14dc2b283b316ae0edc5ad44678c860754021846d0ce90aa615482e505c606c41738ae11572075402184670d7a11b486f446783aa010c28785110956001c23b8907148d0aa60d8846705da0aa45a989ff16f10aa623382a903620bb45b6869983aa010c38b8c028553119c08c82c103aa0aa40214535824622da233c2c103620754021853508ce2a04154ca99055116d600692028a6b14d43a18abc8a6b2a140d8853516a50b6e0ea82db00850f5e2378af283630754021850f0a2206c41eb85b515c20bcc55e81af0f6116d60d883d705ee0bbc5bc846783aa010c0d787f8836306c40ea804301360b6e236846683630cac0f1874904060c9c16d832b0e56075402183d70e2e1dfc2878511214211b435d84fd095605f40d882f505be291c5688ab5004a190c33a8abb05a6159456e835315822abc224890887af0f5c57082f914d10f5e17a82f7154d0b6e195874903c6080c19381d500861cec287851105b611bc2da86c919ce0f5c17b82ef0d322de21ebc2db1392075402183d715a22b8455a8ac105e604249098447157a4a9c1a383530d86291c55790a715b916d60ea86e900850b6e19581d500863f942da87d3156a0b6c55e472b8e5627f454082ef150927f617a82fb16a51cae55c872b14d1272617082dd15c126ae019812a8e871d0c5bc82e3169d23de2bb85a28e870bac17e8b368d0b143c28986c7094117462a5802d071d119e35d90de83bb1b1c1a241d5979a1d0c4fe873b09961c842f385110a2a17d438f89c903ba075434289ab08ea117454a8b73175e23dc5df41dd88ce075626581d503ba27f40db87430e762f3438f872103720a0c934890d1ff6144c5a885110a2a17d429a84750fa617424fec9c90a2227f44e4851106fa2b224e3c9c7036927f64fe88e4a97b234c26788ca926f24fc2678936979b27242888ac99342133c4cc49c98a1e266a2e8c51115a22b042e88ac891db094c8cc44d188fe27b44f184d711fd11fe23f88ed120911fe26884dd13cd0aa6154847f154d0aa61548b4f05d22b824e3cc1d08f526ae202890109a22792233c51108ce23f647e84db135523f647e84cd11f123de0c28bcc8d0b143c2888515138e272426888f688cf143c47f850f08ce2752341c6850d061d1c8b59286a88f0e1c28787670db220c281ec3950726003481e44b7896e511a37ac65b09be1bd2a5dc8a121e650e431694b98b2645aa88ec7652239)))) (q (q (ReplayFast.packedGroup 6 0xef470b54f989421a4c4d354f78066497409654f587b244fa10fc203043e53ce1628514a9e314f483354ef8c5e17f455c540d8ed24492076c1fd01d9495e0bb84c2a2770d8408882d895bb0da40b88add06c926d61c48ff3003207a4088832882e700643c181729353428c0f4497182ee50324b0c9a912e226d489d89609cbf1da49288d630ac21b224f1c6351cbd23fe8f08a4091fb23f44f189d509aa23fa127c24f24ad19b631e866c8d1f1a3c2c154ed898e132422c84389f6317fc7d854eba63a00640878aaa9ca74f1c566422b9bbe394c1158eb0a9d30e1c0f454e7912631527ccc9bf0e39341601b8132889f113c7cc4c7b9a0a31ec1e383c31e7d31ee63983c118f5539694a86c8a8d351a425054e38c6a4ad2a70cff314b524f61c485430d221b0c9904919923224e4532893ca9bf15941cb49159232245449c4c2b941e30ac0f45493a926140aa6ed0311fd1536e3b2871ca9b34f9496a54d7983e0f0c6ec54d58c86358aa69cdd71d8a0c046a05273933e49cc4cb402d805a34527f8c3251b061cdc3a38ff0a9a3095c31554cf84b203ba75fc0e91c952d6e75f8b5b05ee36927c2c6c327c1360e348832499271b1c163444b99260f0c64983bd1f12360c2258f84a26f1b0c89b54cd83be176c1555227a44e404aa65c06300ce22a2a64c6910651531e2ce8340a98b1db482751a78c7a469aa4ed49d04b5458e2a1916324d9370e11f82331b85530e2de87d29c97039c1d986768aa315542ac85511c951b861b586dd0dc153062ae863d0cdd52fe8948a40a93b15dc39d548b853e096a7a0cb011482043a63ecf4118f94776431851088ef0e1c16d847723b9465636e836aa2f712846488fe89c5716d490d457f8afe1b243448224815702940554ca18dc6328252cca5922f6465471554719e8a36345af8b6307820822a2cc7650c5151460b881e9021a0daaa22c63d245950f62498076a147004c85152a5a54a097a9cbc11d272d507e8188266a833191421c49bb8caa26ea9fdc9a10d431a844cf53f59fea12829f3c1d303ca03aa7e5c7351f954f7629b912aa7b7283c1d853d983f206d29e9c73f06ae0ca29e2c5150e751c463828710a76f1a4416d53ab8e7e0d5c192535987160a9c803804f24654cb602782229c6f004c71b4deb9bd6382a946c495141e0eb2927c63500e549363b1872aa47b17fc1c58769278e0b6a919c51504453e667cc8fc4a457113c475520391d6114c7cd51df8b7a477636e85429c6f003471b4be796de2f9a8dcca6f14ae4c54180917a9f9b3f3425151a78c8a11ea8d2c9bf29191b863708542a327504c996516fa01211ea8a7c10f087133366628cd3088e3332388c71105b506a60d4852503fd44de32281169b1b20c41d74c0b9816363460a83b91b29302e89b83c5076e302a89bcc09077e360a348c6910d1a150a890c5c705b5437e3b58526a1b3221c08b4fc9937e218c2358fc8a1ab1ab435c82da9f33114c2288f98a17316f464150a78b82150a851c017029942860918156a1372dec8515091821e11ea845c6990342065c72f4f618e061c3c16d4d5b8682320e35986c505b532066ad8f6119060ed46404f61877a0f0c7b05085a06212827a9d36d0e413d067a083c31ea541766388f2d07723cba825cf3118e20f0c79650478fa64f227b9c1d303ca03ca7b6c0f303ca369a7b4cc9109413a3e1e08f2c99131cf43a78628989b069c0fd84a1283e128a4bfc97f23723dcc1db8f689897389c1b44c49989231347478c4a989b0edc1dc8c4c91cf221c4734c859eda32248258c849edb411c7b683bd1ee5411e823904b87760f1c6415049a78e1b22823c3bf1ed140be3e590279bde28b280dc58320e9341e80d8d06812302443c15021a91a4a1a80dc0df01b23212807c203058a1b0c18f887f0a85402627f85032826493a723c7630e3938de00a8e62986b30d471b83c71c8d3f960ec81d1036d3e5e39f87350d9130ce8458c33184e0f1c70f4c3387820f0c6194f0f834e06740f44ebf96b6348246ac6970689234646a88d09cc31d0401880e900d2389c98e83669cbf05340f44e159e6a0c046b04d5787160a7c2bb8d569bff0b3c2a14ae195c23dda6c4c241047e32226adcf69190a0ee47b14d578b3e33ae9e38510988f1c1c31e4c2b891a0eb2601c31325a92ffe9948a8e97b30be470a4bcda45609725a7c5fb2789245649389152276248a559cb4f15652efe3b190750e352ebe17a82f91bd12eb617a8dde972b2da41934b7f9fea123a5bcc1d303ca03c25b9d41309812db67f9832716ba2da639b87470c592d765ab804900dd2d6e17a82f91c712d5ea2983270ae6167a5a9c37f25d90d66145835905212d4635e8344969f0c047874b379bfe397c1148eac8a5b124c24787370e7e1d1c3a5862d0e9114ae20e852b166d0f9629985ab084212941f2441d81be009c296841c966f037c03e902f083b009c20e4b319c063ac41148e60962b0c046a34aef846208f46e04ae1860235da56ec6c305a912fe25f81f091c73cc44718d6695a3504c2634acd870e3afc16d4ac585f60bf46a84ac185b61c6c1c3837e957b2af417a82dd1ab52af66b382e91e092ae645d92371fed2ad6557862b22524adc0774aaf983a158ca0c4aa79b4e274a54ac143022d250e3b4859d222925067cb91d9196922be5ec949d1a35) (ReplayFast.packedGroup 6 0x245428b85df0c460a142a18b311ee618f448c4b318a2e087448a80e921920af472d4915922a03ba4bec99f0caa2682497c27322852456497829112fa245248cc6c31d85245610e92b70c4a188c86e85850a2e2454a27830d00b6246248ac21d16f24c6c95b86250c46177c86e91030a2e2cc465993e1227e19145f1848f061a2452497ccc7109e08744978e5d8a2e43743b490171cb72cdc4904e53a636194c3164cc7843a4adc4978ab304392dcea8182c49567145c14590dd2206331c5b99181227e2c3c57e82050aea49741a985a5135615745598d3e998f437428b8769202e2dce5f1891d92420c36115891d061924be497897d909e08745bc931b0c4a188c86e91030a2e1644598913f17c625f459bd34d04552cc62c88b790bca177c9788b0f2a2e3834255492f843a18943118517125e513c8898abb924243741158e5d166d24be10e86250c4617942ef90dd0b2224bc55d8e5306fd2aee5858b792636440c0fc9181013a25f648a875122d524be10e86250c4617942ef8e53043a437495b859106fe145c186822b16162de40fc9181013a24761da8b36861b2cc4755421d843a0c3455d83658a2e18ac14282831f960d941b4811122d2013460e891d109e3d1248ed2510ed21b248568e5e843b0874077479b8ed21b2210ec30d226a08744be430d8a2e0c343cd824f12391e6e49780af061a145c30680d10c560a141419143043a2f7446c884f1d0a396c754879b040a3cba497c0ef061a213c497862a93cf490c13e492f8a2e439c49791031fde3d12497c92f06fe279c00792ec925f25f48a8821c923b24b448b891d065e24ba55dc5171537093c49049e7a1ce145c039804d1e8925f628b893f97ba248248fceb507823aaa186c769061a18a488a85f9123e02bc989491f8ed218a488a829105160dfc9c281f924863de2186c7690a2e177c2f2830d015e029c1419143209219443b48a9b0c5e50e45ee85fb0bfa2604320866111b2140c5b98939127e247c47e90d7237d118e55d93f3093614fc5cc848e861b1da428b912524a23f2c07786c9061a0dfc92192ec861b2c2c5bc931b01de177c39290bd219e4c649ec846d08c60c3228bd2af2726120e28b92810eda07f4241833d156a2744363897d0b26476c7b9931f01e6369c4f090832546274a4f0c6c7015a188ca5d926d0ea21b0c322811713b711bc24f49d18eda07f494080ad014e02bc9e0862b1f9654542fe825f00d2039c98e817292bb29646538241045225741da8e68931f05c48b444838a2e4c2441b80ef161602f44be93c10c563f2c2fd848322d60cf4143951f25d925f612c92fc8907145c07788370bbe1794140833d22ea09649e085fb22c6120c1bf41738bca52ec9a381730a01120e2f28517106e177c077833d04b245d414093c10bf6458c68e8227250247ac54c84cb1fa21db4068817d165a4d040d78341092a295c52c89d113c2276c4be898f0906279a4e8c3010aae196c4e88001198d145e28b899aa013296452b8301269a4c526ffc33d26d20d026aec2d115220b4a25dd009097607c2644ce27011d222e9a3849b09f62a448f345178a2e179c445833c990f025ca5f8c8892c309dc6ff83668a2f0cf428b888b94420d0228bc34111160a0c2f280af12c20cf42ce86bf1aba097ca6c8b0f12ca145a25dc4bb09fd145e2ce825f29b2450c28b936923b63f2c4c88369232e16d49f584c708fe4e446434d5d815a029c03480e901ce4da43a794ea91172584148888b0681321e6ae8c8691170cf42ce85e512c2145c19593b927ca03bc5bc8b0b263645d46b18fcb00b601a4445934b092643baa8fc27506ce0b3c33b534ba69611e2445c1f90372064444584f892c325841a0509182ee006427f909092c30cf44b082851441531e12c862a92c30cf4a638960aa3b01ac33b8ff5021e123a4b0c3410ed225848a18281222925864b080eeaa3713644d04961867a0cac510828126d2347498d8b0b1f9649449dc806b00b61da428b94bb2a360dfc1b59055091e2582a8dc517217a49b454889609f374dc435e90e8811f023c13e4d2f9a5e26127c9cf9b24063e4c47544db8a2e136aa8cc35f050d44de5bc8b0b226d11e64b38955132e11e44c95197a32e13fa7bccc9d0ca60a2a02ccff5090e01626aecf79077e3daa26dc3dd09b2136c482496b847e39024b0d34d12c21d6c9238d5d12d543be4d088e5132a1d6c8775517a486504c1f1488b911605caa8ad1250c5e542c4c85513a6da0b6a885c20f22052fa63b28be88bc7178c3b2910b20ea2dbaa88c59d0eca18bc5a7cb4f0c55543e6f7857519220eaa8b2d0cb17c6459279bc3bd1e6d1e6e14a879aaa1b264402582628a2b080c1628769153618ac7e592511cbe1454364864326412f9e5f382daaa17080c162804b23b62a025f4cbe929b536e608c8ab2997332e41684c5f845a375461182331b7130ee320811694cf17fc62f422d94ce08b411f823d1875540e5898229156d397695b9503076a2cc66fe82291cb92bbe1ab82d284572cc4577822a84432a0411055099cd6274a6e1c45908de2a52621cdc3188608a46184ae195c2383aa83c2db20bb0d5c3a646efa0ba1bbc7d355059efa3aa45d78d40aa074adc5f18ccb9d560ed475642bd99962c3c15e915aaa030e748b854ff8c7a4ab2a7ec6d929b553ee3a087209c2f)) (q (ReplayFast.packedGroup 6 0x2b40538ff324ea0ca410a8def137724648b44899843a082c23180ad015e1a6c19d8fdb0976531c02c83890942128c44c91290b261664144900b13762b4c559937317d252bc8b74ab3839a369a4ddc487022a25969b5916891330874105833b1fb612eca63825e8b9b17942ef8691014e02b419d83891fb6173412f85930c461894361916a8977179410e85df0d22118c60e89650bce029c05680af04160cec1c484a315663f6c34d85cd04be164c311862522d612ec8d345cd81d2039c03489b480b3082c2318285043a0cec25080591ece09543154059843a118c142820b0676128434994c7015e025c1c48fdb04be164c2cc80590eca18c49b689fd202e2f9c32188630996266c9a6899f1132239202cc46304160a14a63821d06763f6c12f85990b26128413f836d014e02b4057832b06fe0d5416582c906ae43cc2a1916924da17345d9805907be132c5a54983a6364944959446381de01ac034820b04a6087419d910b09423d9c231828723924bb457e8017227e260c16b4915859645aa477d34d11de26ec08e8da488c70874077820b0676128423185e704a63d9c48a836d0f2e1a4c25190e700d601a412c832b13364fec2658b4f20ca260c8c0847e969f17948b590f30b06121c23d938f0d352d2e9fd899a956712847b38217042a260c8b5446388c618aa4ddc9bb1379260e2508b4b09452466250888715a5118ea67820b843a082c2ef85e508c602b40538e7322d61a4410b917288c7087410580ef00d6442c231821722d639cc05e85e50bbe1a4403485e726363fc485e8fd70c862acca2f913f11c7523c2504463a21603bc12e85e50bbe078c98d84298d220c9a105c21d041602b4053842929a2118a214c62b0b3a10a2448c11122d11d5605680a708c73fcc5ca44298b26087410580ad014e39cc2cc8543120602bc1c484a1094640c464886930d3608544fe91690cde10a4164847b291e53d427f420b843a442c07787550b3a1da4943820b204217e4a1f846309351d56077821d22161284231cc9103c618aa10ec21d0eaa179c3b290170a2e118c44888e3015a029c25084a31fea096c6f788a1272652ec213852c920744a413148e381de224610e87550bce1d9480b84630a2e18ac55a8be3223a4a8c41fcfe90ef3332c758475588c63fa410e85171232096c101846311c612843bc80a7015a3fd4251883f225202bc2cc85930b0a2da49b98b4f1bde123c7168fff08ba109c63c907f297643cc2a1890308fe1d542e68c7d112209fc3778982969f24648ed821d0a2e096c23188e30ef2029c2519129015e1664061913f161e4b548a19135171e314413f90650996412c350c6a11a3d246610e88e30ef2039c074806908c6128c250883f015e44a405680a70b323fd433b88870a5a34745f1862d227e1cf40f48e4b12e22cf4848483fa25202b405380970b32164c28b85df0506450c8b58ff52812109c24792d504b601a407480e70cee2f8c89f92d312e2419441f846f14811de6077821d11c616642c984630ef20a2c25184a112322e645a7931b0a592d3e25084a3110e109c33b82790a85246625084a305160a4412b91030b32164c89f8b0f21ca2bf4049848d0916121c9b98b0b06a619dc327847521b11de610e88e304ae440c034859308c6188c312931b16f2246489f8b0f23020ec424582db0ef22ace57e93ec923318943118593173212843a894ba91c7238c3154915a38e389c1bf48e39232450c141821d0182118c28b82710bca2e3c140826300d63fa494885ff1cc644d47e58b0b22a2128c2508887152244fc62884c508de24544718d029233087428b84631232029c12e826304064b5407480e7058a4944a8e84a09233087428b826308c6494498d84a115664b5448c848e9567145c12e821c9233118c25085171fd2179494884871e892456265846f17423fa43508d1f1d1e3cca350c9a10d42237e1ba88e488c7087428b951127ca087428b859d08c6098c2ce87690a2e03a4445d51504b9118e28b821d0b3a118c943888b2a1a0982445c21d0a2e16742318769041601a4112825c88c7087428b859d04c6087428b868328be1a0c9dc8769263652ec3308462843b222c427821d1116237c35d85e70eca4dc438d8915015e405c88790531252494c5ad491581de087446f85e71cb9237e2f387650a2e2d3c314488b8a2e087448c888b239e128c46f8b552192179c3b29017223a17ec879877126c2317c85f928524a624a246fc88b1232237c10e80ad014e179c3b2901717c62da49b993f51229222e48c821d0b22165c445838b0bfe24bc675488b9232432428b8cb3043a246435d92eb0d5e237c2cb80af0bce1d9480b80e901ce44749b988631972222c87948df81de246410e85e7256e2acc46f4919a726087248ac4a1094638b4247845d2099087648a8b73220608749e780150aee450c13f91351232145c5aa85a505b215747614c799e7a3d3c1e18c789cb737ec754823f18e12dce5b98919109d2dce5b9892092c325841b44cc78ae615d425184a11fea123c214949496e708748648919122a02b428b8c5f16e603a407392b727be0c345f18575258a1234026913f12e207a259bc11103d1246648a87691232478c8a149199242087448c8769202e432428b8b369967317c4904b319e5a3cc41da8f2e923308742cb85910ed2) (q (ReplayFast.packedGroup 6 0x2904a0984aa857b016410e859d03fa0af42cb8591092e4c24940908326e617e444880ef01e6476c05780ad20da140426492bb26ee458c983489180b2420c3a781fd043a167415e91650d8e4c242c891230d761abc24b849525024adc92e8463015e02b40738fc70a0222744f184b5061b0ae41868a631249118e02c821d0b3a07f415e92b722ca1b1c984859122464c6ca29891d0573414c490421d80b24c2494081fd0eda08742ef85e5057203cc8ad8f7301de476c98f80bd22ca02b423189e123a5118e10e8059057203bc14180af03fa456c8b280f3017e45b498f91db1ee62abc2f293090eda16948a685730dd2118c1b192670a2e213c62f88d91661118e02c80ef015a07f4079926d263e0454247805901de02b40fe80f324da4a0424f84e508da42741648517109e2cc47d382fd19ad0ae610e8059155e188c94081fd0c1a118c113859300d2238c04b80af014e0a0c073916b0cee18cc07b8f4111220b14104887b14821564017820108de1edc3dd849f0a0220843ee847d094a108c59182b916092246231821d0c4601642c9825911c60a148b58aaf11221db431e8ec291c745d402c8fd1106e4d5c98d8b7925021db48b5926d0ea2276c89b489180b21db48b586c30ba6025c5bc446380b24c240f1821d0c4617940fe85a50ae6118c4718097015e02b4053828501ce1f1c28b80590eda513c55792811122213c5208b31288a3f4a471c5e50b4a016498481e32636499c02c85170eda444c311944f109e2aea231c21d0bca16942b98b5500b24c240f18aaf03fa118c04b80ad014e174c25588e32276538a471c5a50ae65382231c21d0bca16942b980592612078c98d8a5b16aa497416a421d80b207f410e9083156a15c43a7930908c620fe04f8aa688c70164841821d03fa1db480b916516d22ad42b893092246118c98f8a5a8f2f07b49cb421d80b2420c0fe876d202e45945b49309256e078c10e8797015a029c4718259013e145441f48e380b207f43b6901722ca4adc98481e3043a1e5c07380a7015a2da43e38462912311bca7b47c79b3e26d23cbc05916d2420c940876d106e4c6c05e832908c62284a5d8677268e051424f44638a2e213c48e421d80b2420c3a781fd043a02b405380e7263a01a431a8b5508c61f1c58c843288c7016484181fd043a029c07380ad263a01a41a28796843b016484185f9261220dc05e82cc84170bf41738df480b323bc47185df11220874231868904161da402c8aaf0c5e03bc98f85fd20da0ca4a4c8a2c91df224410e84630d12082c02c8d9f256a087423186890ed2082c02c862f26363ec419448e38c56224610e80591122051c98f92b526352246231821d0416324a3aacd89184a093470946ef9342137447245159fe60c92231c20b00b208741a29084859b0a2c1a9827c84170874105876908c618b4315859721e60b3432182cb0bf2438c80b80590a2a02bc98686c7269a1a865ad92848a2b03bc4f3828a88670d741444339888a48ac7ca420b88c6016410e8433161e18ac5b4820b0a2a2d9489a843300b22c3c10e85fd08c618ac5b4913f041614545b29131125e015c8c0911d26e623bc37780ad20ce1e5c8b4827f12e2045419c84c51cb6132c35046ef8866460423185fd223a4f8a28ac575064e32440a383b088ff31dc11f8e028867224402c821d0866118c28a87972a1e1d5487a855d225202bc9b988e321d223bc19c9469247631e423f8c7d0dde26f2477c0591241238e10e84630a2a10cc3cb91db11220164a87875521ea15745aa9129015e02b434d827f2286453400a82d724d2248419c9469247631e423f88ee8f2f029c0568ff307121e5c5ca489188c618aa28ac463043a10cc471835385160d4c14844bb9ca60a2a231c21d0712177c23185fd11221da454d862e88c72244231821d0712177c54d84bb0506450c05380ad1fe6179434880590a2a0c9a231c21d0712177c448846315371da43118f8488c712ec0578891043a0c4c14280590bca177c2f38d630a7e0b2c9ba8463134a2482231c04d2256118c49ec8d912fd224625d82832286087405380ad1fe617942ef869100b20d1419388911133188c31285771279224610e83890976029c0568ff30bca177c3488059068a0c9c54d879781d2039c025889103d112ee2ef821d071212ec2fe87970ed21b0c9f0862e8f2f016425d8b0f01de0814026931b0bca08742ef86910bce0d143cb832716ca1604898827122d60a048e880332a0912ee10e84bb1566177c44c85e50d2253543cd4ab38bca177c34883890c461894361931b22d615dc193489980b2179410e85df0d2212ec98d8327155e37bc2e647d784823d422e6cd691e8912ee2f2821d0bbe1a441c4843309764f8432584aa897712ec10e84330626440c2f280ef0ed2016410e9243050e4bb41af82cb21e61caa25dc0ef00b2439c10e84330ed20c542f285e707122c2c6b1862f0596190c91b837f0e4a433c8044463a69a329a219c0590689082e189831514b5016610e820b0676118c05680a700b23fcc25d913f0b9a10cc3158b6904aa0ca2219c8a1015a029c7f985df25a61a4419492b3042e08548ed916b282645a421984c5152a1f5c32745cd914244fc88585cd0c56164c14490e505962bf225dc21d04160cec44c84bb04aa520a25dc21d04160cec44c84630976) (ReplayFast.packedGroup 6 0x1ae44928238925307e488846b9a4ba1ae403a492593160cc619888528e4b0ed46ca4331906e030415842e785ce0bf46f94239867a1dcc1898e6f1241078e19882391306169c357807526362c2c5bc925d2486242c15c82c7064e2ad40f180c107f220dc429843c87d3260c03a931b1216156c2d1857716ae0ae2198c23900ea03444858eb11baa33c4757802706623adc81183e707d22f8c75643318472242c4c1855b266a4adc3bc423993060cc41958d6900ea49740688725248a00d494a8a0124da523411c83ff906e0ffc43e8b5a8e4b01d498d8331065622ec15c9499289910f65d68d46866301d492e8b7916164c6c35c833124ba10f401a8397252a01cc29d8517068a0cf43598c791b3d10f603a8b7924ba2c641a286c50d7e22ec6c4843d09262652198d0e7066112ee17b8ee68663347c03a8b7926360cc425d832b0e4a52347cb924d05711c9619585610cbe1bec4a582b9216e295225dc07526362c2c5bc84bb24ba1ae68678725135512ee68f833109760af427e83c117fd13f635c8de489771afc38a84ba86630cc457888ba866313f419580752636347c4c188bb293236245ee9453092a121c249833112da24a4553840b11e70bd46a344fd80ea4c6c5858b791a3e2c64359833d09fa490c92e8a07156a0ca227ec07516320cf468f86bf0d8a1acc98d8b0b16f2173c4c188bb24ba0134a4c8d89087a0ca424a848709262ae4a438a230bda1d040f581f9099226b449284fd179e23ca55cc8bb157236343a6905d2a31362629892c50c0a521a6b1cba5266d347e1a28d691631340e93b8286999b0a542944ccb8e5648ca659d38515992ad60198ab50d35326e8a9896c9927042c4d547d78fae380a3d7c1630f5d31f61fb83f5246a07440ef865298f30d4c16b4c3b8b92171486a4c2586a62fea5ffcddf17d3351c5d9c3011dcd2e5608e927a8d7335341808ef88d5b1ae43564b739b7252925a7cb0b24520fea5a5c5e9209125a60178968925b2c14a33492b925a24aa59cc76320912cce3b1871e96630e249db4b23a362249a1c8c3912469276e6aa82da929309cc4ed491b9236252258cceab1d620f0475a4b0f9d623ad41dd8eac960b14f429c85a295df490c5009172959b0b6c8cc835a92d3009c0158cc4928f05b4047443d9f4210f4461492782be05e457e491b923649244a349238e8e245e3a0864f1395040629f81008387249c49589230386245a198c925066225a255fc56308e643da55dc4950a052ad60fc8674887b4b1c418848708792ace35586b710fe4cda553cdd91bc2112468a4a4783a606ca510c9cb07f5279e85b82aa93c71b64976492d8b16162449647fb8922265a2b7cddb1b6e15bc3fd49e19bb20c0476a49db8436150a4e8c69122e526f62a08b388c6f18dc855498380b201d24b0cd4d1bca0ba4751408181ea3ff404046ad8d5a21fca1f493d839e06ca497c76915991bd61ba86f4923b17dc997490b84b20772477c3372141238e3118bfe91bb16f4523469d8eba1a7245fc539117d187e200861e91b3192c57746df8c021b7a13dc0c504f522760a1915691231d9ca5b488b8812450221dc4b108c214e41f180170a7610ea420c20329e520fe1808b328a17142c90047af83da1eba3bfc0130efd0f2e20583ca8f8f0e244204519887e242a1b8c3710a310ad615a90f88a2f34fc6ea83011d710abe157892089eb0bec17e8d6e89773aa46ea82fb1a7d12ae06781e8890700641b2c17112c10b2e6a18dd905d23a7215eced51bb20c046a1421d9d3a0bac6ec41738c8630ea02cc21d00b205cc9c9911d0ae21d3c94085e717fa4c240fe82bd144220fa15ec05903fa08740798173223a4c249c985710ee2179c891876d202e02fc865931f0bf24a045b48bfd09e213d488782bd0a2e0b2c2cb830d257606fa165c05902e64e4c2f38b69043a4c7c98481fd223a15c48918771057a4a0427a910f01e64bac3b69017017e432c278849f1aba06fa15ec3270d8e296a10ec05902e644743a792810eda179c80b8b6909e207f491b821d014e039c15e8a212a3a127a15ec05902e644743a79393043a07f494084f5014e15c4273877125d64ad492e817b0c69087602c81730bce4c240fe876d11ba12ea0b9c05903fa08749e0862b0e9e17ec55781731b4e28b20b9c059043a18ac2f293c10bf217ec2fe8fcb25021db415e80af015a029c16589d100d24dd40b942cb80b2087431582bd050a02bc9e085fd246e2abc2fd930903fa448c165851706ca2f7449e42cb80b24c240fe821d278217ec891862b0bca1db415e8285287217f407380a7015a02bc91b8aaf24a21f1c16588bb12ba24f215ec059043a07f43b682bd0906145c445448380b220dc05e862b0bca1db44c18c9b28710af602c821d0c564f042fc8837017a011c2fe9237155e17942fd8fcb24a24c240fe876d1d8e433c15e84972872120c28b82b928e1120e98d80d106520b2c95d864325da0dfc0be88bb14b2295c4ae855712660004231c12319990af602c81fd043a4f0441b80471d8e18ac98d85e50eda50e415e8abf09050af602c81fd27823b1c315931b155e17f47e592510eda0c9c4279470843b0164940821d092e16443578597057a118c7b980ef095602bca09850088c70af402c8aaf043a165c3578591092e1674940925d08c6025c0578fc70a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2740638018942f082459083c3142d2fbe68380df01c22fba629ccf31d7a036c6294e178eca3d4a529c08b14a52f3e3238bce985330a470b8c2698530ed41e18c289c2b04243a64e13952202741d7801302f536e624a83ac98eb36e47a38c749c13016445a4dfb84b637ea6fed36d209912f624484bc9bf708b44904d2388da348a6fac49b1b1a123a372c3a709350d7e1af86e4832705240c94df380b20aba6f8c48726f922ae02c88aa9bb7146c45a4b2381262c8a0c9c0cb032536e679f946518e50e8e2d983a2811b02341f14db78e7e160a6d3c6630cd6150a6cfc0b1015245ca6cac743016510d632284349a4718f4a114c219a460bdc1708c209a4731bc16e8c369a3f3bfc6fe82eb1e85329e13b8542993708f41248c2c98bf328427f4c5b824e47da62bc00d0761306e9d29436981b3dfc1004beb97d6002c62d46e58b921b925f6c1fd22112a7e6f78a9e966f043416a4b1b966e3c12577c57527b525767be895d15de3b124e4c9c91635090e1fd80cb229908de6ef8c5904863ac2116c23718be08b460d451b97da146c7584bdd8dd2150a54fcc9107562a7c2be8326979f46742a14baf8aee30325d6c55b21e91a5616d88310d292e5699090c896b70bf47984b4f9ebe382418082eb1ada3fac7834b379eaa0bac7014b1b8d6a1aa4288863d294518762f9861c961f0b846e94b0d9c2a37ea577c2f71bad2ad608682d692bb3df4754493f88de50821fac9cb07e924f678b8f11076e3c82499c46f24fd05d60ba89b491eb0bf49bf48eb9a46315a228c52308a21402204c8b50812264a46fc87f28cd1f3e3e790ba91b73e441758f1086ab0c541aa81e882eb005c0ba81e8915f4e4445746b991be26822e6c7070df62cc2219d337061b1dbc43f407183ae24f2036c07500b201c41c582b100e201b495a804d16422c6c1dd83b5164e4adc104418ba13e01c603692b5009201d40188a2f00da062c95b8031140224fc036807501d201c40c592b50c6a01b495a8c1d24ba44ac29d86b3067a10cc6cf422b8ed634e4293418b80e201b403a80e901ce01641158495092e062c0d886c70d76453c036803114024ad40249453092e0134186418b80da4ad40388049009a00c450088eb00e201d4036822b065603a495a86350ed6149c0ce84cb092e057402680311402025c02d85cd12ba24cc0c588da8b9b2c34036422b80e201b403a92b5009a00c450085cd0d721b1c02c8921156a08aa475d45305723d1235cc06d256a01342e680311402257449045cd80e201b495a8049009a00c450088bb0d8e514c15c877883872b4c24f407180ea01642d3806d256a013407480311402016c35c85cd22fe0d1447a88eb1a72124429387370e722bbc038884f038523ae0368031140201d402c85a7183a4ad4024804d00b653e44d3884f0e8e37c4038885311d517361a2806d256a01d402c85a7009a173235cc06d161e4a0c35c4b0f80ea01b402c85a7161b4ad402688ba88670b5c44a843295e306940cd81e895730e240869218954f14dc88c41e383c6345248dc5d3021b043459b48eb994e246a228d41305b50ce67c988eb08a20ce2503c6fb1082227a0bac32902ea2fea4f7cd43088235224c1cfe30c8624ae088810d29d20b4a35cc3450471145e4f7892a87d3170c1f1433185f60ba474d4073a6222e52036c073066201b4049828a80db01b403a8b0b006a491403991d924ba4a446e8845b24da14e457883de8663439c036ca07040a1ae419883e900e616fc1988d690656260c503820500da145c97847838ec61b22198c331140e081435cc07313060ac491a8b5a86630cc44c1807300ea2eb4978406d80da2ae43c14331940e08147a28345067a1afc03a8b0b263629641c482050662295c35c8a5586024c52503c331140e01d498d8b0b16421ae421e4a07866201d498d8eb1068a2c2c1988ddf16421afc77386b916290cc65038331248a260c55380751616281c198803500e6260c5ad8b0d0ac617d41588399264642dc9ea4a07866200d492292b7140e01d45bc8b0b161e2d3c52a940f1ad21d1c39c94e4969f07f49274b0f8662491495b8a07161d29564c188528a2f503c302889f29190cc60398983066201d49218b050a2e08141f08fd11569145e198807516f22c2c98d86b91306169c35d8a07047308e428b4331930629541028aa714aa0cc403a4a5580ea2d3c7e88a54969f01d498d8a0713062ebc6b488bb0a6237bc24a8b4f1ad12ebe503891e975b156c8349335281d2d6e805828a969f2f74a298c9a9633375469f82e91d312bc65a783e29573081491a88428b87170c890440b9276102c49c4ab5856248d44294aa7a46a0ac2503c073068a0cf41c4807514aa20dc503931894ab260c4db4a078b86171c64149ad86b60a424c5ce25127525b635f8925967a4cda1ffc2d10ee508e65d78d1505ee35420f1c2ff1bd101ce4c181e3040a01cc03a890b16f22c2c98d86b90b4e1aec49286a080e7078c102898304720cac6b4896d006a4a540398a0100ea4974a46804711ea03441ff496d80ea2de4585931b0d7208e40f1820514b2262c17a93148663260c198424b849608f471a423992da262c11c8035252a49741cb887d0a7631e43b9498b83c608144c18925924a4d524b6d0e70473078c1028f45068a1afc4c181e3040a01d45bc8b0b2636) (ReplayFast.packedGroup 6 0x3efa6ddc49f25de0d0263ec0c104a601ac0348bd5068209c44da44838e821814143848307ee31f41b28ea29b4317842f487032091361e998868b028a109c8b4931b091d36162f48ff90d363c1a67fd30327ed32ee7e8948711224b4a264c4c902ee13ea657c1e50e8a2de485e8097050a29048878b32994733241a04c9f8e3228645154c99975617842f48a2b0af9325e10292372416027a647c04d09461284037848b090e00cc42a847b121f1c1c4874bf3891a1282515c7010e1a2f9c41892c494433b6c9da8c62930f37bc242c25f068910ce21986c7090a03bc219855b14423dcc98f88a70b3e4bcca3385750ae621543d5916911ce15f63b3927e88671214077828517be30cc21986bf05fa2f0a219c48501de0a0c516828517be02bc7b9857d25c63db40fe84a30942122c243843319fe11ec4c38d2e8afb12140778283145a226c2f08a2b1ee64c7c8ed81fd0ece3db4511927f0afa3612515cf47068928960c984a09193226c96a48a9a2c209bc8c84485890a1b1c242855b1152229c2cf92f30aea15cc4648f6128cd288612a88f6890b22a41408ff7145a226c2428f3f108512164548281145a226c7fb884311520a04516889b1fee0cac12f809f04064b5496b831b1ec2121432a876f21362f0a478cc9919460edc64748d79fbe522232ac6551e1522a645486c711ae406c45448d79152235c36391490ece156c2cf92f30a7e15d42b98c811192405442a87490a4e1b640e88a2111e239cc4dcc4011325232610488c9076a0f0c51248d791521b1c45489e90ab6167c2ba8c8107d6232480a82fd1371232610488c9145522a619588a917e63fdc516884311ae3cfc242ca2d073a3c2c64b8491136619f42424c979e1619c445b8659178732bc50fcc9707820f0c65d48d79fee22a45f98a2d10860e74195914911ae0cec24b84950d3e14d44d99311027a327a46bcbf311523fdc421809f0ece17842f48a2d06822cc450f825e890b3c2c4d9813f090a20e4417879d110248945e18dbb11ad32ae1a085e10bd20e2434885cd1f29226e898889a97e722a45168bf313f612548004bf39c8a27ee84980c9019a0eb2454c8a90d7e361c5ef48a991523fdc4fd88428cab19544e049fb9fee027c5ef8a2d1866097c17e82e31fb623a496b876f288a27ec460cf2907823c52454ce6d05063fdc4f490db17e6400446088a901b240146554d8793d232bc17e8c32981f361c6d083c5181d39b68988a2d1137226c6f785371cd941265988340a0471d9c1c589e710aa314e0e8852697df2fbc6294c2d846608a4616502195fa31f280dc8a728cd120e57e809309051196232864ea02b156c804c6fb0e0e1d227ffcebd1dce0bf46ef4ec19d822bf27fec77313ba487447e4ff1934a0c4c52142a3974e24241518cb89fd71cec12f4a4394862dca7e9d05506713f1e88382a49f7709341208c309c6b50bc76384fe9c5b226c5b24e1d8bc217a42508e351c5a38727ced00b050d3c361768f0c9a1f3b8468780d919513e5642a8e1c9f27005c51c4f91849a090461349c19382234a342c68504f93e260fd81b98372430404744439d9a3b542218ece93b7148c4ed4f85a01640527bfd13102be10ba7bed39f088a4e9a216c6bf093e46f42164f79867226527afc213053e33aa7aad00106893d1e474825e9e7f097c19d92d4848f3764768824718a9316e0948c5a9ca3068c7284f3d81523cbe05880188d2b173434a4f2d93d22ffa793cfcf11e93c5e1898ba685cb0b941988dd2930f00dc986869b020e0d8a474c34511d2128a255c0ad22d205dc08784fb067212aa474c5e10bd20d042508fdb0d22085c9988da7084e3c1a255c98706de23a218cca81063212aa44dd1311bde226c9d482a49e0f4cc483a864e9e0b3874380864f2662272ca374a87950e257a778c4f724952cf659e94c906813b1e0ec81d103653b1610182c49d6b436c6ef8ee3048e3162756cde31de2091c62e413195ce04c47f98109065130de1e28c369d530c5418b836103e207a264bcc97078e3e7269bcd3705b53a8e0639402809f013c1fd4e9ba87604a48e14e9991ca3a3e1b789849d0b272c1d34caf9f763e441e28cae9ce723d447d82e69cdf0fec0638a389cd31ce4a2a461d933a255430e899a9cbf1cdc90843a7874e1a3a2bdc841266110b62b08f6715a6190495e93310bc215ec2e642e785ce10b2722c4950689068e0d1819903d11326380885509f6502c2644d858e022154418860a95cf003c5734d379082182a662c57310a91a565f3869484db3614662826d1a6d14862b685209c7f41d438f4e3ba4263fac32592389c3b17a470e44cd933613344cc436183d20d8455a4435890e10d270ec71f0e82406a70dc9130aae15347ce49af935e38fc70d8e22935f391471d8e1c90e721cc4d74e5d82de130a729c6d91211392e39f874717cd082e105947a9c7f11342208e3e95bb2b7459bc2d32652242256ec36915ba07649948b36921f198c37d883126610b9e173890e8417082c72282e31e4d38d639f87470e962f9a495c92b05a93486418854299bf384468d818319bd23d657088f51c720bfc6904cff89fe12b46974cd984060b140d3819d1502241e0d3819d120d01fe03f8cd91f120efc7ce4ca79d5231c406c8cfe979f191c6538bce9c4b11d49564d07a0ea1c72679ca0f03d2)) (q (ReplayFast.packedGroup 6 0x1edc41291b106024c542a4826c85cf10cc12982e700620a0c7e38bd50a690b9e21982532416062c150828704de15e48a885bb067614d416882e7115e3f3c01994a68c3b296417e8a568b77094c29a83410b063f847ee82ab0e8e4acc4de82d68b0751a427989bd093e0b5c7b345799a5e25fa2a4c3c10e4914d60088f868907373424f44399c36244c71185491c3d10b6905861c87bb0c5c1ab82da85b33a8c1fd418b854210b42dd9337085a120c1508433246e46042bc92c70872062c24a849307b9062e91b9181031615e46e592c7087242243a0874705b214d40748ca28a6b3f44585935d09450b668c0818b00d60b62241c42d0b760a8499b8482896f1a3c6a38edf08923b2a241c433009a01bc0198011085a48dc3048579258e10e4150818b044e26f424188c30d1e3cb424888c7081e275a241c09f06760b54a2e442d8542120c2168432890714d4219804d054212dc2c18495258a14dc24146e58d1e0b9c14086e5140a38e46e78ce31b8238cc5b882950f9d160e21984b70a6a013415092e3258e0ebc1d8849323020f7603b8503067226dc1ee850313b912de21985350542160c25b88db25c62e6246dc1fd1946062a25bc433054214d42c1848d090e122c25b84a28dcb236c70c44b78866062c035804d25c60ebc8c0948706821dbc16c838905b611ec25b84fe8cff19fc09e8fe68d2b378c5028ece8d1f3b2c340ca051bbd14d6219804d00de00cc008818b05424b8c4de83b10a6a1afc19d849505aa0eda29ac433009a0a8497183b10916062c12983af24160f9c6e592c7137a01bc019801120f22ea49168681092214d446184fd1222276229ac227068222dc32a83890a6a118c19c88eb13b636942958d9a8d0327a43b7834107120ca4a8388f48cbb05dca0a463984e23f1a30ecf8528e9160e97192c489933d8c5028e0e89074b8c95c8a1c885b013497189bd1ac60ec4249922c876f27a43b942a18542132421686bf14b2295c1db857d0e32160a1dbc433031610b426482a1076e296435f8a5705d60cec034874f0e821ce43a3848310a6187449e82850e320de482a9213263611ec6fa461d94ae160e17e897e8907062c19d86bf00d201ac12985e90e721d1c8c080c30c0a0fdc6c28483050a029c0748d0b1cd24c742588f04890717a4241871906f2208c168921d1f25120e3048482885b132415084330316094c1db8739068238740fe842d117513261508433031601a403583b70e9e1d1c02d85cf065615e491b8439258e372c8c085830d7e0cec24a84931b0a132419c897313ae40744ea4583831648dc304843904a6325c1a08cc903d607f44db861c885b1d1c63e809e876f0a842f48433076e1acc35f818b04a601ac034842d197636e42c18e6d229218e45bc442d876e10cc0c582a100d6094c35f86b30bd210b42c18e6d03ca2de485e8639812e3614520442d876e1afc1508caf0866062c129919900d201ac35f86b30ec617842f48c8314563d8428886d90dae10b42498d891d8212ae9698286885b126c3728435091a214c21680af01d2039c5178c2b09562b82216cb0b25da50ec31c8f78876f0a84219818b04a601a41db81fd085a15f466a87190e26127c50c868f16f24cc40a29168885b0a841db8c9908650ede1508433031601a412984a309420edc3478d86876f0a845d5843309421234243848b0946062c034806b0bc217a45158f61121e11ec74d82d986821a6c95942a18866016c195818b1752089c12982d9076e10b434b833b0d7e125424b8439229222ec52c8a57260a01dc15089b30d3e04fc34082eb26224882150ca591c3625a410087bd10b2295c39c87470bd21b9c8d890b7216a18cc150865d0e323f4c41144398af24b12216c3b705b210cc0c585e10bd210e434a88bb013e49f42164695886617a42f082d9076e10e439c818b04a622ec04f90b712c6062c3a0873904a622cc6dd44398316094c0268579257e325c03783b1258e00cc24889951186190ca5643b785b210cc0c5825313d20edc19d86bf0872296452b830105fa0bac98a897f127a00cc1be869a88731d1c2f4804d0af201bc963801100663c1c168837911e90ede3a38ba90bd2128c25083b71176296404f90b724fa109c0a28a571b9a00640198a54876f1d3c0268c97121e01bc6ef8ee700662c5216cc4330316094c2f085e900b60cac1db8695278e0cec35f8495092e0b64736838b070e4ba44d9869f0a6a055c3ca87e526a6261216ccba9009a27ec962907900de14fca238c9f002200cc16c8439067222dc5b94695876e1d9c219818b04a6368434a8caa94331d9c2f085e91f2a1cfc72591668d2b1d9c5d485e10bd2013483c8c9f14322e6c4f186fb0d292e6e629945a876f10cc0c582530bc217a44f48c8f278e0cec35f8cb91cda08245e283b7173532e63b189e91752013483c806f002200cc65c8c9f13c60de4168945c93c7278c38f4c9f8bc217a464f4cb9809a17a42f093c7071644b4a2d919b14563d842498ec71ff9323e0c582531752178425184a1191e1a3c998868b084e05142478dcd0032078401988551b4e11ea647cba9009a323c83c873d1b42286234acc470d29258e140871918a60a92150c6070e8217a438f82870a4a0a84137896319723c1a736d46f0a2110b621683409c3b128c250814b15a63d9c5088e1d06f2) (q (ReplayFast.packedGroup 6 0x53267fc461073133e600693d699c70c4c495480fa07a12444074cbb8e8209fc8a249bb868208544dd4cb980b2214a1afc6c306be0b6a65bc56d041932bea4984fa960b1aec33148ff812e23fa496c5a7160a156c834892d278e215262fd1db1fd5310639c87410e3930b66168c409843399c9bd4bdb8db22d863b3871c968b42dc86a4b1b90620ec2355c5671a0d198e61c92ac848f317c12346058d6e1aac43f889f0cc6181437d894a91fb1d140ed84c511fa2d845a282e117b52a1e3898a8695530fac5548b1b05ee308416e8c7387863c5258dcfa718e60bac1da8f0095532aa458d4caba6ca1d22654c5890d4528ce51990309947527413145518aa2388264fc60b0a21326e35d85a6813714dc04d4c99a0ea2cca636d3ff091d17664fd8f7e8a9f153c2ec90332051319e64c8c6d0782319a64cc3c707863c4a639cf3718e5325e133943704bd2af655e947e992b13447704c8f83160a2a63ed271276511fe647847f077e31f2647ce411f860bac7924c7d9e3238a41758faa82eb0e240ba427784ee0a22635c1ab01f130f635c8a5794ae266a613c71d1b6e341a449d4e71126309c1148c3c98bf3e4464a42e385c634f2600c20f2415243e600890f18c523164ca951b13350cc66a083311bad21e67ed864e85330a6443c88c498bb0f7c2614c5390fe3482618c44d08823bba615d133265a0a9a336c5610cd92a2e45a8a8b133930a643f8d3697ef317c1bf47d79e860bac77f447f986232dc1758c6a849736646ef4237846e326c23f4245848a092c3eb42459dc6377c1228eb097b3179c5ec44dd89ba234a5ecc715031d2f164df93c70f0126a66ef8ebd05f6351a1b2c01706ca09f2047d06d1f39022e13e808f011626a25cdd4bd1199136e26d899a92d335ec7868f7a85ff049c17f44339a1e25a42194b5b93e63cd25a5cee9088e3bd23cdd3c70f352cde2f08cea95671c4c6b1465585921952331cab325bd15ee33186fb0e0e15ea570cfa319520efc7db4a878bc21c345a542a983b60aa2004c53d001109ae11a826a87d730a41f54a59a4620bc24edc94d19fd24fe35d8e24820f041c49f44ef82de13ba459c767116527664ed84cb13b10e9e30283a6925302bc4944a57a0324fea52ac53f1f91001e1c380068fff0e243ff4a2f81ce3982515c037145d0aa60e682a8943b103c8434a198112527a285c3830a15278e3b18f9893b70e3490149d9871a48aa266c4cd1329275e178869b1d850646573816b032126ce0948127003125a607080df17ed1a3616a82d30222430a289c20f192113d629f868d26410bfe10182c50a250bce875944a85e30bfc4b482f117b2346a178c2f305e234a217fcb0d09ea382c17f8d1892ff25fc99982f305ee383a4bfd33316b6380a4b9d1df06d125b67e786a092d30bd417782f71b01258e204899c92274cf447248cb91a6229426b88ca9223158c474d0571de1236e6bd8e1106023dea04ac16b0129194e1c4831710fd0ffe3e583f70c0a0ec20c7c18f061a062c2b188e8831f062c0c7830d07fe194c46d490f8602307a46dc18b0ac64d3c2f589e90b7a243a329c8430676158c9719291072e1b1c95243ff8716062c0c7830d0ac64c5c9a790b8831f0c340c585630726125c0c58563072e004446d818f06f20c344f4865317fe210c19d83fe8ca7062c2b1839700220c342f093c70726236c38183790ec60a040c791310f02194c22d8f0705a20cec9aa490f9642320a2dcc5b906fd236e186818b0ac6236c474c4970725236e0c788228f9f0a7c8a647258676097c14f8990861b0c342d3818b061a063c2b18255183a0e5c1c988a70b3e4bcc00794670a7e15d42b9846b0e4a1f3c4f18767104727a447a47cf8e1e3682392d2f30ac6533481189a6861b0c341a246559fb20062186c30d0caa062a186c579031e094c1a08313061a124413381be861b0d0418d8203058a062c2b188e9061a17aa32ad0e704bd194e7e78bfe8c3b3b9c1808dde8b071d9c83a88b28af3452c0c5443398ba036c67c42a199ce062a136c21123ed070e62c8ed7077e3b8a0c7c813031710cc4858157886601b4150896d0866055c136825303160a842bc828516f22c2c30e818f06ee46049ec81c306761b1459b945c83870d04a34858328f21b9408a81c2831f18740ab8579050a4c6c5bc8281086601ac136825303160a841bf88bb14b2295c329833b0d66517482a88d9091e320c0c78497060226dc98a4653a6362c2c5bc8341013e4f4c56a836b062e49b416d88370edd18760ab8579050a4c6c219806900d6094c0c5861d217a06bc05e8fd50caa1b9436286b324fe194a372d47d0681195609386768ca74a5c76c461d82ae15e41428b0b050210cc0358253044e062c150837f00ee1a6c1a3836b087e1cd43a08933281e3e7c42986e48b7747241b3873f150d063e0c7849a82af09b40c582a102ae0cec45d865514ad15e60c5861d12fd055e136843303160a8402d832b1176296452b869f13820c0432a82eb0cb6055c45b879509261f9490389b28a93486c21cc1a1032e18d2173c65307f909b6219825305ce0a045ea82a5008e486c0e881d9050a062c150826d06ee06d421c833b0a6a0b44411443984a614d42c1834084db0a84173837f068e10cc129828117aa0a94023921b018a0a1421c82270316296452b89690402) (ReplayFast.packedGroup 6 0x281455b419380da095c0c9847f1fa219742ca859b0ed61abc5bc8bd500b20a2c43f8c9f11bd197623f819300b2229c02c828b050e156c2f587190af911fe053806d0cee11fc0fe80e7032602bc144865d0f16149c39a873d28a20dfa3c5c65d08fe064c144930101ce07f408684cb0cba11fc0c9806d05120db4057825904ae2ae404b8bd500d601641bf8ca11006514471385011aaa07a424b9487026e3fd47f48479112e26c232ec06d01ce01a40fe8097256e3d0423f81930512096412b8ab90b7615f43c58717256e01b412c8a3114c6265223fc0e7012e07f4036806900d6016460e855b1e8202bc23f85e10ece16ec2be91ab0e0201dc47f810d0dd21d249e38f0688ff156c0fe805928ce4b8c95c88a70cba1dac4ac419388fe0a0c0fe806d04b2095c043847f01ce005c034806b032614dc29e853f0b2a2eec4f383b3021a414413e827f21a2449c178419383fa01b412c8257010e11fc0738ab9002e01a402c819307164664a2d83b3021a043c3a387390e821714a8e927f264e193c4a985431fd2127c8ff84f30d7209fc586419388fe01b40438017015e09fc95b889d032628bc9c2489d812e1cf4520893300ed064e036847f01ce01a40fe8087002e025c95b8f4104fe02bc12c825700d601641d9810d1646064c2cf855d05e1064e0fe859b0ed627240c9865d12b111fe0368087002e07f412b8fd1161642645bc889d08fe16543b586af05220d54659489d96f207f484c8fd1002e01642ad828111c64bb45468573113a4b8a546c5c10502477c1b2489d90aa15f223fc0590b4e021c12c8257002e229c0fe909904fa22747e88c3905223fa4546899f06f20ddc893847f092211e44d88b4f0c2a27c499f8978951b01642d381fd256e229c80c8a8c810f01ac9368677010e20da546c25904ae2c4c3bc8be30aea372c9058c8914452a1676a8a051bd1295639c94fa944b143ca7f49bb8ab633ac9e4498d88822a1248cc2db062e2422241c48300dd01562468054809f4b54027822491b30e2c15747ab84a6482a392c5e70315033e02380ce8d8b1d5c4d04655892e0d0a150ce65171a3a2a0bcc2a10d8e03bc0bc86c5032a07e4392931f14461952392c0ef05421b140fc833b176e4f7462f46c5854205e436280770926097c1338a2c8d8b05e4355c47300ed0a8615080ee8b7707f466a45b989a230f2150c1790b7616e402c82a08b7305e4057930d0b7216ec01b869b04aa0a2459185b500ee4c7c1a083290e6e289c49989188b7734642dd4655a04e097a2ddc1790b7200dc057869b04be0a242dd825f23b60d049669377124e521c6f789ba8b7701dc01b869b23b607f48ae893319aa37bc39a83671a5e32122dcc17903560a1498681050b6a138c1a085bb04aa16e41948f9f21d916ee0d584e300ee11cc5e18c3305d60a8e6338c691e420f14788417985461b1c0bc44c98aea269a0bcc17901dd064e3b38d0682f316ec26482a300b2229c894819304aa02bc056818b05120d048ed86552416284c0bc8a252391195602c85bb032619520bcd0d102f213fa2ddc2a3225207f41518059114e064c12a80ad03160a241a091db01e641cc05f85bb1425195642988f489930a8c0c980592252062c14480ad015e229c12a931f0caa0d0426484a3094211ec7b384870f564722264c723044e01646978a13284a300442984c88cab476c05681fd211a49fc0798a130e6a02fc1b3865506810d56145805906a609d41378e4f0c162b320c9c0ef0546016436386ab04aa09fc5ea80a7015a089c1a08ff306aa128c250843f0d263d9c0c983791f7e11ec388809f136e1a3a0c9c05906823d9c057837f0ede16e49e983dd032632aa1aac0590d8e0d0412a827f17aa02bc0fe915d06aa0dfc3b3857d19aa1c1424f87490d264d943884355a2ba07f405380ad1fe609fc12a93d315aa45a4936936b06aa3d9c64b46aba2520a8a2dcc27f015e0d041bf93d315aa45a223fc5b908fe19363ac89a08b7326544be88e512ce26344cf447f80b22672230c7631882394c723431b9d222672151c0ef015e0c6c12f82a300b211843b1847f0b72062c1448e470d561b5410986d9142516e668c872308d632ba23fc7630676476c12f81fd211a34849e2853d1a321b649ce446184be4c7c8ed917506823f6c10a820f042e43448b48a9521b201642be876708c2062c355431b84be0a8c142827f06f20c6c7ed93eb0ad63c5c2a0853b228a182452a908e863709fc12f831b067623246fb431b84be4c7c8ed82a30682085418d916921b2097c107857d0e22027c5b942a384be11fc7ed864d062645d42dc86c505461c945d38c0311ea28b402c88531ba249c4685472584be016406082130e4a0a240c589bd15191c9612f821106261c9413789088547476c0fe8497211a149c15185010dc64f122dcc47f04be0c4c46c864d23b601647ed86c51906210469085b91806264400a8adf2652342c63e942b08d628b22dcc37f014e09fc02c91310c0651d4a4885b909a2214c4ee446188c233fc8f08539273911fe68c88af17ee0dfc8ed827f04be32841b58215042e1cd48b486e1152a159ca39845b0a0249fc23f4bf7a3b609fc12f834106fe1b14650836b19764b545fb81fd12b3125c4ac4bf797ee11fe268847e9a4307f48468c5e9a330164557818a9a1f158c0c5405580aa)))) (q (q (ReplayFast.packedGroup 6 0x168c2774309828e30e418485a3127e492a184c1470612168e27b8662861345240a380a9016215742cf8c39024e0df418482590b4624fc4148a0b036d168e0e88cc6861345240a389e9225215742cf85750aee15cc6cf83090b433fa4571430986fa051c177855d0b3e15cc2bb8d9f01624e0c45382890a6a48345098fe306f50bbe093814706fa45242f485e105de1c4c38386fb09de27a40d887250b424f2497987490ae61e042e681f103a60e1c1628b5f036e24345908b4306121a7a2d0c65f12a513be05780091fba2ec2177c2ef015e0ff600480ee85df051c1be914913d206c4392897e83630ff48a54127828e0df48a488e9024e02bc0d885e90e4a0a0c90b89e911ee0a9c4218ebd1d620bbc6ef41b1828e326c093837d0e4606b405781472292208a093c37d024e156c1484127828e0df40d884f71de23f747f08129024e13bc0048e9b002652542d0906b193113be0d8837d11d2051c8a484ef0cce4e1c39289e912fd13be0a385a68363051c2d3892d028e45243b185870bc24f1c27785a3036227a446c86e90dae287246cc8d9164113be00493e706fa161c2f093c7028e13bc49681b1143b0df48a49331151e43842ba885509363f84247492d86fa24440dd8147125a161a488c1db148d23a687f91290abe23a23e3c7090dfa18f45ee43fd983a2442110c0b10731087e1c492ab043e37ea0a3c5e70eca01641be9149145e0ff45378147044e16747a9936d0b3252ec88e84f721d20e4c32092a3096d051e0a384f71439051e0a387c71449051e02c83fd239e179c1be8577219245340a3801304421c8ca7e94db19b21b548d942218bce15742d2907504424932512c37d1bf63e6c5aa92ad0bce0df450cd37329b50ff62f3837d052228bc50c84f721fe17f43b2837d012e29041fe8a2521d10ff65178a1909ee43fc04b8a41034e067405485fd0bce0df436c86d51aaa2a340f483fd29362bba546c0cd172d2756463840d13a928662fe85e70eca1c9c1be87230e42492c2ae9075143215d47f283fc945f28bc50e4a658e4606b41484a2f835a179c2c3409b8aba026c2d24a1d86fa1d942f3872126e23d4c391855d21ea1f1c5a88dfa941707640b494948f8f179c1be80cf1f3609641a24221819e0df462085f90bf626fc1a240cf86fa44743a785ff14aa17ec067829100b2069c0ce8221141637ea067c37d188217e42fd89bf14aa13dc2fe85ff00b20a24148928904fa069c0ce837b0c864ab4131825d019e1f1c88b49b180b243d44c4c0751bf50a3e0dd828f15ce09f24bcc5531819256636c8f8092670e4c1ca853718ad0ace45a8955133e0acc4ce492b8abe23da48dc341245e0d1248bc71b11ae1b5436989528887110c6188b4a91ff14d457948fd98da127a471c25d00d9235e7cb871a91732a7c569489d804e4b245bb4897844e01b412748938d7e46f23d8c73d0e8a1c7a36dcea9125519b6389866c8bbb1d942ae86fb0bba188c6238bdc8d6b18241fc815f200d0fae44986a907860ed41f58c3f13a51aa661690708d0f06b468245c38d1247ca072c75b296a071c0724155827a0cb40aa42b3816e17cc1598a1c89f704fc7d6443180b645721ffc20311ad0f2e05c907b07da1e321aac37722a90b3e034806c84f301b407741eb80da03ca0c9c33512410026036806b0796166c1cb8008811707d44cd400987961aec036825903260f2c0f5800917c601ac65c86a1252e2b9c218400980da096412b8193079607ac167800916f2166c2ca806900d60164045885304f22f544718b372986519a13cc28112fd022e357805910a6124c14586c105224c6ca298b791616166c2ca805906aa09e44a9808b0c1622e400c935102121a82045c29104f246645668511011607e41fb42798b8a09e4566400996f2165435486b5287e002443f828a859f0f2c35d82cf03d601b40c9825907fd10c61ec849a87ff016442983ff01d2039c04b86a109c629c443d8bc905d62d0a1ffc05910a625fa1ecc68716fd0b3e07390bc83d70f2c35d81eb00da01a416783d927ee1ff21ecc06d00d60f2c0f582cf0b2a03a4806806900310b3e0f580e9012e030c48d806d018601a40f580e9002e025c7a083cb00d6166c167940f284e3fd42498e0d290e42f41e586c100da01a406180e9002e025c7a0819304b20ffc3a28a410c9e254c1ec87b111f90ffe036806901d201ac0f485c312e10b3e3a3931d122d07ae061806d04ae482c1e5859b0b2a064c034806b16162de407881f903d6005c35d86db139610c49a88493059e0ffc39c874707d24c8c5a9443193961d1c00b80c301e207e4585806d00d201ac24d81450862422448b94151faa13ec7bc46db80da0f2c5bc81eb002e521c44b85410fa61b6c1f1489796f2521c4a985c70fa507ae02d806d04b2064c1e5859503d619da1fbc28b26f24a220f5cf75018603c40fc858500b226dc0f5889f11621a820f5c059018603c40f5828b01260fdc1ce899b20b62672401c209140a21ea3bcceab140a37521e5d2b7032601b412c822700b2200c1e588531e72227470143cb90064adc0c9806d04ae09642c2805b2416030c8c088970ef20e744c480591336267c1e58a6512f12276a128a048ef30fec04f8778912f01b412b82591ed1200e0c9806d04ae09648bd478ba03219767558dd51d663ae42268a0488ff) (ReplayFast.packedGroup 6 0x191c2c18d2f1196339c4b448cb8b26469c7b285b5076a0ec47b548b38c4a149c0e9859d0c46232c39f8a0b11665304312852703a6232c39f8a0b0ab6188c2ef94bb0d221b0c6ad8ec2916717744594a0b8c4a149c0e981cd231a188c88e94bb140f0a04361919506fd232e312852703a646342c9855b0c4621fc23b82db0a864db4465837f0c4a149c0e986230c7a192c45748cb8ab6164c312852703a6188c16d941326da11dc0e8918d06fe34bc458859d00b203e446592ed160e2fba0f8d41303e2419235bd031201e32421eec623223a2f04311862507ba1aeca6043dd9f72277435b8bc11c660bac17b82fd1e3e3d3c7b8810911f60f7416a46b7978218f43618fb91e3e0bac719463f8ac2015c2c083b109160ebc96b86b710fe150c31f864316de182453449d188ea028c03b914912a1268e0ef83252659200e7fa8c6c8ba706b4391428f8c060a3a226c6bb0ce106f639b873f0e8e06f2105c1ad08de4c0c953412da7f2025c80185d3025a21ec1058b2b05d62c42105c20b035604b43a2874f0e7a1d2c1428ac0841704b42269003012e174c105444da0060824241809710f604b41628a770f7e200401b8803131a10fc226929717a125fe5e4844d1781120e113806d1451087e16282030712236497e8dfa825b04b41c48483057204b484f821f16c6286c1e28b8a890704b4036421f825a1d1439e838b11b2087a096c2c5040625fc95589a312fe1aec23a92ab0aba0b14101874b006e096c09684830946452495e49a38012096a4bfd2ab134504b601b812d0a6a00244bf49a3a4c20b124bfc0e901ce341476288e2927311cc8ec432992be0ca40568c9c8bbb15842ee9008926f4e0c2ae864121e507ae06081ea925b1db489248f7926e24e2460c16d1c760d8a44fc9fb2469225e0bc83448fbb31fc1758c648f8f05e413146db8d861b6a30bcbfb05e117d6084945724251396882812486bf17246e5851128260d7c6c14425884a1394938452ba39a21c21f7c20319210efe24a8996809f099c91a804e874339bc2fa42bb912e15dc116426b91ba411a11dc55d25e908a687a8dfa80873c8c1148f2904d6010c11487c6808708a47948f23057608a47948f2304763c54021803504d70f1c637423b845223da021cdf9008639641148f29045e15347918b4d078e31bc922825d113e3cac11d81c123f2357c67e887d020a28aa11dcf2304523ca41e38c6f248a37e4021825d113e3cac75386171cb215b4117854d0f6e1eec3dc88250f8621943ba826b0742163c7418f1d0d2e024c1a090c512bd08a611d822918dd08ee460823b001200cc79183b523423c6a11dcdf91abe08a4637800914f60bd478442299e4631cc9f78ea7008639646fc82290476281478a423b84764adc1df8f1d0abe010c72c8df904523c8c895839719fa003429583e721950efe0218e5918de3c8c070855f1bf208a45a6912b19fa0fbc7958615057e47e211dcf231e360ed478a83bd256e31ba0eac55303aa29da021c7dd00863ca44968f1b077e31bc01a804b280208ea496c7dd00ae08ec0688ea71e46037c0708cfd18de00e403747dd925a3c5211dc7dd18de01b40218f291e4608ec15dc3bb1e3508ee3ee8c6f04a6010c7948ea712fe3cac308804b1bf209042c083b120624b54464829305761f6c3dc823b19fa09fc761497f8fba31bc49690e71e2924b602188f79e520f0479147dd808623dc7944043925a3c542af894b18de339c6af814f00850afe3dd87dd057d24b64a5892d18dd252e12b806c925b0f0c79148f7878e3c8a021c0431e1123a636390fa91b3002403a44b18962057a460d2b71e29227e44f8a7b0f8f1f1c794489fa1ce3c8c00488c09053094c03647c79e460eec1e08f1b280e3c52154c5b5008e0034154819f0c69091e5288247186e39223a4cfbf15a635720f1d4d3158a078a37bc55d0d7611b43e39422837b0b6c4a591d50379088607088ce819f178406780b1015e08840d8812718f646844d140cf8bc202bc110812702ae452406789e91ea117860ab858685df01f42a391b5234508861108a30851f1b548bb422182ae0df411093870cce4062110d1490946055c093837d0ec61a2436486650cbe088436c86d50dfa41d42f0821b05de2b9c47d851501620a3a2f0c6891b3e3f84a2942ef86fa4e749254221824e1d8c34486c90cbe19940ab87270712452416d89cb289228cc6f888b880e3526c038415790521d2411085e70362049c0ab86f7105245242f38749044206c409381570bc217a444f803329663bc417784a2913f055c5e64829a292179c3a482210362049c0ab837d015e471ca1d8ba1150e42fa3c0c853230227a23a4c06d0443179c0d8812702ae17842f48221016202a414182630e92274415c8c7a8e9338b45164221824e179c0d8815704c60882177c763140e2ce2110d1490bce08844f481b1024e055c2f085e906fa0bbc92587490ec62ce437d889f178a2364418884303851d264f484a308ea25fa177d1490bce06c409381570bc213dc8d5870d1f99088605780ee836306c417785870aca11c411046639aca3c0c1748e0089df42dc9c242ef86fa0a441be938722fd051e6209458824f0df409382ef028e13bc2e6c7630b2a166c68345a380122ec2277c37d05de051c9c3914909450c269858d90828f1aec0a3837d0612)) (q (ReplayFast.packedGroup 6 0x43dc0048232849b1c1c37d824900122104873823284930a0c077423f8182279a119c18b11c50886961818a841b30740c541b3982a0f0460440f79ae203d61e08d7c81bb19344ce40d9a43606ca06ad4b304c1024e30a8220800b0fc4049800501ea44a406c8da501de27a2049c0050abe0e5c00683930126365c2ba912e8127001407a8c19077a3692002cda5000a334c60e8db30126366c6d8860f08c6306401a80d923b20eec6cb804d1a72116c92b8dad1b52129c4f240939b6200146698463183200d4552912b0a6e14e483683bb1b2e01346e593f712e24ff429a400588c6306469480351b620014113822f140234c2002cda5000a366c6d88d290a9a10746a8400588c6306401a90e71b6611446d88d2907ae36c46d2860f08c630646948027006a47e41dd8a030f6e1efc3dd8d970a6616cc2d785ad0f8620843c4881f10ca013469d85d701261bac00c80f7000a43dc29b92c5258e11f46d4842309a6107a002c5330a5e10fc22d8da907ca107c21083e708fa135c26784a90826099c05080d501ba34c4002850b0419036622c8c191aa2092466980d9046636cc3068d29047e0afc99542498492363c89482330c55092622c8c1907863692119cd5108ee089c22c8c19046609341248d311b6235bc2bb88e888ef11dc6698c1d07e30fc46c7447788ee116460c8d5101b222aa23bc4591832013c231cb9f1b6111661f88d8f01ea439c31543f187e23692228cdd11b590fc61e183c1183203d46d843d7848235421eac22700d903d6694806d256e363c6d280f517c60ed46cb40f5a56e363c6a882571a6229dc3db87c3104a089c55283d71b66013c1f88cd3050634ec14a80ff01ea365c6cd90890aea16fc1ea43f187ae36cc12b92b71b1e35446988a770f7e1e2412c8da50f6634ec1eec28105e10f5e12b83e7256e363c6a88d3114ee1eec43287bf103e20041138559005e369455285cf0c2a42a41da81d50bae17546cb8d9b0b5616bc433942713b212341eb8cd30522037c1b680012882104a1ebc3f11e1e1d4a1eac55b137617aa1d3c2dd008507c62fe83d48323156c979859f198a4b8a047c3d721ce013c02c846f08da023c24b933b0bfa34748dc408f87ae016402781f1254618bc3b681910416132c2f3808f050e0db452b408f87ae0a04141876d0ed21ce4129804f24a23f2c2f3805908de116423684a10682052c959808f11ea29bc71a9410811f0a042ef808f1d820e9c48a41f187ae439c027843f044e53bc3b6805903e21a3a1ebc04f24a23f2c2358a2d08b211b412f858104ce45ac2498878875311ac5ef420ba0f24c1402380491e1d064639e819083e322d40ccc40d133506463a7862e818f4f1c250404f8322013c063862529760164236820b050a188c04b8c13148218941d441918b26013c04b80c7182601641058a410c46167424f85e3094614940c882850ab618942ef94bb28121b0c228819d00e202c408b8cf30ea106460278097018e304c02c820b1482188c31286452975013e063859d00b207c40278389058a080c0c8834104b5064629a83d6809f188c312804f0d8652ea027c6252976167406381f108de127c31186250b3a031c0f8846f0cda164c2ad85e305b214042c9859d018e07c431186250d1611bc336855b217e0f742928477009e15040cc828708c61d440c894cd1d8506461438541032209f2231cdcb013a294c1fc827c87bb189431185930b3a031c0f8804f0c8a1c640d7846f0a0243f41bf404f8a8211bc336855b10d2013c0d782810e321b841bf404f8ab60a1c255804f05b31a2c8c941f185b207c40638c130c461894a5c863d0d86253a16cc2d903e2031c60986230c4a089ca5c86450c7a1b0c2318a0509650b660f880c70b3a188c31282d907ba0a1c38c8d2329761b0c3b943dd8ab607c42c986230c4a429c140863d07531b0c457404f9646249c805820f009d0b660f886230c4a52e431e86c31c12037c5b941f1818e304c2ce8623170e2904104859d044e01640f88a7b05b22b2c1e18a0c85b3082402c8a05087e285c88e82250786037c4688a3a844b2a4c1808bc883e30e247f48a7d156e0c045b540c783e2005c009800f07ba16742c9855b0c46189402c911d297647dc11285b914de4fc406382d90f960ec494f80930d160a1c23b83a90712074c3a2837f05a2528488d864e8753004c1d880590d860ea22dcc1f10c46003c88e855b072e167411385b904122b2c502843f0ce225fa2dcc6250c46164c2ce83dd03e2004c00b800f23ee0894a5d86c300b212841d4cba91ece0d046fd42258ab64f3411286b7094107c61ee859d0b26156c31186250bbe52ec0f88647238a0f8c1d485b9001a0e5c459845f094250244018dcd1bde37ec1a083890d863d9a2dcc3af136622cc60e845b152e31b425043a98c4618943ef87fd0f96306c24383a90c7a07640e889b3138d07c61ee859d0946177c1ee859d0b26188c88e855b0a861894250940903e216e2465c9b3094522ce9de91a68c8f0f742c1c59d09450f768c686250a4e07340e781d103a616741ee849f1416164c2ad86230c4a01642ef94bb179e2f9c3a8941309561f2c86593d10026253497644ab82be12aa1eec5e70c46189429381d3231a07341ee8a0729710f7631294bb11660f7424886250a4e074c0e6918d0b26156c311863d0d86) (q (ReplayFast.packedGroup 6 0x2842c2820311c6011450b40a1814208d40c5860d008a0b14014856d0412152c1c48ab1045e228c3dc87752542163a11ac0451652082452580290a960b141c3838b15620a2c148822f11462bf43dd8b1f10ca22749498546808b028423f838b070e011457e8029058a08d4104854b07120abc04383410d2e1afc2418a6115b62ee444e8a050b7e05f48878bd6890700a416282350ada08242a586110b1e218442e87c110ca29dc32342af855e01141c3838b09060a045d492ec890700a42c2838b0e9e1cf43148a8a855f00a416285850406097c84f40458412120c43d8aad008a217c3c487b3159501161628045005208d42b682090a960e241578340890701141c48341058a00a42b6820914ee1ee43ba8045046a152c157c6970b1e18346474045890600a416282350b0a080c12e82af15fe293c55b8205052a0112241c32b08fd0116294804516b111fe0148585058a080c47182af858a087e1018dfa8053087c2eb8029055e2c240508a5d07160e1c57e8bb516ea120c56b92e51d1e2272157c0a10c2a0e2c15782908143025c26f40298bae087c57d838b070e2bf458f82090bc604b4525802900fa13640be80a10f121efc104848308fd178e58b83871d324eec48845d78bae099410f8a41012e0a1a2ebc265043e04b4143421f8bae087c2f1838b1482025c30a864d055f2a2c162820303ca013c157464d9482025c30a838b0c5e2a2a323d039158d18be3a7873d0c59178e10f855994e6156497d8b2b06022ac22accb1105d22ac223fc8a31561087e2eb847f0c5e2ca41408afb025a292c1048ab10ab2120c01482010f7e1e24a40817d043e4bdc588838706fe178c16e818b0e2a1972317c2090bae11fc5588559090604b45258029040204641c3838b03de2bec57e8b1f199e2c820f7c559005208043df8801215e1eec43287890f6e209437c81ef290111fe0968615058a080c0f2862f055e1674241812d0c2a082416282031756096c1c488ff1fd210fc23f421f809e087a317c12d0c2a0e2c545461580124f9a2f1c3871705175e2f192f71692175c56b89d105ba2d8a2ebcad704122f842f185d7164e0b1453b87bf10022dc47cf8bd28bc72b5c54e85e317c24bec1748b488bc72b5c1808a9c8baf297426fc12d14810dce02c898883df07bc81b8af50f8a520452284df0eb20dcc3d392788bab121ca1b45bf97ca0c0455045b98dfa1c2442045af8aee2e5227ad0f30bfe13d453345ad890e2e4a27bc00900dd0ea636383a909ee439c39244f786761d8c29785ad09ee1c743a2846b221e1184a2e43a98a5e0ea42d6c7230f6215fe2f4818b031e4a440bc452f8bce051a28ec46d1125142e020807a89f3457405944d9870e3a6458b42af855e404c9aa44d79fee2a244e941b3981e32b460783c703650e6e235839a880b10146c844cf8c86157435d89fd0cdd12f60eb81cf03be043418a90c305a112ce154921a895704b475f41eb83d6448a154c12d05510d863a283608953013c70b422b83fa08aa253c12d0efd07d626c81f4891b1db480b4477867601b2231c5e51a1d021e02c808688b300245b6445183ce2cf2211c53f1c2501ce1ba807286330e2418c4421833e313220ec00916b9104e1c58f5e87e312f4a0c43e79e7e098a055c1f901550f960968c8686c3192c1b042e586da0b9216cc53f05b10f762ae89c887af26fc9df43b38cce4efa179c0af06fa09d215fd1c7013109d602c8291010e0a1a134c59d272509262f3824884c318bc027862c849b18ac45085930a850926093862a83eb07d428e414991d61a1c4d740bd82f20cf2043c087017a07f41419098817b02f4043828320c102f604382490b82002403680bd262e062c524828104de296205ec087049203042e085e9050609c48308b0b04f2002433b8b8f018e34643c184a309424c8c35a8a90810f17041248087017a0a040a49317031608ce88782f082930a0c13c828301de002411988e322ea4c6c5858281010e09242e0824d135622c434d827d06ce1cfc39a8f970a2a49fc0a4424d84920f74119c0bd0b8206e668785ea817b0a0c0778281017a021c12485c1001201b48738c8900d601a40c582331cbe1e0c0dc827d11620bc20dcce5f0db209d41b38b850e3e00648e4876702934b5447341139fae150c10b82d4817b0a0c07780bd0b8217a4386870116620a0c124800923d601b40c58233044e2a1c5de809f1fa23f3421f90190ef102f61418b790bd20a0c2e0811309e211ac0c580c710aa02f414192ff01de08cc03680691321031e9ff80c6822717a42e0811327fe4f1c24f41138e1a1c0414185c110aa452c0898fd101de47bc61482328227452c0c58283094602f61fe8a86810f055c140808701820e2c0fc8283176209c403686770766044a043c283017a021c07740bd8b82251c141828128c5021e1308009050607e412485c1221a02f414081b90a4617ac9718d0f046601b41798fd116162de4025873b010e042c2bf88b9093d02f614181f90b82126c0a4824d04d202f4078426984c2470c036828303f21704140867704fa09a4084942884c317040078033125209f20a4c1f9002602fc0a48684849b0a0414181f90b8213e40dc42498b8215842f58249001215842e08707049a150c6d389bf04c2080c5bd8bbd05063f442514261849215842e0824d1b4e) (ReplayFast.packedGroup 6 0x10347c192491092211440488830fb220540aa88e504922684090901924de2df401281390276059c4be87310cf61a8c03d829b196e1f2440288010efa174403e83c923520e9203dc07b0f0904863af812082ab016408d806113361d7c45a926510921e6420680630a0e07cc4aa80b7070a05544cb813f02fe054a0aac17d00b2046c030899b007a22d420680632492259c118809f0d2601e43778c3c824b179c93a8078823700f44cf407f9c12046c4d08059007a018c4cf8955132a25f43ab90190ce2048c35388ef24de00142c2879513364e6c973921b102a4f0c50f807f2a02264a08dc231007a027c88e40798052179c3b295130c51018601e8231013e017e3b68260807b00f44aa823100be266c2ce93c31326016445a849700c1017e01e8059116a017c4728231081a018c58e82691341017e01e805900f2266c45a8231049226843ad8955023636fc4b3805f0052016445a81f70d0616743b4813f23062df44c9832b0bfa1b24943863d01aa085c8b5411b84921a0c2ce8769132a2314091865b03ea21243cc882d02aa11544b3841506761b2424d833b19222b4c6f7863f0bfa4a1a03cc03d00b222d4118859d12aa4f0c24b899300c3265448e83be807b25544ce816f13361d8401e8853132601844ca8d6b109221143cc882d102a05548d4917112ce0f3c1ce8079134223141b892cf130a105456990fd0fd901e60b7899b00c226544ce8761007a214c6b588490f3205544b382310676264c4aa8845102a45c41ce808b019e2394272898506f21b649269183132e32445198bbd0959018601e899302de26744cd8761011625542499183132d017e2498996807b26740b7899b0ec22a2c04589550be6034411880c3007a26dc6b5884720ee04942c285950b36168c51a88e50b9e04740da89a10d721bbc58e8b03031a046c02f806100f21e1a0dac7630cce341c22b836d101a2662092c7611ad621243cc80c30116049402d81b513420bcc4728493023a487c4cb41b580b62c748c088e4824b2ec44728cbd12ce0cec131403d932a2a2c061899d02de266c3b08231136e35ac42488470f3241dc0aa896706761a2411581b50b36168c00490ff11ca04944c2803d014e32745c883db044900f6535823522d200f400c423580220b2428a422b867601dc57381f917621bc433b41b5846205bc4cd8995136e26743b08d6b10921e640aa8967024600a419d8af90c0a1a820b7c0291516267411881fd0ed605bc200849722ea49fc4c98995072a030c7e8915d024614140048daf1566062c14282f082df2a2c4ce823102de030c7e8849522ba125c11590bd014e12ac004806913f22be498a818b109a238a0b7ca8b12aa08c424a89930176265c09f9025073e11e41f6881906762a7c4478833194a1204394872d046a268424b841503fa265437a841711ca266405784e902de317457381b4846b0bcc24b807713f2364a118cdf30561081608c947883ab3d2c11e8e2e81ff074c69740f595fa0b9a013c22700da269200ec5fd246a090a001c0ff1afa03d46b8912901fe35f407a8d711986000c95b8c068007346c07b8d7f00064cac6a040038f7e1e2407b8d7f1aee425469a8d1b0aa6009c6678d7501b6000c00e87bb10ca1ef442c87b7104203d46b880ff1afa157c1de81ed1ae615d4872863303aa00341cc839b158610fc22d8d7b000a35e42a29477083e1d7417b925e83ab03fc6be80f51ae24a7494f847d1af24fbc20f40ff9aee03fc1e38c0681ff03d46b8822f1aee0eeca038d7281eb03d411a8c07129603d411a8c07121603fc6b983b51aed03fe11a8c071a5a35046b082311a3629dc3db87c301fe509c6488d41046a301c1028d6103aa166c7f441d58aea350468d8235180e08bc07b8d7f05120a44944885b055e172c6ba81d50c1a2a2a157c54304fa1b741b240ff9a5a0a4c90580ff17c635ca117c22f1ae20abc603800901eb03d46bb42af845e35c411ac3c31aed08be1178d7d0abe44ac13a422f80520b146038275014e039c03680e9250619dc08688ae81ef35dc15780f7046a35c207bc2af01ee08ba162c3c71aed0abe60e8cc31a8235dc06f8aaf116903de6b88d41078603dc1da8c07009e08146b94235878603dc0048c06845f35c46a08a8b26aa0f0c07b83b5180e095c6b9920b17c508963448a6b28a60c9416481128413030413782a52396083c056806d013107961379007054a08443a0812d131e0da20f0d4310a4d048619b812083b70de45ed41d384de0d8c0ec852a825b09bc14340f1924a063a050c73711cd01162a9854d1ded00a601481e503a602840ed804501e204b43a792d903c232e43e593f1208644aa0f0c0a1005211c41128aca83b700a439e81d325b50116022838b0e9e076c39e826107121a7c09e80a100520b14101874503ca256c235847103c2097412f832b031e016ca03871b07f627047e7924683c31d3c0ed873d04c200a4162820303c21d2c2af820904b61b1c264859e84134adc01441db871601141048843045e0284014838703a6076c11a85e727ae003c976846b1d120dfa11ac209008a0e2c3178842845f00a460e83e484130e2c022805905610286022802907160824050884300da45fc9f340a1814200a4162820323b2097a104c0a100521d3c39e946c814343fc01440458ab2400c014c029058a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d4058807f00e244cc44d81df01420982038c029004a001c4818dfb0bfe02c403f8169042202a414e827f04c616642508b8f00e241f40a28173084104d60128dfb000e083c7f48bb71bb5048609089cd13be25ec2018f6e8243265c4c989670cfa0504670411b8ce22d6a075c0170c71022e1bf9467052101fe136920c80fb1a849588abc800f001c03f86971ad203ac036808b1cb62482003c00726aa09e4036802500fa022c13f91311242214c11b40eb80da001c012836d26aa03ac8ed88a881d700940608bb11d3101f6045800700fe1a5c0129355018207f40368d6901d62ec428b85a700fa3ccc74c826f113631d460e828880fb001c0459355004a07f403f86970b4e145c036915d018203ac6b4827f050a297c44d8f5b127624c463a8613149a01f48bf40979a224e52003c921000e266c012807f0d2e35a48e7858d00b21a5c45a840d12fa0c22003c07f0d2e009400393c324162eb42464007804a1db48278007124201fc34b85e5012e0e4c9488397001a046c9e786550459046e19f8a5e812f00942f2807f0d2e001c427892100da046c0138fef067e31d2003c06d0052001c01280970bca179c490876d0bfe01fc34b8d69288a046c01382471bde27cc4428c7482374f4487a83ea800f00a401285ff012e177c3b685e50d22179c003834700fe1a5c9489057072e0044a22874d244e37bc87a8df6812f5314012408b91aa01fa003c921004a1db42ff807f0d2e2614137915f054e022c0ec81d103be192404b821b000e1b748b58289068a4eaa04bc0250bfe261413782a704061db403f8697109e025c61582c1175e15a4446911521360cfc2c68f5d03aa381c74385570c6d025e012807f0d2e213c2ff919b04de0a9c10186c50b1a04d44b3400784361f5418f800681170a9c3718ca120b20c7c9ac407f9242022c45a807f133e022c9aa85910b2e1da401285ff0b0a019404b872b0432504c08d81211326432c05c86c70272265c09dc493146504e689c8807027e0fb2090c0290b2e16443b485ff0e56504c34491311efe1b1c1af411b804a1da42ff872b2826100c871899328d61adc2ec4097804a025c20183911325025e03f899f00ca01b415c86c718ed022e03f8009004a423402c807f001200940608bb111ca07b44ce8121012e022c4d080dd133602b409c89850c32046a09cc059004a45843048853160504861fe807e82371e8c4c240ad8dde266a045c99f00fe00940458009024e23940f6811d015a3a644c2811b09960ff40b080c10ec6025c0c487a10fde04e48038607024104e6132808704fe52141a7411b805201fc0458127004a267c00480ad1242046c1fe8c430aee04848a289ff010e09fc39141218e82180c1eb89bf050a39a2056d16104de0de436c86070c0649a4438827b137e026410480ad067a275a08dc08b00fe016409388e51d3226140b092230f4a1e843cc87ef107604e44cc84af082a0ff4045892100fe049c472833503da0094060899f015a029c08d9131054a33741ec81208273267427384eb133626543b084e48237239408e826504fe4564117899909d601da045c99f00fe00949aa85ff0b2e16449b8923d249a09cc615407f933e022c09d8139005201fc04589210276009c0368025018207f48ae849717da37bc682917f014e046c4c0829f00b200941498067181631244788081094a140408e8901120a23e42c584d3196904ee0368bb7004904e6490808b00da016401281390236182442990da827309e4045412189f6265a08dc0250182457c8a2827f1d321d52045d355281a009203fc07f25c201fc4cf9355004a01b48cc914512422674127808b0177197c33289490679022e0129145233603045d88e99049e46640458029228a021c35987111841022e014802501822ec413980870ec64efc46b80bd0da615ac10d854314861aac2b3407f933e009430185ff0c0e1d048d289bf00fe17a40c58393225611ac599827917b101fe01286070c06469419585ff0e820f5c4f1935500da132c1b6837d211a266c18d88e480fb124449a407b879e43f201ec17d00ee04744f9867100090096014807b004a2a2c01e899f0462027c4aa899d134201f48a4876711ca07b403f89970922265408f80bb011607140e4813d12ce1a4c16d86cb0dae1b644cc89851d3213540c687a50f42220c8fa832b0cb232a2045c231007a00944cf8a8b12aa267403e807b134201fc4cb80bb229223942488995023e07b41c2808b133214240b19019208102ee0fe829701763e3c4c9896719924572045c025151601ec4d0889100f901fe2c4914911ca07b43ae9019023501f6014803d004a2a2c80c808b1336267c4ce875d12aa17cc03d89a1136e0bcc8c585891a4e1fa464682070612239442289670cf619e44cb86510cae04743ec903b171232c42d9805b038e225c1f7829a80f700944ce807b13361b9c01e899f203225f44db8589061101ee01e899f00fa239403f86e7007a19c403d411b949a407c218899280ff07b43ab86e7203225f408e928f0ff501f601e8025133e2a2c4ce85890eae1b9c11880af057e03bc80c805b12fa1a9c0ad8205132901ee373803d12fa40644cf875702fa4e2c0f6811d1336001494787fb00ed01862e7862a804b016408d806113361d7c01e88b503e6255405b807f087e08c4113806324ca) (ReplayFast.packedGroup 6 0x62c415405b80b6261203cc9a100b6001c012898506f2028202dc9a100b601e406fc09512cd01e64b38007004a01e404bc007004a083c08e81ed2032089c149899f133a025c45a82b717aa46643ed826504e21d1c3dc80df06de05841a487f30fea1f8c3d483050606062432b8b76812f001c0128c0113261434107811d03da0dbc0b0834701a604dc09f89970d263d9c7df848f073a251440c88170f3241dc04b40df85820ca4035895e80f3083c45f85ff024a01e42cc869080b7016c068c2c306de0584003822703da047409e832d01a21f9c06f87f101a61cbc1a640d195da267a02dc2c306de0584003822700b6544403880d103da047409e832d01be0c3c39691fa81bf0b0c1b781610fd61f9c3d487e10fe206244fb830313d60d2202dc02905860c1c1b78347004a047409e80df0212016c37f86650cbe2d1202dc029004a07b41958161023602f402d882902a22f543ca826526c5046e1a388b500c6034c5048a790a6a0b42084c00700ee484c33381090052179c2bf41098052001c03b866711621d8c012845718a20a3c08485950b36254c35891dd20ea1192084c025000e01dc333876308ae250c24985d913f6125c23988531279037e003800300ee199c1d44095800e009419d820f0d1220748c4809500e1028606081e4812b03048f8820f157209c433b9072812701c48a8802480fb41e4143407b892a266a038c025012a02843a08609023628c403e826f06ee4c44472811d133a22d44b3899300e20e0c09e850d0172016c0a8879f0f2a05740b1881506d62664445905500f501f64ce88b503e60094050810900fa0a7c101811b1462182404a836d0526259c4c28993070604f404982c30a1a02e4472830b019e1fac3f389a10fee072c3f8888b02ca020492c407d804a037c050811b0c121ce43a380950052009415280c903a2001c12e907924360a2c03e88df26be3f3a06fc0a1004a10b43048095000e09fc12d825d17c600a408d8a31004a028430480950a6a0b4406f85491355037e03e866308121ccc46780df1a01046e01280a10c121d1c003820f23e20c8c645812904de522c0a1803317f6258c35040a18052001c01280a1041e47c48fe82ab04de077c12d83210a6a1d32050c8b50236033c4d08055014228c404a836d004a0a4c4ce8967130a0b0c197899f0242080c18587eb0fce1fdc3f89259242a04d613280812262222c4c941218052009471b800724160a9c4b1825d0b2a0f7490d86a082370284518809506da23941bf88b5005204744b38985027a0b0c2d480d3133e29fc59787631c2902865188095004a09bc1bb915f054e0314050810980e222d2050c025000e095c9cc828b1136439c7a24095804a22d4038809511ca04740508e3702121ae48cd8e988213486c00140a1916a01c400380250e8e028410791f10646322c094826f028600cc30b40a1804a182404a88e5023a22d4038805b03e628c44c989670a1a02e41c1813d0f3e05840b1898515d6266204ac0a1019e22d40388007004a048401981351c6e046c03f8c5b020a042404a81d31dfa0b1c4c282c312cd04d600380250e8e1d0443589850252259c90988ac8253083c8f8827122e5048605088b500e200940018123132a048430386090c06258c798901905f250fc7bb4121804a38dc094899b08223cc408dc007004a40642e18a308143033c45a8071000e00949d0826f16ce47c446080c920f23b1a038c055000e009403880f90142015403880f902360db4472811d000e0094137898504b6083c5188967242604f41618b2f01a5046e02a8007004a046c1378e99194e40645188689291647ca08dc007004a02868f88a310a35024e08e8007004a44c48f8899314624c944b3407180aa239408e800704b6001c012820f146222d40318c0480ab001c0128bb7019e01c44d080550142083c518811b0242265432d80928243048c08d8994812730140028d631ada024c6b3411b800e0094050820f176e046c09a88b506ee01c451880550a3609fc131807d226216140708fcf0922048209ac11b004a2edc03880070142083c5188211040601540678129026a4e84137899d133e259c4cd91310812434a09acc711e62038445a412983f613cc87591bb1e5e06ea08dc02500e2001c0508055092e046c24b8213041e0bc4334943f0f02076414e919d00f9046e0128071000e0284107805506ee1e0403e40a184b6001a02ac00700aa096a04ad01902350156014800704c600940388bb7012a0284109820f0422033c09a8377032e06ac0d092130272401c34c908b0ff207a4139803b00aa406445a867102510156014800704c60094107821113fe166c4a982d9028201547bf4141a1962aa209cc029000e0094109829d04d60a2a09ac135053a23041448d6314b104d6014900722be29641ee8670825327cc37940a18c122ef430180cf176e098ca338f8d18d60a2204ac029000e009410782112796316c4d9812905fe2d9c3a08609177a05ac04a864909da1314574929921162962038c007004a17fc03880a12796316c108901281430094067800728c2098c12d804f21fe083c7f4867113e63e9c9e8848d094501c601280cf000e01c4a30826304b643fc1078fe9004a001c12d821104c6089c33889f31e86382c7d38a05253e298a038c00728c22e7401285ff000e)) (q (ReplayFast.packedGroup 6 0x10a4062407180b6001c2ce807a80bb009402a88bf007a016c09389a1133e01744b38071037202b2038c05d12ce00f402d81271342267c0128007009e02b202ec99f0656009402a920b132622fc003803d00b601e445a805d0b2616649e88543208a4bbc4cb405d807a016c09389a1133e009404080c900aa482c4c988bf00f222d44ce81b912c617c40388985070201744cb8b251f7e432c56940818052009402a920b1326143401e805b00f222d409389a10b0a2d9c4c2838120260aac4b1809301ba17b4195807b133e02044b3897d00ba0c244cb899b164a07ec61c8ab48103267c19587d1134101ee01e80930d8e016a02ac05b007a001c12a825700a901e606085a280b700f4003802500f602044cf805b00f222d406088ed176101e6040899f00b602544b38025007a01e40388985014204f419589a1012e4d4c4cb8495296a266a04bc0070102267c04a8967004a00f403c8071130a0b0c05089a10d9e4e844a1899d05261fac3f387f70fe2336c09a834a80f302044cf805b0142009404b81b926ce16f403c4097810204844cf4081807a001c01280810126016445a8a4901aa0ffc4b340818142268401e8007004a020429e85390a8209cc45f8b8f041e07644b3832f130a0ddc4b98276810302844d0803d004a020404b899d22a206e445a80d112ce02b603880ac81a31a5c03d80a11342001c0128c01041e264c15385f10172099413793a1130a0e0402e8997164a0b047df925915a63d343fa4097807a001c012809712ce02844d0803d004a3f2c43580ad865e2612040c03d004a454445a8081125a0662040c03d004a454445a80e10142001c4ce81b912c61eac4b7407b814200f401285ff0c12180c04981b900f6267c8a88963010101ee05089a1004a00f43a0886b130a1b3c2ff8093065603742f6809512ce04f4907899709262654270807a81030284056899b0102009401e85ff0e8221ac4ce93a1184102060128007007a17fc34b9151116a26843a0886b130a1b3c1c08609132626742f6836d12fa0cbc4b3820f010246c48a3805d1332265c0b28491164a2654160923f1fda0d32056c025007a17fc049869722a222d405089a10e8221ac4c286cf065607dc056836d01c625f44ca86cd132e2ba45649344815b009401e85ff133a1d0443580a12742399a050c03d000e00948a4837d167606c44cd89850a0e0e040508093133a062c19591510ec222d453681f7015a1d1c2f687390e82181c30486031882295439389e3132619442658999133e02e436690970a3e05944cb884510a20e743d6883b026e47a425740ad804a001c050803d2292266c049915114da0cac0d8818b133a0df4056896701a603444cf876327121c9c4ca84cd223d034e007801700fd034601e9149133600948a888b503ee034410190d281a300f48a4899b0ec2009459d89850a0e482c8d882ab13263ea405a85f1133205943688db4815b009400380a1007a45244cd915114da22d44ce8761167626141c08c01041e02544c9808123620a9c4cf80b91f5209942028999108a059436887ef01ae0d444cb82c1164902862ff8124812f083c8088bcb03a207642ff821900b218ac141828101b24b32040c00f01d501ce2a6852080e30ddc137828880b700f400380250236024a01ec08101be02044b3807100b201cc01e805b01ba001c0128c01041e46642f680970fe2267c1c089a11326265c367850d0cfa215a04bc071004a001c1078bd504ca016c03988e5231e03e202dc071000e009402d820f17aa09bc4c2405b8102259a01ec08100e601c4003802500b6025c4c2826f17aa083c470897b007a4e2c3cb8977084a25d204bc8e5010201c402c809712cd020647281ed00e604f4183808100e2001c0128a31023a02b496080a0815b2684472898506fe034441380d3092e02b2069c11d00ee08ba050c26f22c22f543a0820304220c2c160836b1c4e05c48b48098810301c4003802506da028474c405b80b62392039c07311c901c6472807100e71b9c02d4071805204a403988b512ce1ae4038832b11ca0d0408e813d01021cd43a080f106fe261448482c3166a034a078c741004a1b8c8af8913133202d428487ae818b267c45a877712cd022e553943280e704a44728071000e009419d820f01e222fc35c811d018a022c1378dbd00e5022e045837f26064c3400140c5841e4b3409682a5051603149cc412d84e209bc9cc93e28253001c01285ff04c21db488e8121015a30f2090c00727ca009208dc0290d0616744a187690bfe1b2431e916b0426097207cc05b120902060148007004a02042ff87690d060b6a040c05b06ea1b9c0388079023a020408d837f000603e4148411b8dce01c403c8095004a09bc145894d260603e444d9079037e0b5429d912b0d8e06ca040c6bf00e101ce012805b0dce046c0388079000e01cc1a0874704de083c56a930f21e23f1c8938c250062097a039c05b24d60094373826f226201c403c811b025204b415281d102421b9c06e8025052601cc040412180b649ac39c802522623f3c293910f024104b601280071b8e01c2040ce9301023eba094c60328ea41b41fb4121823a001208dc071004a09bc00382a7041e0d04084c029190501e601480f108c6063c9a790d480b700944d0807900b60de48cd827b025a17fc05980710072) (q (ReplayFast.packedGroup 6 0x1d8c39b8087013207f40e780c90c8619cc22e820b094215d429640c99fb61212060c0a9010e147439040878132073c0e680a90c861c1c37d80870d1a0da418b83130ca63efc0e581b518da2a3c0fe811101d2047204cc0a900b2190c06080c90e261c1c37d8087019e05fc10883170626194c0da808123de026403d83691f7e31b4293811101ce047612f90a4822303bc23b84a081330c4c04381d90222058c09889650131032632180a90192260c0b183150db201ec1ae811d0263312c036411d8152047428e8a54823b03244c1864302c61b646718059038a49343b383450ce6097c13b8ce88193190c06080a900b202fc08e916905121afc1a08fdb068a0324453829e823b02a413a40c1847e030467140cf9396030c0e240c9802e0b2413e40bb862e0c7c12d40b1a0ce521a054c6ff0e161c5c06480b124fe02ec39580a881771c2c38b80b124fe016406487150dfe190c99380bb139642dc06783b30d7e126c54f88bd192204ec420906f0c41033e25084a31422046c5cc8987153d02ee332866b094502c606487170e161c5437f864300a202c405d8379121a3efc16b841b002e033c18b81cb02c2001c08e866b09de0a2a08ec2a50455033e38a83790e2e106c7df890d017602c402886ff0dce0a2c0af8007054a033c1d9822a819f001c80c8d3f1d5633c475b8eaf023a0bba064c379256102ee321837905ae0044a6f40b186f2190c028881a81531284349802d8e161bfc040402b805600b46ec402b805e00ac6a1407f86620b941718d1480a3001c03f80cf00a202a41a0834502ae049c1be82912512097c0d6819f0162065406491b7237604c203fc0cf00fe01440548341068a055c1be877b0522083c1bd82ff0512475450940a9819e1afc03f4051819e055c1be807f0bc202a414481690ec6197c05d813716760dec4ac8ba300a104de03f815d0cbe19942778a13026e0aac37e8fe4817701fc067815d137e19943b181570b7221044ac919f082602ea0b4c0cf02d220a40ab837d0512178405480b1024e01fc1a283411fb642c410a837b238600645098a9508ba47520b4c157024e18ac8a4807f0362049c0138781096e22ec443828e80a3033c2f08127036201fc17986fd02d204dc02893e902d5014602880471b15069e7ea8514833b1d8c48b41898bfe098203fc07f019d051e6a382f91d6101fe1be8147052206ac17991491046051c0d581bb0e1a01fc0d3822f03c5051e1be81470e4601fc0d581a705e6049c4578fdb03d2097a0a3c07f05e60c342f38765034e051c6fe936d189d051e3b281471d2e18a203fc15700fd045e58a8dde80ff1b1c0d881a706761d8c0d5837d0ace391c0e886d30daa0df46838c41270e1c8c83182b1034e0a4414480b1033a284c5c7807f0426077c08b8189184d0ac636c928a83570ac40d58586856f012490d42b190261c92157c02712410a9e5b9831304710a366a58de306023bd20d3c2f306fa06c4093852f00da069c4218ff6834f033c19e815706fa0a9c0938723188201b429782f322920a3405480b1033a069c7f9807b019a3c9a146c12703620df4763828d055627d481742a786fa055c53242a59efa27bc9cf41ab8356174a14fc0e704bd0a7600388ba853752ac6ef88fb17d10a5e03b914929ba1272149c293052e15843b480590d764ceca1c8643230e13d41b942978ed2177c2f293c705261b24a2f859102a20dcc4d191e50b5d0a4e60e87690d8e001ca77428f88ba16b213dc487093d09de2ae93ac83eb09dc54781f484ef4b8c13b41f583ea1bec04a4277951e15749e485430b7a0252136cc9317520794580426b8b7a00f445342698e7e0d84192426580c601548be81528493172401e4247a7024132121ca2d047a305c1ca423d945a2fc455140f5885e03d2118c18b052108be95182608457433408e88f882df1d940b7421b9bd6086c002822585d2010a10dc2eb15ed086671b806e829328dc51e83bb0ee500a60148148817b00a405e4211805212f2105c029099d06f601481bc841300a48bc41f1805207c2099c0290265081e01487c6840b00a444b41f5805217720f4c02904150646014819083cb00a421c41d580524a320e9c0290ded05e6014817883a300a423041cb805224620e4c0291635071601486da837300a465141b58052314a0d1c029166d06660148d94831b00a47284189805210d20bfc02915b905f601481a282e700a41f841718052108a0b7c02929fd05ae014890682d300a478741678052237a0b2c0292831058e0148ab482c300a41f4410d80520432055c029015505760148c3a82b700a457841558052332a0a8c029153505160148f60828700a4356414180521c4209cc0291b1904de01490d4826b00a4540412d805229c204ec029013904960148a0e824300a44ff411b805220c2087c02913f903e6014887e81e300a443b40eb80524ff2071c0290e990386014874281bf00a432240d98052288a06bc0290dd1034e01486c281a300a408740c9805219d2056c0290c6902860148630812f00a428840958052143a049c02908cd020601482da80f700a40f4407980520a7c4ff407185ee001202eca051a29016e0148a5304f901560f99184807b00a43e94025895601b2003c007004a00f402d8585024e268403c8055117e02040ef8071133e01743ab80930b32) (ReplayFast.packedGroup 6 0x173c96186e70dda18ac1e38c63009a4b145cc849113d242cc0bb80ea833301349628b99092227a40758971290d065602c824711a6100c20689cf0c4e27b20c6c55f0aea20440b8800d09264a720bfcbf121fe47641ca800d072614dc1d8848702fe004429d939b22fe4b0c0c680071dd506361e38bf5107e30420bfcc2f078e38f20bad2c31f7a05d423983011b4505d61c9839517e214dc00692cb1f6505ce17b83a682e31694000859e82df00e40598c1d251105ae91a902082d315741144165848628b411e8dd1072610ec25a80110a7653b20b1c1bb11c9055e2ba8131847600043b84111800e34fa078ca97134d036e0008192813b04fc0f980630139033e000862a814709441018a5a81434dc401e409d88060f2a04dc0470092063204cc00104bd01761248952809f23cc758402f8526250c000905f250d00ae4a6804902ad008e79e814d03fe0662010c2630003089c04d809d000200ac010859d000e008c502843f054a24dc051402b8042017405089d11bf5008e04d805d019d0086306804f00ba0004010802b000e307c6f38de9004651dc81980988057008404e80071bc5008601082270002228c3dd88650f7e200404d805d0b3a18340158a0528ee2634003843f144209ec777402b813a00ac0038ef480571834113800111461eec43280211f4a2812010c04f013a00840038ef28043089c00088a30f7e200401780990042013c000809d0b3216742c982271df600149518a05087e11042518fc10eda03c2010c2270002027404d804f089e2812000c09d013601741138021005604440038ecf1bb2315467a85530306000406d8eca8223026c02781628057001c010809b1bb22784015811105ea3aaa015c09b00420464015804f1da6376404e82270c1a1b9c254897904fe16cc73b4111823252bc16540218042026c0038dd88043027404d805d009e00842468111014237ec4e8813102c7001c76940f1821603c2098c551044e18340b18acf04021edc3dd882510ca04c48058f8a826318340b280070261059676782a11a19058e02c8c6b000e3b5417e8eba8223026c088402182c6001c04d805d0b3a013c1138d431da631540508553004237ec25084a30402274423e843f08be1edc76a8ecd10424a6c17e8e9d09c63aea0b1c09d0136017402782270c1a001c7678d431da633d405091f91bf61eec4e88865026351dc76a4111800e350a04ec0070139041e2788a6e813b026c04e805d08da11bc21f8227057a2814067407b89da50bca0d81ff097201ea04ec58301361db40b18111009e16741178525091a01742c980590262274c86583ab090e027400681071186231c20189c482c7013c04d85830b3a1db4117848d00ba01640288163129a432c4e941638136160c2ce876d045e013c24684e700a2166413090f30a4a01742c989d3075602741ac817081e305cc0b280f115a2122425f413b9a9e3bec1808de6813744a4a588bfd25862044007809b009e4dcc5b4859902761db43ea862d0bf20b34555413b80b229bc098409b809e4dcc02c8dfd00ba123404d813713361034098413797362b9445284dd1199026e2198e0880bb013c5b4825704b216642ce8059175201740188459026e128c250809b08be3fa409d413780b201742cc804f1752096412b803108b216743b6822f02c63fa409b416380b212ca02ec0591752013c5b4807f04ae09642cc859d0522058c02e8033243609b42fa8dcd1556017c250416385162da46488323231212841a9876d270a18b20b0c033243605760f2812a82af011c0ad407185ea01c202ed2b7009e089c306800700ba05740ab8cf51da63764501807f0b6216cc7d088c31d9212c473b4157800e114c0ab807f1bd1055e17a815682bb017400392b7009e089c30685851a86353c68a8cc1140601fc0f785b11f42230c69984b11a89017695b80070056055c113815d00ba350a0aec007256e057417a8dd882bb001c95b8257009e089c3068a051bce01fc1e983a3150a37746e482ed1d820d4c6e9415784b204ee00381379a7e3754180807f1d7104c6003813b02620964758843d009e2da42ce8059026d04ee003804f1dca377c2cc8593044e1834894905721fe33dc6a3843f140647e429985ab0b6216cc3db85431dba39ec410815f094a10aca4b8ede8263001c62c804f1dca377c2cc859d044e18343478e5513a610fc2d885b31dba39ec805848d0932121c25b8131000e089c82b868f0276274c21f827b1dbd04ee765868f088e27447734137a43629ac7f441319d6237ec05088f2823b2b4c1a040a199ce16742cc93cd044e047409884a3087e0282098c11d19ce16742cc93cd04ae013c2468def000e270a08ec59d2031043e0cb81a1026a232a04dcdcd20f101fe04d822700fe10fc4859295000e1de435d90188143001c3bc409b9216157435d89b080ff1aec04d811100fe013ca1a848d17c615740de85930d76157408780a10c8207840e788fc80ff50d43b680590d761574130822f21e60444321871711fe01fa088c59d0ce1033ea6b8dde814705bc33840998aaa3712043c0870a6e1574332866b06823f6c1a280c9062e0c54034806b013205d40fe80a2813301ac061926d17320b243a4849e810f02a404380990c861b642b5823f05ae005c060d19f051102660548099018203a413a40c18182)))) (q (q (ReplayFast.packedGroup 6 0x1f5a046c7dd184502162bb813080f301e42bb805304460c742ed8085011a02460038b18811b01dc028844c810b15dc03c805304460c742ed8085043501e62bb805304460c742ed8079011a086a03cc053229a077c2ae90f50aba01e2046c0850aee014c111831d0bb6023203cc0790cc242dc803408d800e11d4a5440858aee014c111831d0bb601dc0288007089a52a2041c53d0a7205c2040c03d01ae05c2039c6c700c300041a24041a69e09aa017c04100b200bc81a88b4805f0104235845b001617f474683fb03b2018436f9065005e0764262873f03be002c9f089a680c3002c02085fd07f61f7c046853d0a72171c030803d02e10186020800b0fbe17f41d0862a808326dc235800b007249fc39c940f1372267201cc99d081e22d2017c62b1f96130426281d921020242011c023005e01040118039001624e4a6f9129029100be017802300724b42020c06d01d2039c034810d22d100be01189390072537c0178035800e08e2017c00b004600bc92a91d908b601b48e380351a1603a407380a50cee043401c893929be010465c87728083008c01780e700da00e403487ff00c20d02017c023225614ec29c925521ce24e401c94df175200bc56c853500560a2403981fb015a251c89e8e62805f01d4011c0232252093c1318920804f07f466a917e8047008c01380610072537c10240279a72009c011803929be00bc36b8c1d277e0812017c02f004e00e4a6f802302f244a4005838d23b600d422d892109b63ab47dd896b128100d626284c30e820224a0783de805f02bc01140278072537c0118179004e01841a240278072537c01181792252009c02886ab017a3fc44904027804602bc00580231a1600e4a6f817900b244ac8948537004e00bc50a84ff0d562772017d129269a3ad2013c8f709a2009c0fc81ea804745fc239845b0072008c60e80b3010244a401a825f0082537c89585390a7601cc0cd81a506ee04d42b58019152a128401783b680e70934411402381020104009801700e600e40114073a25200d4040808300e6073c00b825f008200e4a6f831303fe21f40ad88ae8103002c8bf845b09260472020c03900c23744020407381c24e348514061892e45fa020c03929be44a4005804118d603240a4404182de07ec01c800b20063f940db891b238500d68bf8885225614ec8bf845b183a34e4801803929be44a40058035008209fca0293030166253404292570c5627a475a806124d20b5c6fb406191ee2b82020d12b0a7614e460e80510c5627a475a804111ee2772020d2711cba02241f0923510860a6a01acc1d200600e4a6f91290c56208a00fc08106ae038a005c01f001644ac29b8dcb0a7245fc60e8d39007205fc961862b008201340d6940701d22e6407380ab0926036401a81770332030c43184d08083002c60e817f00c230d4020925b04823182020d2c300c205fc0058c1d003e30d4315817513d2081c205401f901e002c895853722fe12441d880cb002606b46e585391a7200e480184f902b607ec41e852720ce067a005c06101d6002c2358bf12296001c776400ba0064b0c00580070519002e09d8563072e003407690e72296400c961800b0e1e1c0c0e48139091612440a285fd01de27a45ec86a0801704ec2b18397001a002c00f817f20064b0c020853f287101061d7916b0bfa034c0038b72803f4b8c2f583b1091603e2005c13b0ac60e5c006800b21ce452c0bf80eb2586007c97183b10922124c3b7401f8e6a158c1cb80590eda04dc12580071bca0f1c5f5400ba586400c07b800501da063409d8563072e439c00f817f03020a0452880fd00e6002c02085b70f6e001c740850b1cad01067388ef91d2a0104666407394a22fe46898cfb19de33b4020829500e506066f7818104c60a048988c03044903de18080f683030a0471640f7a00603dc0038cc081ef04ec0c680f72586158c1cb800b2006001c1e38d4681ef05fc80180071a9903b680192c3030206140d592c3200604ec0c08185037603dc18080ed1a1106160dd818519be23920c2c185197e061c4724181837606c46728e111a4a060447241b191b606ae17d82fd000906160c288e4831b001c07592c31dde0634003900301d60c046a4418d800e03ac6f0413ba00604ea0bfc18d21fd04ee03092c3000e04ea076c18311c903ae243845b1265030e03092c31f8a390c49c83011b5500d6061806d009a00d407580ab12e205dc1fc948710c6027c64a4061a58601840bf8bf1072614dc1ca800d0762121c9cd80ec82ff11cc03092c3000e2ffa076cd9d1c620c047da406182fe063407681ab00c227a20d5c0ed032b01644db40ed832a05fc248880f0356030c07681ada52214dc96241ab82fe1244133818d280e097c0bf84910b9e06340d58497101e11cc961889f1086145c27e419582fe063423584730b9e4b0c8958537032a18ac0d68491101e099c962889f04be4574421828c835b05fc0c685cf0c56065489585371b9614e401c846b08e64b0c9a689e9018606b4103804d258a066407484930c12027c9ad931d16e506b6036840b000e3ab20d5c627101d067e39c87ca832b05fc0c684732586001c27e8007225614e429b803902fe063423584730b9e4b0c307819f032a27c41e38863121e06666e58198833f183c003912b0a6e372c01c817f031a) (q (ReplayFast.packedGroup 6 0xdc096801e806f03448b4402181d2023200fc01b13b60224036801f04a646c468c800900b2089c01b8007009e01144b0803b1a6639fc73a8e7d0382183c1dd87b70a32008473c403b807634ac1748e4c807701142b68061038200ec3db8ea11d4a03ec1e0804325063a72030c3c10046350a01dc56d011207043db882100763bb431d87b50b560f8c2528a83087e11248ec8ed2807707043db856d0b660f040118b411d9900864108020806f09fc4934021a5362a0c23e84a529e24b1200fc0e901120234255809080374c14011801f1b1203a403680e70012006c1138031000e3b442438a05087e04cc9d1401f8046002414e401b8b0a008c14e806d0b0a008c98280e90036094c03480e700623624513801f029603844da401f80da4c142c2802301d2006c0748585014e12ac04692a928b9006e0348f4504ba36246f7948707f233244c8400f800e00cc01d8037003e008407b800f05223e7c00d806107a22d1c54280c701920872063ca050209006e01d8007006e003c00f80f700423cec00d8011001a031c1138255000230e463c83410dca0c1c7b3843f253a2a1410e838f140a15ba063c1dd003d018600f800f01ee00cc7aa80ca801f03dc00f8033007600dc008800f001a062c231805900c20d141a08073013242c410b80ed032e068418c93c3021d018601d801f0316177c23180f700ee001c019803b001a031c248806101f1031e22f8007006600ec25080c7022a17f47fb80bd0aea505a08ac007269a013a07cd3c3075a362a065c0370522001c01d800f001a26cc0cb81af019503de00f86c7022100864e8801f804200cc00f825b006e03dc008800f06a60b4463c820f01f10086019801f04c6096c2bb8021006e03dc1458291001e045c2e2948b0c160d5403b81150b3650fc22f8922822f00cc00f826304b615dc113803701ee0a4408b820f0232019c003803b1fd23e7c32e41198066007c12d803701ee0a2c1318007024203f208bc033003e098c01b80f705220a2c007835b007a0456019801f04c6096c2bb800700ce03f200fc01f0221044ea0f8f56803f00dc07b828b0066003400f87cf1bf5007e01b80f7000e00cc008801f02d22d5463c80fc803f001c00886bb0d821abc00f40f7806603dc6fd401f92ba007c07e40f7822a0444019811301ee41a401e86c10ab6001c01b800f001a15dc9e780ef28261adc51c929d01a6013a08ac03b0066044408980f7000e003424a929d13a5044e088803304b615dc2ad8021275e001c01d800d02260144a1e83b113a5044e01980210222096c46e855b275e4d3c01e4111807600cc086c0071fed04166ec8c1f078a3792065c28b06ee01441aa835b15fa15045d284c701962652080c0370022003c63c8353059a0404600921281fb52a40b98b0f1bd103e62a082cc81ef156c11440ed850e4bb42e0816d23be044c1b340eb84e6104a04bc6890b36025a071c25502f21af40338341154e021c93340d98012000403a40d393d21f7c53740a98bfe17f48e0406f800e013a033c55d02e1000e001933905ea0b7c6f6404f80ce01bc06c8ee7009e098c00086bb0aba4eba027c04f01b23b9c22e8ddf01a6351c35f89a905d219c40548e9e81b3045c069c0d919ce013c22f806f01c61b1c24f848713a5019e0338d4701b2034c0338d4719ce038e758804f08be377c07584ba81a701bc0338d4719ce013c36389d316aa2cfa033c06f18b2053c75880e300ce01bc0e140678232019c74f82e91bbd019e0278115051e2ffa027c06f010a019c7738471087e013c75a868e809f02140338ee708ea377c02780e31a8d019e0428ddf00ce11cc58a4067810a01bc62c8ddf1d9610fc0338a04810b02146ef8be901a60366771806f18b2400c81f40d3810a52ac76f80851dce339c765844700de034c3478227046e1b1c23440d39dce339c765844700de1aa4673868e810b02147588ddf01b2351c06986bb0aba46f416e8e9e81a7034c7fd8eca81b3377c0428119009d02160428edf13a2351c22484451d963b842b28a990a3a0b9475e408580de036435480851d69036606c8d471ff603ae4e880ed0d762744758893f0c8603aa06cc68f0aca04646ef843d05d23ac44498e9e80df0f5407b868f01b201bc6a380f71d96114c77393b1153226a207bc06f1a8e377c94a8bb281b3036494a8ee700de051a06cc06f1a8e3b2c06c80d280df01bc2398ecb087e01b4113868080df01bc019800901ee475ca5540f793a2537c076c0d31d9501be019806f25ce11d400a803302ba3ffa04dc46f0135034e6ef838d048a034c076806d11c6012c45d921b0b0237bc6e580f7161608246ac8a0481ef129c25540ed871a3fda075c2970ce1038e30e8ddf023226a41748e9f015252ba06cc1191216034e21e8eb0819710fc7d090e10885030e02887190e2608ca05ec55b02e102ae03b89f90221028631180a0814b30044aa408d8cee039c086407983ea30e432f89bc80a701e412b800100a6176c0ef81cf03ae15dc046831d021a0b544c182d10372053429d864b10d609bc89880a50b3e124c24a807712d902968b49108811b15dc098807904ae176c2bb808d0436041443e8dcb19ad02362ed807904ae023410d81050aee029443e8dcb1a3e0ee47a440a58bb601e412b808d0aee0bac0528dcb1e01029610d83b919ce) (ReplayFast.packedGroup 6 0x11ec05888b6805f095413392d52062015c6f7803105220a240418a1323920404178400f8022095c0074011801a001400685a70ec6049c00782671fde2d94a2180571cd605540088495005e052c0ff8bc704d100be65d906080231c8c2d38763024e00da007c00713a500360088577007a003400780670bf200ba01ec0a101790036000800700221d9400690f50abe00fc316400d8002001c008857700b2165c9b88bbf007a17fc7ac803f009e00341cc85fd020d00fe0008fb12a1100ee06d8052806701fc6fd402fa6e20252008c0110d8e242c00587650c5a17ec0b8855f000e17e40078a1910c63e7c3b2862d00b217e42fd800f10c6405c02789d3020e17544618994802303646fd400f937e019a005c01108c6003c019800124a200fc0178c1d2296415c609800b173a03c2017c033002200ec0208089005d0106008803b001e00fc1a084630066094c020873921e648dc03a92ef205901060088059012200fc019805f0082128a01fc033002200047e5803b06764f940848047132229d402e829c8077011c0088059006600ec23190570002486c086403b806601dc00880010bfa51ac9e1803b0092452a01dc077007e052c008803b22d600cc23185fd28d6000492893c3001e0144251842700fa11ec0f392b3186606cc17482a2807f0044019807700024f0c01f403b806601dc0088001278600ec01f4077802217f46ff4047808e003400880330132015c9eb802f802200bc019404799f20044019804d005f000414e400f80220164017800f008e01dc0ff812b012602a4a354077805e003c00885df08c600cc000869b116204ac1a0810b0d22257c10b916b1f9627443274075a69a08bc0274047802200cc000802f001e0164231905700be17ec03b92050b6a12446a9402f802204a40174041802200cc04785e708c60004873825309420a745f9848708a211ea017c011008e013c017843f00b200cc1138075260a239403e8695188a2814020407d8022023c01940758022011c027802f006600047fb405d802200cc87380988097084c90540478022017403a8047229600cc000804b0eda08bca774075802200cc000914b27ca4da44ab829d246e0f9a02ec011006600048a585e700ba4da44ab8951053a37c49be8abb06710176008914b0bce118c0198001008e50943b69439045e2d1c46184070a01012e00885e709b6140c02c89d513b9011e0648670807714fc10b804a8023118c01d8033041a09d40c78011006600ec106818b04ea452c873828704be063c2bd92768077062c8a58aaf031e2f6401d92e30285010667a81831a8500ce0208033031e0884019c0730066011c01980070eda53ba019c06f008227a4039934d008227a42fe8032809312840058cd0808f22148a5404184f23074003806d00b2135a01bc493092a32ba018c7630b9a3812015c02b001600c2019d33b068900c631585e50bbe179c7e58059055e2d947f78e2d1bde39ac1338057293224b491e827112922c940a58c51068a079c8e8811100f500ae315801f053900460008078800b23640048015044e03ec48592b7000a1d9c3b58523000e022c3c5400584ae482c0158011000900ae07d890b0062095c24a849119223fa4055401180122ea4015801101ae26b4145400584ae482c0048ba901f6242c0158011026200cc24b8083059a0a4407680048067127c2cd813104ae482c0048ba9121600ac008828b05220d6c07680810b8a0b3400240318056004407d800900ea252c29a8ba900621dac24b84950066482c9b7828b0a82171402e4033965a10dc0038963010900c60048ba9129600ac008808326de482c00a402b802203ec004803112962ea405981fb20f202b4024804d008e00ac0b682891d8203d400ac007019500462ad8011002a519c9a7807d0105005603684f7002603ec03c825904ae01040618767002a1c7c73486d901d24bb200ac06d04b213dc00a855b04ae1074004803300f20de40464011801201b401980fb00f2096412b855b002200dc39c8571269e030c71f83790a4e156c0e78b57011b0b440024037806e01f603680fb0ed61654357808d02cd00de00480330082020c0c880e528ce051401b404180fa156c07d91490082519a03ec28300122534142807c81f7002407cc9e900dd03de6e1849e803702bc00d407b894651cc03d847a81db14d40b040e9a3320862073c575017903962b980bc816302c407740d3802a05ec09240d1a4124902021c3330cfd001610d800505ee010a016c6bb02622a9c2b985710059032e4b1804e8193179c2bc401d80020072010c02100d900ae167802a802f005c11a40a980b202a2063c8992191026e20680e4811b17a40d1404b8a6e3a12019c091006646b4715921b056e013404d92e708ea012c2ef85e5011a31b48c684a0809701b4048921b00960974715805124360794154855b1a05024655f88292436004c0268047013612cc01991ad0b6a079411882870bbe404c7c4827d24e228e4069806e80870b8417c8d16800b001402182df043502362ef85e501b21e6a044cdef013101a6003829880c3001c027802f23b101169a6940f13d100ee38a92dc806f001c20c8162803f001c0278563005e0e4a00cc0a7003628c4036801b065600c4034801901d2039c3789018803701b400d808913b6039c03480e90042))) (q (ReplayFast.packedGroup 6 0x49cc1ce8011133a00240038013013a44044c98967019a1824217815f0559003e00b8001039a003c66a8994801f002c00a942c8003002c4cb80170012001c0078001278602744c9400f802a267c4d087570016265c003899d0026187c2c489931802003a00ac0090016265c00b8007013a264c00e8005002a259c00c8955016e01543c7879914622e0200cc009000e002c4cb809d113e264a00ac009000e002c4cb809d132602940048017000e002c4cb809d13260074002813f016e006424b80368017005c24a8021001623940f6801b02961a4c00b8009000e018c00f876d003a06244c989550172100c83d85f70f1a1f6400a8203064e0cac863401f8042001400f4021804226740028025133e35a40114021802e125400b800900361a4c0a58921133e0084001c003132500862c68d6900ca001c05c840300aa1e3c3e680a28017005c24a800b004e008400fc99d133e006c00480070026007c19585128043005c0058027004226544cf800903e6001c00e899300c641ec3c7879911dd009e00b8009000a007481a400b802e002c490899f004226548a489a10eae163435340238012001c00f401b802e125400480170036018c0f991491342259c4cf875712fa010a00dc023133a004400d40238c1a001400688e50012008c4aa80b712ce009c0148497002d00a64728007132a04f408f8018804f26844b38017133e12449a189948047005c00d8023133a259c00480252202267a012c495002d008e3b681888043124400b401b92ce005c15c801b092a0d0a00dc13d001207cc00581590f2a1f9400b849500da267c10f8310802f001c019801b022a17f49b48016803700244cd899f081a4d244258791109220cc3af81f7000e005c031801b00aa040c1958fe9016a02dc4c989550a26182497c9272802f00244cd8007001a26840c98016803f16243ae801f10ea2224352401f8f261e7402a81c7244900360068007000a013a001c003091900660f98264802f018c04d4005800a00e200ac00500d1004e00282b2801f0014062400b800a532a004c8b5000b0064057802f001203bc00788910afa1d9c0fe80050012009c0058179002a1bf414e811b002e00941d7801301a5005e007857d0012001400581790dfa2a6404380168017003c002800b001207f498f80e1211a0084852801e804300240fe80f3017e45742be85bb000a1c141a28e450d8e36e40b2401f83b603045b0400f803e07f486f800922ba03cc05f80210922003c1d68007001200b40774021801200143388204803f003c0038019001234e47fb4017a3b60d9a007c0050012016400a8bc6800b016403789b70032008400f81fd0012098c8ba80a70052542c002800f0d5e001c0d38238801f07f40108009005245d4079926d23b6003c39b80bb0d2603dc93f400f83fa00840048029003203cc00f917524da098c00280af002e003c1bf89d68043007c0fe800903d60aec011401f803e0084011c00900450096004915c8047457402c898b00dd0086004825a803f0024116400d801a007a00dcd9110961e44068401981de00260308031014e00840038009003237546f4802505f23452004c023000e0024195801b005601ba010c06f000e002401a928300420cac00d802a804300d40538021000e00646ea8dd3004a0b7c68a4035a52a00c2015cde50782376200fc0030c55007600180010c4d0046067800380de000c00585e70bca177c00f80110002188c3128005010201b439f8dfb04520074063857702a24f84497934d1346037c24b91330502320407f8873007646340be844a8023007c14e800380b2002c0018def1bf62f8ca5940038bfa0044036802b00024cec13385e70016179400180350079000e01585e5002201b400085fd2676099c2f3800b000600d681881e70069000e015858122d6004403680011f9617f499d93c321ce179c00592d5019a47b435a81f10b02372c02c804d243617f48e2853500f634bc5fd8002806b002c0088059009a486c01a402b802201b4000805900160352008c02b00020042015c5fd0056002c2ad86250102039c2de815102263fbc6fd403d8016097414088c8806f048c4ca403187fa001c02c8031006726dc02740318062001c7e8829d153e07f414e804f1616247c0ea8fe880630a740178fd11bde07f402c909901de01b42988b9900d64c6c41b8c8f092a124429e926d00b60d0416486e4805f001c0ca804e805b008c6c54019815e0062014d1db20e606e2008c00b04c5001600280110d7601642d38009002b4c7c0714011800a016435d81310ae20024041853f03a6055c5828aa700b24b0c2be8045094228442d04005805a04c42b886bb010614fc0e9815700520014008876d001618b2002c577000a169c03c828904b6005429f855d00960fd40b58927235e52ba014c0f900e6004609885770065003e2bb81710ab615dc006800f0abe24ac0b882570b9a44a41bc828b01d6415c0088097205628fa008d2d5174e06fa007c00d002209540078029041e226c1398d570a7620ac169800701f900a600780571bde099c008825504ae15dc006812725aa052c818802f06f23efc01880970b360674a1e849307e6180401b81a9054e016c45b828b005201c45314037a6ea03ba018c37920623efc349800d1872020c44a88fb0472027c0a08339025e) (q (ReplayFast.packedGroup 2 0x264c0f98003133a0004490800d01ba0ad491a89548007002400b80070016265c04e80028003002c4cb80170012001c00a899f00021b9c8a488e503da04fc008899d001e20d441c882f101621bc3ce888100c600142c4886d0d3a0f340a9861b0bde153a007c001002e002c4cb8015133e498c20a800f283a) (ReplayFast.packedGroup 1 0x12000449081f300160034001899d01ba0ad44aa89fb0012001c0058997013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35731 : (runProg 6 (evenMask 217) (s35731,get4 s35731 0) p35731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have good : Claims4 f s35731 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z887 u17 17) u22 22),Z5942,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨(R u36 Z2036 36),(R Z6734 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2846 127),(R Z7230 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1111 86),Z6124,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2211 u44 44),Z6829,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3037 63),(R Z7410 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5162 u38 38) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1308 26),Z6310,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2399 u102 102),Z6973,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3211,Z7569,Z3211,Z3211⟩⟩,⟨⟨Z688,Z5647,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6540,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z7127,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,Z7732,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z966 u81 81),Z5990,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2108 u33 33),(R Z6751 u82 82),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2885,(R Z7255 u82 82),Z2885,Z2885⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3886,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1171,Z6162,Z1171,Z1171⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6855,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3094 u44 44),(R Z7495 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),(R u26 (R u12 Z473 12) 26),(R u26 (R u12 Z473 12) 26)⟩,⟨Z1388,(R (R Z6374 u88 88) u104 104),Z1388,Z1388⟩,⟨(R Z2479 u44 44),(R (R Z7046 u82 82) u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3227,(R Z7615 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z709,(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),Z709,Z709⟩,⟨(R u36 Z1774 36),Z6580,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2695,(R Z7155 u104 104),Z2695,Z2695⟩,⟨Z3451,(R Z7776 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z983,Z6030,Z983,Z983⟩,⟨Z2141,(R Z6772 u104 104),Z2141,Z2141⟩,⟨(R u113 Z2946 113),(R Z7287 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4857 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,(R Z6196 u82 82),Z1235,Z1235⟩,⟨Z2342,(R Z6887 u88 88),Z2342,Z2342⟩,⟨(R u108 Z3114 108),(R Z7519 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z531 15),Z5288,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6418,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z7084 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),Z7650,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5751 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1830 36),(R Z6638 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2733 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3496,Z7842,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z3800,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,⟨(R Z1021 u88 88),Z6094,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2167,(R Z6804 u88 88),Z2167,Z2167⟩,⟨Z2994,(R Z7336 u104 104),Z2994,Z2994⟩⟩,⟨⟨Z372,(R (R Z5118 u38 38) u102 102),Z372,Z372⟩,⟨(R u26 Z1292 26),(R Z6232 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2370 u38 38),(R Z6907 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3165 127),(R (R Z7548 u88 88) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5463 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,Z6478,Z1492,Z1492⟩,⟨(R u113 Z2572 113),Z7107,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),Z7688,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5806 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6706,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u86 Z2788 86),(R (R Z7209 u82 82) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u17 17),Z5959,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2040,Z6738,Z2040,Z2040⟩,⟨(R u127 Z2852 127),(R Z7236 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6132,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u108 Z2218 108),Z6836,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3051 127),Z7444,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5167,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z6338,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6991,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3215,Z7577,Z3215,Z3215⟩⟩,⟨⟨Z692,(R (R Z5659 u32 32) u96 96),Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6548,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2664 36),Z7131,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3378,Z7740,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,Z6000,Z971,Z971⟩,⟨Z2113,(R Z6755 u82 82),Z2113,Z2113⟩,⟨(R Z2907 u88 88),(R Z7261 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4773 u32 32) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1179 u88 88),(R Z6170 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2302,(R Z6865 u104 104),Z2302,Z2302⟩,⟨Z3099,(R Z7501 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z503,(R (R Z5264 u32 32) u96 96),Z503,Z503⟩,⟨Z1393,(R Z6394 u88 88),Z1393,Z1393⟩,⟨(R u49 Z2509 49),(R Z7052 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),Z7631,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z713,(R (R Z5731 u32 32) u96 96),Z713,Z713⟩,⟨Z1809,Z6592,Z1809,Z1809⟩,⟨(R Z2699 u100 100),Z7162,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3456,Z7784,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z987,Z6040,Z987,Z987⟩,⟨Z2145,Z6783,Z2145,Z2145⟩,⟨(R u113 Z2955 113),(R Z7291 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4870 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R Z6204 u82 82),Z1273,Z1273⟩,⟨Z2347,Z6893,Z2347,Z2347⟩,⟨Z3119,(R Z7523 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),Z5310,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1468,Z6438,Z1468,Z1468⟩,⟨(R u49 Z2543 49),(R Z7089 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),Z7659,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5792 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z6650 u104 104),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2744 113),(R (R Z7188 u82 82) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3505⟩⟩,⟨⟨⟨Z173,Z3817,Z173,Z173⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z6104 u82 82),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2172,(R Z6811 u104 104),Z2172,Z2172⟩,⟨Z3005,Z7367,Z3005,Z3005⟩⟩,⟨⟨Z390,(R (R Z5141 u32 32) u96 96),Z390,Z390⟩,⟨(R u26 Z1296 26),Z6248,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2378,(R Z6915 u82 82),Z2378,Z2378⟩,⟨Z3189,(R Z7553 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5601 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1497,Z6488,Z1497,Z1497⟩,⟨Z2594,Z7112,Z2594,Z2594⟩,⟨(R u127 Z3295 127),(R Z7698 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5811 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1978,(R Z6714 u82 82),Z1978,Z1978⟩,⟨(R u86 Z2797 86),(R (R Z7214 u82 82) u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,Z5968,Z949,Z949⟩,⟨Z2050,Z6742,Z2050,Z2050⟩,⟨Z2872,(R Z7244 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z6140,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u108 Z2269 108),(R Z6841 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3062 127),Z7460,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5209,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z6350 u88 88),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7019 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3219,(R Z7590 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z696,Z5702,Z696,Z696⟩,⟨Z1758,Z6562,Z1758,Z1758⟩,⟨Z2678,Z7137,Z2678,Z2678⟩,⟨Z3395,(R Z7753 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z975,Z6016,Z975,Z975⟩,⟨Z2125,(R Z6760 u82 82),Z2125,Z2125⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7272 u82 82) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4802 u32 32) u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1189,(R (R Z6178 u82 82) u88 88),Z1189,Z1189⟩,⟨Z2326,Z6871,Z2326,Z2326⟩,⟨Z3106,(R (R Z7505 u88 88) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5277 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u12 Z1402 12),Z6404,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u49 Z2515 49),Z7067,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z7636 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z717,(R (R Z5739 u32 32) u96 96),Z717,Z717⟩,⟨(R (R Z1815 u97 97) u100 100),Z6608,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2706 49),Z7171,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,(R Z7820 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,Z6056,Z995,Z995⟩,⟨Z2155,(R Z6794 u88 88),Z2155,Z2155⟩,⟨Z2965,(R Z7310 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z353,(R (R Z4874 u38 38) u102 102),Z353,Z353⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6212 u82 82),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2352,Z6899,Z2352,Z2352⟩,⟨(R u63 Z3140 63),(R Z7528 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z5445 u38 38) u102 102),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1473,Z6450,Z1473,Z1473⟩,⟨(R u49 Z2547 49),(R Z7094 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3262 127),(R Z7670 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5796 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,Z6670,Z1885,Z1885⟩,⟨(R Z2774 u38 38),(R Z7199 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3519⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3830,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u86 Z1052 86),Z6112,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2176 108),Z6818,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3014 u90 90),Z7396,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5145 u32 32) u96 96),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1300 26),Z6264,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2386,(R Z6947 u88 88),Z2386,Z2386⟩,⟨Z3196,(R Z7561 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5607 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1507 26),Z6500,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2621 113),Z7118,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,(R Z7714 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5815 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2016,Z6721,Z2016,Z2016⟩,⟨(R u63 Z2814 63),(R Z7218 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3683,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z960,Z5978,Z960,Z960⟩,⟨Z2102,Z6747,Z2102,Z2102⟩,⟨Z2880,(R (R Z7250 u82 82) u104 104),Z2880,Z2880⟩⟩,⟨⟨(R Z268 u22 22),Z3880,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1154,Z6154,Z1154,Z1154⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6848,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3073,(R Z7489 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z459,(R (R Z5238 u38 38) u102 102),Z459,Z459⟩,⟨Z1375,(R Z6362 u88 88),Z1375,Z1375⟩,⟨(R Z2475 u44 44),(R Z7041 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3223,Z7601,Z3223,Z3223⟩⟩,⟨⟨Z704,(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),Z704,Z704⟩,⟨(R (R Z1762 u97 97) u100 100),Z6572,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2686,(R Z7145 u104 104),Z2686,Z2686⟩,⟨Z3434,Z7764,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z979,Z6025,Z979,Z979⟩,⟨(R Z2133 u97 97),(R Z6765 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2926 49),(R (R Z7277 u82 82) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4853 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z6188 u82 82),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2330,Z6881,Z2330,Z2330⟩,⟨Z3110,(R Z7511 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5281 u38 38) u102 102),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1414 12),Z6410,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2526 113),Z7079,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R Z7645 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,(R (R Z5747 u32 32) u96 96),Z721,Z721⟩,⟨(R u36 Z1822 36),Z6622,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2719 49),(R Z7176 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,(R Z7829 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3774,Z139,Z139⟩,⟨Z1016,Z6068,Z1016,Z1016⟩,⟨(R u108 Z2163 108),(R (R Z6799 u88 88) u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u26 Z2981 26),Z7331,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z365,(R (R Z5062 u32 32) u96 96),Z365,Z365⟩,⟨(R Z1287 u81 81),(R Z6224 u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2360,(R (R Z6903 u82 82) u88 88),Z2360,Z2360⟩,⟨(R u127 Z3154 127),(R Z7536 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R (R Z5458 u32 32) u96 96),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1481,Z6458,Z1481,Z1481⟩,⟨(R u49 Z2551 49),Z7098,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3266 63),Z7677,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5800 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1911,Z6696,Z1911,Z1911⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7205 u82 82) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3847,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1059 86),Z6119,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2182,Z6825,Z2182,Z2182⟩,⟨(R u63 Z3019 63),(R Z7402 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5158 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1304 26),Z6292,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2395 u102 102),(R Z6955 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3203,(R Z7565 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5622 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1535 86),Z6532,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2632 113),Z7122,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,Z7727,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z786 79),Z5851,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2027 u104 104),Z6730,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2834 127),(R Z7226 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,Z5954,Z917,Z917⟩,⟨(R u36 Z2037 36),Z6735,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2847 127),(R (R Z7231 u82 82) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1112 86),Z6126,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2212 u44 44),Z6830,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z7422,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5163 u38 38) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1309 26),Z6312,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2400 u102 102),(R Z6975 u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3212,Z7570,Z3212,Z3212⟩⟩,⟨⟨Z689,Z5649,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6542 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z7128,Z2645,Z2645⟩,⟨Z3328,(R Z7734 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u81 81),Z5992,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2109 u33 33),(R Z6752 u82 82),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2886,(R Z7256 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4757 u32 32) u96 96),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1174,Z6164,Z1174,Z1174⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6860,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3095 u44 44),(R Z7498 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R (R Z5260 u32 32) u96 96),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨Z1389,(R Z6378 u88 88),Z1389,Z1389⟩,⟨(R u108 Z2492 108),(R Z7047 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3228,(R Z7617 u104 104),Z3228,Z3228⟩⟩,⟨⟨Z710,(R (R Z5728 u32 32) u96 96),Z710,Z710⟩,⟨Z1785,Z6586,Z1785,Z1785⟩,⟨(R Z2696 u100 100),(R Z7156 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3452,(R Z7778 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,Z6032,Z984,Z984⟩,⟨Z2142,Z6775,Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R Z7288 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4858 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1236 26),(R Z6198 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2343,Z6890,Z2343,Z2343⟩,⟨Z3115,(R Z7520 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z550 79),Z5289,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6422 u104 104),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7085 u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3255 127),Z7651,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5752 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1831 36),(R Z6640 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2738 113),(R Z7184 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3498,Z7850,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3810,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R (R Z1022 u82 82) u88 88),Z6098,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2168,(R Z6805 u88 88),Z2168,Z2168⟩,⟨Z2997,Z7340,Z2997,Z2997⟩⟩,⟨⟨Z375,(R (R Z5127 u32 32) u96 96),Z375,Z375⟩,⟨(R u26 Z1293 26),Z6242,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2373 u38 38),(R (R Z6910 u82 82) u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3166 127),(R (R Z7549 u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5484,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,Z6482,Z1494,Z1494⟩,⟨(R u113 Z2573 113),Z7108,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3291 127),(R Z7690 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5807 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6708,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2790,(R (R Z7211 u82 82) u88 88),Z2790,Z2790⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3656,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z940 u17 17),Z5960,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u36 Z2047 36),Z6739,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2855,(R Z7237 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z6134,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u108 Z2223 108),Z6838,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3056 127),Z7449,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5175,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,Z6340,Z1362,Z1362⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6994 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3216,(R Z7581 u104 104),Z3216,Z3216⟩⟩,⟨⟨Z693,(R (R Z5660 u32 32) u96 96),Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6556,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2666 36),Z7133,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3380,Z7744,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z972,(R Z6002 u104 104),Z972,Z972⟩,⟨Z2115,(R Z6756 u82 82),Z2115,Z2115⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7262 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z284,(R (R Z4775 u38 38) u102 102),Z284,Z284⟩,⟨(R Z1180 u88 88),(R Z6172 u82 82),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2303,(R Z6866 u104 104),Z2303,Z2303⟩,⟨(R u108 Z3100 108),(R Z7502 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5265 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1394,(R Z6398 u88 88),Z1394,Z1394⟩,⟨(R u49 Z2510 49),(R Z7054 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),Z7632,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z714,(R (R Z5734 u32 32) u96 96),Z714,Z714⟩,⟨(R (R Z1812 u97 97) u100 100),Z6598,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2700,Z7168,Z2700,Z2700⟩,⟨Z3458,Z7793,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,(R Z6046 u88 88),Z988,Z988⟩,⟨Z2146,Z6784,Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R Z7292 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4871 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R (R Z6206 u82 82) u104 104),Z1274,Z1274⟩,⟨Z2348,(R Z6894 u104 104),Z2348,Z2348⟩,⟨Z3124,(R (R Z7524 u88 88) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5432 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1469,Z6440,Z1469,Z1469⟩,⟨(R u49 Z2544 49),(R Z7091 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3259 127),Z7664,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5793 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z6660,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2745 113),(R Z7190 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3506⟩⟩,⟨⟨⟨Z179,Z3823,Z179,Z179⟩,⟨(R (R Z1046 u17 17) u22 22),Z6106,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u108 Z2173 108),Z6814,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3008,Z7369,Z3008,Z3008⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5142 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1297 26),Z6252,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2380,(R Z6916 u82 82),Z2380,Z2380⟩,⟨Z3191,(R Z7554 u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5602 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,Z6490,Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z7115,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3296 127),Z7701,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z758,(R (R Z5812 u38 38) u102 102),Z758,Z758⟩,⟨Z2001,(R Z6717 u88 88),Z2001,Z2001⟩,⟨(R Z2800 u102 102),(R Z7215 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,Z5970,Z950,Z950⟩,⟨(R Z2054 u38 38),Z6744,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2874,(R Z7245 u82 82),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z6142 u104 104),Z1129,Z1129⟩,⟨(R u108 Z2271 108),Z6842,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3063 127),(R Z7473 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),Z5210,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R Z6354 u88 88),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7035,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3220,Z7594,Z3220,Z3220⟩⟩,⟨⟨Z697,(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),Z697,Z697⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6566,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨Z2680,(R Z7138 u104 104),Z2680,Z2680⟩,⟨Z3399,Z7755,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,Z6020,Z976,Z976⟩,⟨Z2128,(R Z6761 u82 82),Z2128,Z2128⟩,⟨Z2912,(R (R Z7274 u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4827 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1192,(R Z6182 u82 82),Z1192,Z1192⟩,⟨Z2327,Z6873,Z2327,Z2327⟩,⟨(R u108 Z3107 108),(R Z7508 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5278 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u12 Z1404 12),Z6406,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2518 49),(R Z7068 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),Z7640,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z718,(R (R Z5740 u32 32) u96 96),Z718,Z718⟩,⟨(R Z1817 u97 97),Z6616,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2707 49),Z7172,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3465,(R Z7821 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,Z6060,Z1004,Z1004⟩,⟨Z2156,(R Z6795 u88 88),Z2156,Z2156⟩,⟨Z2977,(R (R Z7313 u88 88) u104 104),Z2977,Z2977⟩⟩,⟨⟨Z356,(R (R Z4875 u38 38) u102 102),Z356,Z356⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6218 u82 82),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2354,Z6900,Z2354,Z2354⟩,⟨(R u127 Z3151 127),(R Z7529 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z5451,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1478,Z6452,Z1478,Z1478⟩,⟨(R u49 Z2548 49),Z7095,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3263 127),(R Z7671 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5797 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6690,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2775 u22 22),(R (R Z7202 u82 82) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3831,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1053 86),(R Z6114 u88 88),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2177 108),Z6819,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3015 u90 90),Z7397,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z5146 u32 32) u96 96),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1301 26),Z6272,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2387,(R Z6948 u88 88),Z2387,Z2387⟩,⟨Z3199,(R Z7562 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5618 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,(R Z6508 u104 104),Z1510,Z1510⟩,⟨(R u113 Z2622 113),Z7119,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3319,(R Z7715 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5816 u38 38) u102 102),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2022,(R Z6724 u104 104),Z2022,Z2022⟩,⟨(R u63 Z2815 63),(R (R Z7220 u82 82) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨Z35,Z3684,Z35,Z35⟩,⟨Z961,Z5982,Z961,Z961⟩,⟨(R Z2104 u33 33),(R Z6748 u82 82),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2882,(R Z7251 u82 82),Z2882,Z2882⟩⟩,⟨⟨(R Z269 u38 38),Z3881,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1155,Z6156,Z1155,Z1155⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6849 u104 104),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3082,(R Z7490 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u26 Z465 26),Z5244,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1376,(R Z6366 u88 88),Z1376,Z1376⟩,⟨(R Z2476 u44 44),(R Z7042 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3224,Z7604,Z3224,Z3224⟩⟩,⟨⟨Z705,(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),Z705,Z705⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6574 u104 104),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2688,Z7151,Z2688,Z2688⟩,⟨Z3437,Z7765,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z6026,Z980,Z980⟩,⟨(R Z2134 u97 97),Z6767,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2932 49),(R Z7279 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4854 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1205 u22 22),(R Z6190 u82 82),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2331,Z6882,Z2331,Z2331⟩,⟨(R u108 Z3111 108),(R Z7512 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5282 u38 38) u102 102),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1429,Z6412,Z1429,Z1429⟩,⟨(R u113 Z2527 113),Z7081,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z7646,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z722,(R (R Z5748 u32 32) u96 96),Z722,Z722⟩,⟨(R u36 Z1824 36),Z6626,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2727 113),(R Z7177 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3491,(R Z7831 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R (R Z1017 u82 82) u88 88),Z6088,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 Z2164 108),(R Z6800 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u26 Z2984 26),Z7332,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z366,(R (R Z5064 u38 38) u102 102),Z366,Z366⟩,⟨(R u26 Z1289 26),(R Z6226 u82 82),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2361,(R Z6904 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3162 127),(R Z7538 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R (R Z5460 u32 32) u96 96),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1482,Z6460,Z1482,Z1482⟩,⟨(R u113 Z2568 113),(R Z7100 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),Z7685,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5801 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1913,Z6698,Z1913,Z1913⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7206 u82 82) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3848,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,Z6120,Z1063,Z1063⟩,⟨Z2187,Z6826,Z2187,Z2187⟩,⟨(R u63 Z3023 63),(R (R Z7404 u88 88) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5159 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1305 26),(R Z6294 u88 88),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2396 u102 102),(R Z6958 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3208,(R Z7566 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z669,(R (R Z5623 u38 38) u102 102),Z669,Z669⟩,⟨Z1536,Z6534,Z1536,Z1536⟩,⟨(R u113 Z2633 113),Z7124,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,Z7729,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z788 79),Z5863,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2028 u104 104),(R Z6731 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2837 127),(R Z7227 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,Z5957,Z922,Z922⟩,⟨Z2038,Z6736,Z2038,Z2038⟩,⟨(R u127 Z2849 127),(R Z7232 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1122 86),Z6128,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2214 u44 44),(R Z6832 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z7423,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5164 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1311 26),Z6326,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2401,Z6981,Z2401,Z2401⟩,⟨Z3213,(R Z7571 u104 104),Z3213,Z3213⟩⟩,⟨⟨Z690,(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6544 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z7129,Z2647,Z2647⟩,⟨Z3372,Z7735,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u81 81),Z5994,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2110,(R Z6753 u82 82),Z2110,Z2110⟩,⟨Z2896,(R Z7257 u82 82),Z2896,Z2896⟩⟩,⟨⟨Z275,(R (R Z4759 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1176 u88 88),Z6166,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2295,Z6862,Z2295,Z2295⟩,⟨(R Z3096 u44 44),(R Z7499 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5261 u32 32) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1390,(R Z6388 u88 88),Z1390,Z1390⟩,⟨(R u108 Z2493 108),(R Z7049 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3229,Z7627,Z3229,Z3229⟩⟩,⟨⟨Z711,(R (R Z5729 u32 32) u96 96),Z711,Z711⟩,⟨(R Z1791 u33 33),Z6588,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R Z2697 u100 100),(R Z7157 u104 104),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3454,(R Z7779 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z985,(R Z6034 u82 82),Z985,Z985⟩,⟨Z2143,Z6776,Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R Z7289 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4868 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1239 26),(R Z6200 u82 82),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2344,Z6891,Z2344,Z2344⟩,⟨(R u108 Z3116 108),(R Z7521 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z551 79),Z5304,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6434,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2541,(R Z7087 u88 88),Z2541,Z2541⟩,⟨(R u127 Z3256 127),(R Z7653 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5789 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1834 36),(R Z6642 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2739 113),(R Z7185 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3500,Z7851,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3813,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1023,Z6100,Z1023,Z1023⟩,⟨Z2169,Z6806,Z2169,Z2169⟩,⟨Z3002,Z7358,Z3002,Z3002⟩⟩,⟨⟨Z378,(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102),Z378,Z378⟩,⟨(R u26 Z1294 26),Z6244,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2375,(R Z6913 u82 82),Z2375,Z2375⟩,⟨Z3175,(R (R Z7550 u88 88) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5589 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,Z6484,Z1495,Z1495⟩,⟨(R u113 Z2575 113),Z7110,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3292 127),Z7693,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5808 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1923 u97 97),Z6710,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u86 Z2792 86),(R (R Z7212 u82 82) u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u17 17),(R Z5962 u82 82),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u36 Z2048 36),Z6740,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2859,(R Z7239 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u86 Z1126 86) u88 88),Z6136,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨(R u108 Z2224 108),Z6839,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3057 127),Z7450,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),Z5178,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,Z6346,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6997,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3217,Z7584,Z3217,Z3217⟩⟩,⟨⟨Z694,(R (R Z5661 u32 32) u96 96),Z694,Z694⟩,⟨Z1712,Z6558,Z1712,Z1712⟩,⟨(R u36 Z2667 36),Z7134,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3392,Z7747,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z973,(R Z6004 u104 104),Z973,Z973⟩,⟨Z2119,(R (R Z6757 u82 82) u104 104),Z2119,Z2119⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7264 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u86 Z285 86),Z4780,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1181,(R Z6174 u82 82),Z1181,Z1181⟩,⟨Z2312,(R Z6867 u104 104),Z2312,Z2312⟩,⟨Z3101,(R Z7503 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5266 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6402,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨(R u49 Z2511 49),Z7057,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),Z7633,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,(R (R Z5735 u32 32) u96 96),Z715,Z715⟩,⟨(R (R Z1813 u97 97) u100 100),Z6600,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2701 49),Z7169,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3460,Z7795,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,Z6050,Z989,Z989⟩,⟨Z2153,Z6790,Z2153,Z2153⟩,⟨(R u113 Z2958 113),(R Z7307 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4872 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,(R (R Z6208 u82 82) u104 104),Z1277,Z1277⟩,⟨Z2349,Z6895,Z2349,Z2349⟩,⟨(R u63 Z3127 63),(R Z7525 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5434 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1470,Z6446,Z1470,Z1470⟩,⟨(R u49 Z2545 49),(R Z7092 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3260 127),Z7666,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5794 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u36 Z1844 36) u44 44),Z6662,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2750,(R Z7193 u82 82),Z2750,Z2750⟩,Z3510⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3828,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6108,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u108 Z2174 108),Z6815,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3012,Z7376,Z3012,Z3012⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z5143 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1298 26),Z6256,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2381,Z6931,Z2381,Z2381⟩,⟨Z3194,(R Z7555 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5605 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1500,Z6492,Z1500,Z1500⟩,⟨(R u49 Z2598 49),Z7116,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3298 127),Z7702,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5813 u38 38) u102 102),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2002,Z6719,Z2002,Z2002⟩,⟨Z2806,(R Z7216 u82 82),Z2806,Z2806⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z951,Z5972,Z951,Z951⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨Z2875,(R Z7247 u82 82),Z2875,Z2875⟩⟩,⟨⟨Z244,Z3878,Z244,Z244⟩,⟨Z1130,(R Z6144 u104 104),Z1130,Z1130⟩,⟨(R u108 Z2274 108),Z6845,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3068,Z7487,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5211 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R Z6356 u88 88),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7039 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3221,Z7596,Z3221,Z3221⟩⟩,⟨⟨Z702,(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),Z702,Z702⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6568,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2682,Z7142,Z2682,Z2682⟩,⟨Z3432,Z7758,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,Z6022,Z977,Z977⟩,⟨(R Z2130 u97 97),(R Z6762 u82 82),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u49 Z2920 49),(R (R Z7275 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102),Z300,Z300⟩,⟨Z1201,(R Z6184 u82 82),Z1201,Z1201⟩,⟨Z2328,Z6878,Z2328,Z2328⟩,⟨Z3108,(R Z7509 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5279 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 (R u12 Z1408 12) 26),Z6407,(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7071,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3248 127),Z7642,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,(R (R Z5742 u32 32) u96 96),Z719,Z719⟩,⟨(R u36 Z1819 36),Z6618,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2712 49),(R Z7173 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3467,(R Z7822 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,Z6062,Z1005,Z1005⟩,⟨(R Z2159 u44 44),(R Z6796 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u26 Z2978 26),(R Z7317 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z357,Z4888,Z357,Z357⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6220 u82 82),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2355,(R Z6901 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3152 127),(R Z7530 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1479,Z6454,Z1479,Z1479⟩,⟨(R u49 Z2549 49),Z7096,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,(R Z7672 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5798 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6692,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7203 u82 82) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3832,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R Z6116 u88 88),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2178 108),Z6820,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3016 u90 90),(R Z7398 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z5147 u32 32) u96 96),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1302 26),Z6280,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2390,(R Z6949 u88 88),Z2390,Z2390⟩,⟨Z3200,(R Z7563 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5620 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1519 26),Z6522,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2623 113),Z7120,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,(R Z7716 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5824,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2024 u104 104),Z6725,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2821 63),(R Z7223 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3686,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u81 81),Z5984,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2105 u33 33),(R Z6749 u82 82),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2883,(R Z7253 u82 82),Z2883,Z2883⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3882,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1167,Z6158,Z1167,Z1167⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6850,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R Z3092 u44 44),(R Z7491 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),(R (R Z5247 u32 32) u96 96),(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨Z1381,(R Z6368 u88 88),Z1381,Z1381⟩,⟨(R Z2477 u44 44),(R Z7043 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3225,Z7611,Z3225,Z3225⟩⟩,⟨⟨Z706,(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),Z706,Z706⟩,⟨Z1765,(R Z6576 u104 104),Z1765,Z1765⟩,⟨Z2691,(R Z7152 u104 104),Z2691,Z2691⟩,⟨Z3439,Z7767,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3735,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z981,Z6027,Z981,Z981⟩,⟨(R Z2135 u97 97),Z6769,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2940 113),(R Z7280 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4855 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z6192 u82 82),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2338,Z6883,Z2338,Z2338⟩,⟨Z3112,(R (R Z7515 u88 88) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z5283 u38 38) u102 102),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6414,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z7082 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),Z7648,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z723,(R (R Z5749 u32 32) u96 96),Z723,Z723⟩,⟨(R u36 Z1825 36),Z6628,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2731 113),(R Z7178 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3493,(R Z7832 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3795,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6090,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u108 Z2165 108),(R Z6802 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2986,Z7333,Z2986,Z2986⟩⟩,⟨⟨Z368,(R (R Z5091 u32 32) u96 96),Z368,Z368⟩,⟨(R u26 Z1290 26),(R Z6228 u82 82),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2364,(R Z6905 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3163 127),(R (R Z7539 u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R (R Z5461 u32 32) u96 96),Z618,Z618⟩,⟨Z1490,Z6464,Z1490,Z1490⟩,⟨(R u113 Z2569 113),Z7104,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),Z7686,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5802 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6700,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z2781,(R (R Z7207 u82 82) u88 88),Z2781,Z2781⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3849,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),Z6122,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2189,Z6827,Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R Z7405 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5160 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1306 26),Z6298,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2397,Z6970,Z2397,Z2397⟩,⟨Z3209,Z7567,Z3209,Z3209⟩⟩,⟨⟨Z671,(R (R Z5624 u38 38) u102 102),Z671,Z671⟩,⟨(R u86 Z1546 86),Z6536,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2634 113),Z7125,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z7730,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z793 79),Z5870,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2029,Z6732,Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R Z7228 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3652,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,Z5958,Z927,Z927⟩,⟨Z2039,Z6737,Z2039,Z2039⟩,⟨(R u127 Z2850 127),(R Z7235 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6130,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2217 108),Z6835,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3050 127),Z7431,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),Z5166,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z6336,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6985 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3214,Z7576,Z3214,Z3214⟩⟩,⟨⟨Z691,(R (R Z5656 u32 32) u96 96),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6546,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2653 36),(R Z7130 u104 104),(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3375,Z7738,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3704,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,Z5996,Z970,Z970⟩,⟨Z2112,(R Z6754 u82 82),Z2112,Z2112⟩,⟨(R Z2906 u104 104),(R (R Z7258 u82 82) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u86 Z276 86),Z4769,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1177 u88 88),Z6168,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,(R Z6863 u104 104),Z2300,Z2300⟩,⟨(R Z3097 u44 44),(R Z7500 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z492,(R (R Z5262 u32 32) u96 96),Z492,Z492⟩,⟨Z1392,(R Z6390 u88 88),Z1392,Z1392⟩,⟨(R Z2504 u104 104),(R Z7050 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3232 63),Z7629,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z712,(R (R Z5730 u32 32) u96 96),Z712,Z712⟩,⟨Z1808,Z6590,Z1808,Z1808⟩,⟨(R Z2698 u100 100),Z7159,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3455,(R Z7781 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,(R Z6036 u82 82),Z986,Z986⟩,⟨Z2144,Z6778,Z2144,Z2144⟩,⟨(R u113 Z2953 113),(R Z7290 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4869 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1242 26),(R Z6202 u82 82),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2345,Z6892,Z2345,Z2345⟩,⟨(R u108 Z3117 108),(R Z7522 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z555 79),Z5307,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z6436,Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R (R Z7088 u88 88) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),Z7657,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5791 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1837 36),(R Z6644 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2743 113),(R Z7186 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3816,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z6102 u82 82),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2170,Z6808,Z2170,Z2170⟩,⟨Z3003,Z7359,Z3003,Z3003⟩⟩,⟨⟨Z380,(R (R Z5140 u32 32) u96 96),Z380,Z380⟩,⟨(R u26 Z1295 26),Z6246,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2377,(R Z6914 u82 82),Z2377,Z2377⟩,⟨Z3177,(R (R Z7551 u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z643,(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),Z643,Z643⟩,⟨Z1496,Z6486,Z1496,Z1496⟩,⟨(R Z2593 u82 82),(R Z7111 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3293 127),Z7694,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5810 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z6713,Z1977,Z1977⟩,⟨(R u86 Z2794 86),(R (R Z7213 u82 82) u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,(R Z5964 u82 82),Z948,Z948⟩,⟨(R u36 Z2049 36),(R Z6741 u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2871,(R (R Z7241 u82 82) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z6138,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2241,Z6840,Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z7458,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),Z5187,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,Z6348,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7018 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3218,Z7587,Z3218,Z3218⟩⟩,⟨⟨Z695,(R (R Z5679 u38 38) u102 102),Z695,Z695⟩,⟨(R (R Z1737 u33 33) u38 38),Z6560,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2669,Z7136,Z2669,Z2669⟩,⟨Z3394,(R Z7751 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,Z6008,Z974,Z974⟩,⟨Z2121,(R Z6758 u82 82),Z2121,Z2121⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7269 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u86 Z287 86),Z4781,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1188,(R Z6176 u82 82),Z1188,Z1188⟩,⟨Z2318,(R Z6868 u104 104),Z2318,Z2318⟩,⟨(R u108 Z3105 108),(R Z7504 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5267 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),Z6403,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2514 49),Z7065,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),Z7634,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z716,(R (R Z5737 u32 32) u96 96),Z716,Z716⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6604 u104 104),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2705 49),Z7170,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3462,(R Z7802 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,Z6054,Z990,Z990⟩,⟨Z2154,Z6792,Z2154,Z2154⟩,⟨Z2961,(R Z7308 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z349,(R (R Z4873 u38 38) u102 102),Z349,Z349⟩,⟨Z1280,(R Z6210 u82 82),Z1280,Z1280⟩,⟨Z2351,Z6898,Z2351,Z2351⟩,⟨(R u63 Z3128 63),(R Z7527 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u12 Z579 12),Z5440,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1471,Z6448,Z1471,Z1471⟩,⟨(R u49 Z2546 49),(R Z7093 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3261 127),(R Z7669 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5795 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z6664,Z1871,Z1871⟩,⟨Z2753,(R (R Z7195 u82 82) u104 104),Z2753,Z2753⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3829,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1051 86),Z6110,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2175 108),Z6817,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3013 u90 90),(R Z7380 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5144 u32 32) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1299 26),Z6260,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2384,Z6945,Z2384,Z2384⟩,⟨Z3195,(R Z7556 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5606 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1506 26),Z6494,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2610 49),Z7117,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R Z3316 u96 96),Z7704,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5814 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2015,Z6720,Z2015,Z2015⟩,⟨(R u63 Z2808 63),(R Z7217 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z952,(R Z5974 u88 88),Z952,Z952⟩,⟨Z2084,Z6746,Z2084,Z2084⟩,⟨Z2878,(R Z7248 u82 82),Z2878,Z2878⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1135,Z6148,Z1135,Z1135⟩,⟨(R u108 Z2280 108),Z6847,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3071,Z7488,Z3071,Z3071⟩⟩,⟨⟨Z455,(R (R Z5236 u32 32) u96 96),Z455,Z455⟩,⟨Z1371,(R Z6358 u88 88),Z1371,Z1371⟩,⟨Z2454,(R Z7040 u82 82),Z2454,Z2454⟩,⟨Z3222,(R Z7598 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z703,(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),Z703,Z703⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6570,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨Z2684,Z7144,Z2684,Z2684⟩,⟨Z3433,Z7763,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z978,Z6024,Z978,Z978⟩,⟨(R Z2131 u97 97),(R Z6763 u82 82),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u49 Z2921 49),(R (R Z7276 u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4852 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z6186 u82 82),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2329,Z6880,Z2329,Z2329⟩,⟨(R u108 Z3109 108),(R Z7510 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z512,(R (R Z5280 u38 38) u102 102),Z512,Z512⟩,⟨(R u26 (R u12 Z1410 12) 26),Z6408,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨(R u113 Z2525 113),Z7072,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),Z7643,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,(R (R Z5743 u32 32) u96 96),Z720,Z720⟩,⟨(R u36 Z1821 36),Z6620,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2718 49),(R (R Z7174 u82 82) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3488,(R Z7827 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,Z6066,Z1006,Z1006⟩,⟨(R Z2160 u44 44),(R Z6797 u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u26 Z2980 26),(R Z7319 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z359,Z4902,Z359,Z359⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6222 u82 82),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2358,(R Z6902 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R (R Z7532 u88 88) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z5457 u32 32) u96 96),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1480,Z6456,Z1480,Z1480⟩,⟨(R u49 Z2550 49),Z7097,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),Z7675,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5799 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6694,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7204 u82 82) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3845,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),Z6118,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2181,(R Z6822 u104 104),Z2181,Z2181⟩,⟨(R Z3017 u90 90),(R Z7401 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z406,(R (R Z5157 u38 38) u102 102),Z406,Z406⟩,⟨(R u26 Z1303 26),Z6290,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2393,(R (R Z6952 u88 88) u104 104),Z2393,Z2393⟩,⟨Z3201,(R Z7564 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5621 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1534 86),Z6524,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2624 113),(R Z7121 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3321,(R Z7717 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z767 15),Z5843,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2025 u104 104),Z6727,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2826 63),(R Z7224 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3694,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z965 u81 81),Z5988,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2107 u33 33),(R (R Z6750 u82 82) u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2884,(R Z7254 u82 82),Z2884,Z2884⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3885,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1168,Z6160,Z1168,Z1168⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6853,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3093,(R (R Z7494 u88 88) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5249 u38 38) u102 102),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1382,(R Z6370 u88 88),Z1382,Z1382⟩,⟨Z2478,(R Z7044 u82 82),Z2478,Z2478⟩,⟨Z3226,(R Z7614 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z708,(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),Z708,Z708⟩,⟨(R u36 Z1770 36),Z6578,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2694 u100 100),(R Z7154 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3445,Z7768,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3745,Z88,Z88⟩,⟨Z982,Z6028,Z982,Z982⟩,⟨Z2136,Z6770,Z2136,Z2136⟩,⟨(R u113 Z2943 113),(R Z7282 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4856 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z6194 u82 82),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2340,(R Z6884 u82 82),Z2340,Z2340⟩,⟨(R u108 Z3113 108),(R Z7518 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5284 u38 38) u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6416,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R Z7083 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z7649,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5750 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1828 36),(R Z6632 u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2732 113),(R Z7179 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3495,Z7839,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3799,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨(R (R Z1019 u82 82) u88 88),Z6092,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u108 Z2166 108),(R Z6803 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2992,Z7334,Z2992,Z2992⟩⟩,⟨⟨Z369,(R (R Z5116 u32 32) u96 96),Z369,Z369⟩,⟨(R u26 Z1291 26),(R Z6230 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2367,(R Z6906 u82 82),Z2367,Z2367⟩,⟨(R u127 Z3164 127),(R (R Z7546 u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5462 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1491,(R Z6466 u104 104),Z1491,Z1491⟩,⟨(R u113 Z2570 113),Z7106,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),Z7687,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5805 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6704,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u86 Z2783 86),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3854,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u86 Z1110 86),Z6123,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2210 u44 44),Z6828,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3025 63),(R Z7409 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z5161 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1307 26),Z6302,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2398 u102 102),Z6971,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3210,Z7568,Z3210,Z3210⟩⟩,⟨⟨Z676,Z5627,Z676,Z676⟩,⟨(R (R Z1549 u90 90) u96 96),Z6538,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2635 113),Z7126,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,Z7731,Z3326,Z3326⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5882,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u36 Z2035 36),Z6733,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2841 127),(R Z7229 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35731 ok35731)
