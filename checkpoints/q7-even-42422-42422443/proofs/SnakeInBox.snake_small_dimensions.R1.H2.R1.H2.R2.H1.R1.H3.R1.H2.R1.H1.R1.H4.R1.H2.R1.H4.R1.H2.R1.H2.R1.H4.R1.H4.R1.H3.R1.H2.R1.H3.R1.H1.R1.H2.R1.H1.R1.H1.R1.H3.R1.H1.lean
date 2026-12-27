import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s19328 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1116992771199516712) (lf 155655) (lf 155655)) (node (lf 134152566751380) (lf 127555697705016) (lf 134152566751380) (lf 134152566751380)) (lf 16040911015) (lf 3539287)) (node (node (lf 9731956873) (lf 1116991671688036404) (lf 9731956873) (lf 9731956873)) (node (lf 11953832472922519257092) (lf 9003056064037875679324) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 68727597867093) (lf 1080971122617221136)) (node (node (lf 972878685320429704) (lf 963882476215369804) (lf 972878685320429704) (lf 972878685320429704)) (lf 51132995624981) (lf 8389615707) (lf 1080971125167358006)) (node (node (lf 126456052375686) (lf 107762072190996) (lf 126456052375686) (lf 126456052375686)) (lf 68725718605909) (lf 3457297) (lf 1117015865977405536))) (node (node (node (lf 1613957) (lf 123151745351720) (lf 1613957) (lf 1613957)) (node (lf 1107986125593821334) (lf 1900648) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 136355549880550) (lf 3162467)) (node (node (lf 14161240211) (lf 9150593965840568942644) (lf 14161240211) (lf 14161240211)) (lf 48933166964745) (lf 1135041812513980596) (lf 107214061027368)) (node (node (lf 1279072873855819802) (lf 9150666047623862812768) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 12618104419557713690646) (lf 141304224719069) (lf 927848738507571264)) (node (node (lf 1917114) (lf 9003001981259928535060) (lf 1917114) (lf 1917114)) (lf 139103322218715) (lf 3326245) (lf 8855247882485865283600))) (node (node (node (lf 9740205138888510980100) (lf 138546787287080) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16711622839) (lf 120959433146436) (lf 16711622839) (lf 16711622839)) (lf 7449927759) (lf 3424633)) (node (node (lf 1237015) (lf 105558754000960) (lf 1237015) (lf 1237015)) (lf 5167996997) (lf 66528306077785) (lf 107214061240366)) (node (node (lf 1319067) (lf 7748461248061741924360) (lf 1319067) (lf 1319067)) (lf 66526426882121) (lf 2105583) (lf 138551552344136)) (node (node (lf 12886327440) (lf 127554489745446) (lf 12886327440) (lf 12886327440)) (lf 1585320401323098144) (lf 3522875) (lf 981870486713860124))) (node (node (node (lf 3154255887) (lf 927837186387722286) (lf 3154255887) (lf 3154255887)) (node (lf 175930450911288) (lf 9002956972751445442630) (lf 175930450911288) (lf 175930450911288)) (lf 140753663541480) (lf 3506559)) (node (node (lf 14563860617) (lf 119852807913544) (lf 14563860617) (lf 14563860617)) (lf 130855776895118) (lf 141303956283609) (lf 107214463991860)) (node (node (lf 12953329821) (lf 9002956938666584981512) (lf 12953329821) (lf 12953329821)) (lf 121510733439179) (lf 17249050873) (lf 117660831105108)) (node (node (lf 1089973376486105234) (lf 118759604551736) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 1925351) (lf 3539273) (lf 9298275991627431346204)))) (node (node (node (node (lf 1204359) (lf 1116994970222805032) (lf 1204359) (lf 1204359)) (node (lf 11437512781245968695334) (lf 8560262128882793775160) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 9076870068535266164902) (lf 3473755)) (node (node (lf 1319057) (lf 9298077846437966217268) (lf 1319057) (lf 1319057)) (lf 112163408068740) (lf 13724918087124272185396) (lf 878301993364799516)) (node (node (lf 6107144219) (lf 1117004865827668044) (lf 6107144219) (lf 6107144219)) (lf 51133264076821) (lf 16980599019) (lf 107214866546746)) (node (node (lf 7046766631) (lf 8560172037099036901396) (lf 7046766631) (lf 7046766631)) (lf 53332555767885) (lf 3293461) (lf 1135043458626453624))) (node (node (node (lf 9597689991) (lf 112155823800360) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136309) (lf 120960775323736) (lf 66524279136309) (lf 66524279136309)) (lf 16846250187) (lf 3342697)) (node (node (lf 46732801187861) (lf 9298276004821570879540) (lf 46732801187861) (lf 46732801187861)) (lf 57729259970569) (lf 8121147447) (lf 107215269134376)) (node (node (lf 14832345243) (lf 7748299118475156291592) (lf 14832345243) (lf 14832345243)) (lf 135804116066455) (lf 140754468946140) (lf 1008913531800387648)) (node (node (lf 1360147563759845390) (lf 7305739406784581795878) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 139103053766813) (lf 3506479) (lf 837748701165731856))) (node (node (node (lf 79174032212100) (lf 1080983764853276712) (lf 79174032212100) (lf 79174032212100)) (node (lf 16711688377) (lf 8117513256112264724548) (lf 16711688377) (lf 16711688377)) (lf 16175194319) (lf 3187075)) (node (node (lf 1237127) (lf 1116998268757803072) (lf 1237127) (lf 1237127)) (lf 13758980293) (lf 113643749955258445950943320) (lf 963877534318641198)) (node (node (lf 1269903) (lf 127552476479496) (lf 1269903) (lf 1269903)) (lf 66526963769417) (lf 140754267586798) (lf 981896882039767116)) (node (node (lf 131954281660560) (lf 101167015591986) (lf 131954281660560) (lf 131954281660560)) (lf 141302345474265) (lf 3440961) (lf 1134992876326158364))) (node (node (node (lf 11745239183) (lf 1116988373153251374) (lf 11745239183) (lf 11745239183)) (node (lf 17248559289) (lf 134153975529546) (lf 17248559289) (lf 17248559289)) (lf 7718199347) (lf 878297594512916496)) (node (node (lf 14563942549) (lf 138546787287112) (lf 14563942549) (lf 14563942549)) (lf 50033618231379) (lf 136905641107641) (lf 1080971125033140276)) (node (node (lf 1843361) (lf 7231925398996240449556) (lf 1843361) (lf 1843361)) (lf 138003407855771) (lf 17249018097) (lf 136352529055828)) (node (node (lf 3557187605) (lf 107764488110136) (lf 3557187605) (lf 3557187605)) (lf 1925315) (lf 3457359) (lf 819754091852234792)))) (node (node (node (node (lf 4630585349) (lf 1080969471201902632) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669491) (lf 120959433146436) (lf 135802102669491) (lf 135802102669491)) (lf 62129453998121) (lf 3318163)) (node (node (lf 5570453523) (lf 1008905279020630068) (lf 5570453523) (lf 5570453523)) (lf 47834058006599) (lf 139104664576181) (lf 927848736091652124)) (node (node (lf 14698127515) (lf 1117010363385823316) (lf 14698127515) (lf 14698127515)) (lf 64327672045637) (lf 16846315707) (lf 963877535123947578)) (node (node (lf 3825541129) (lf 115458653700116) (lf 3825541129) (lf 3825541129)) (lf 53332555702301) (lf 3490077) (lf 79170474672144))) (node (node (node (lf 11208351879) (lf 1080977167783411752) (lf 11208351879) (lf 11208351879)) (node (lf 35737953542185) (lf 134155183489116) (lf 35737953542185) (lf 35737953542185)) (lf 1024113) (lf 3441009)) (node (node (lf 10537312403) (lf 1080963973643829302) (lf 10537312403) (lf 10537312403)) (lf 50033081294923) (lf 16712130743) (lf 117660831105064)) (node (node (lf 990879889489084564) (lf 7231871349203642138632) (lf 990879889489084564) (lf 990879889489084564)) (lf 1108004270018969750) (lf 1056887) (lf 112163272884296)) (node (node (lf 11745419407) (lf 118758396592166) (lf 11745419407) (lf 11745419407)) (lf 139103053652125) (lf 3359031) (lf 1134986279256653840))) (node (node (node (lf 13758603397) (lf 1135030259721961512) (lf 13758603397) (lf 13758603397)) (node (lf 1414197357163462682) (lf 9003002007648207601732) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 16040911055) (lf 3416479)) (node (node (lf 14429642899) (lf 981890277923520576) (lf 14429642899) (lf 14429642899)) (lf 61028197556295) (lf 113643749955258445145505848) (lf 1116999921649516590)) (node (node (lf 2214830097) (lf 9002893888271801679880) (lf 2214830097) (lf 2214830097)) (lf 16711950553) (lf 8658067553) (lf 1135019269370642508)) (node (node (lf 11289920813158069854226) (lf 120958225186866) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 140752589652128) (lf 3547567) (lf 8043645193033766928412))) (node (node (node (lf 13892968591) (lf 864790089333997620) (lf 13892968591) (lf 13892968591)) (node (lf 680003) (lf 127557442535506) (lf 680003) (lf 680003)) (lf 16443662515) (lf 878307490117713936)) (node (node (lf 12416458889) (lf 1117012562409111624) (lf 12416458889) (lf 12416458889)) (lf 981902380672499858) (lf 136904835801273) (lf 878307492667850806)) (node (node (lf 160532187643908) (lf 7231952420594004721684) (lf 160532187643908) (lf 160532187643908)) (lf 1126020867820175514) (lf 17248952513) (lf 1080981571400237142)) (node (node (lf 7852171285) (lf 9002893914660080746552) (lf 7852171285) (lf 7852171285)) (lf 15638241477) (lf 3293523) (lf 1008905279020367912)))) (node (node (node (node (lf 1122437) (lf 113254932742184) (lf 1122437) (lf 1122437)) (node (lf 828762948696850582) (lf 120959835799626) (lf 828762948696850582) (lf 828762948696850582)) (lf 136905372803301) (lf 3473761)) (node (node (lf 14161191059) (lf 8265105214304626065460) (lf 14161191059) (lf 14161191059)) (lf 1035945575395639430) (lf 139104664461493) (lf 1008913529384468508)) (node (node (lf 981886983818403986) (lf 1117024657037197396) (lf 981886983818403986) (lf 981886983818403986)) (lf 102762974726248130400632852) (lf 9298289549712696230074) (lf 1116999922454822970)) (node (node (lf 15772115119) (lf 8117513229723985657876) (lf 15772115119) (lf 15772115119)) (lf 68725718556701) (lf 3178789) (lf 783705505637187600))) (node (node (node (lf 13356032135) (lf 119852807913512) (lf 13356032135) (lf 13356032135)) (node (lf 106115288719541) (lf 111063828348996) (lf 106115288719541) (lf 106115288719541)) (lf 1957999) (lf 3539313)) (node (node (lf 12147990677) (lf 1116992771199762486) (lf 12147990677) (lf 12147990677)) (lf 1053955576194228418) (lf 16577650871) (lf 138551552344104)) (node (node (lf 221207) (lf 9002758780282980319240) (lf 221207) (lf 221207)) (lf 48934106603593) (lf 974959) (lf 119859854393416)) (node (node (lf 12953444497) (lf 7748515307749944885286) (lf 12953444497) (lf 12953444497)) (lf 1135028616763637916) (lf 3359035) (lf 1134986279256752144))) (node (node (node (lf 13691486352) (lf 810743595270570030) (lf 13691486352) (lf 13691486352)) (node (lf 16845856923) (lf 118760544075846) (lf 16845856923) (lf 16845856923)) (lf 7584211049) (lf 3383707)) (node (node (lf 10134659209) (lf 112155823800392) (lf 10134659209) (lf 10134659209)) (lf 1504262753983447054) (lf 136905775456473) (lf 878307492533633076)) (node (node (lf 6509830161) (lf 115457848393736) (lf 6509830161) (lf 6509830161)) (lf 67626072694859) (lf 8658034753) (lf 1008919579315667022)) (node (node (lf 133603213631667) (lf 134152364916786) (lf 133603213631667) (lf 133603213631667)) (lf 1892581) (lf 3293509) (lf 1134992876326420508))) (node (node (node (lf 149534722342920) (lf 98961684234292) (lf 149534722342920) (lf 149534722342920)) (node (lf 1728707) (lf 134155183489116) (lf 1728707) (lf 1728707)) (lf 16846315699) (lf 107212048072720)) (node (node (lf 828750302433935496) (lf 1117024657037197384) (lf 828750302433935496) (lf 828750302433935496)) (lf 64327403610195) (lf 9187586568371679461560) (lf 107214598209590)) (node (node (lf 100617059360903) (lf 9002839851673342902292) (lf 100617059360903) (lf 100617059360903)) (lf 53332555817037) (lf 3211529) (lf 1080983770423492698)) (node (node (lf 134702322573461) (lf 8560181064089500958776) (lf 134702322573461) (lf 134702322573461)) (lf 16577798375) (lf 3408215) (lf 864791188308672552))))) (node (node (node (node (node (lf 1106053) (lf 102259413696552) (lf 1106053) (lf 1106053)) (node (lf 134152768102548) (lf 134152767569976) (lf 134152768102548) (lf 134152768102548)) (lf 16577781959) (lf 3359067)) (node (node (lf 1187983) (lf 1135006070465953844) (lf 1187983) (lf 1187983)) (lf 11953868501719538221060) (lf 68727597867061) (lf 1116999919636250640)) (node (node (lf 972878685320413320) (lf 981896874993287244) (lf 972878685320413320) (lf 972878685320413320)) (lf 64327135158341) (lf 8389615675) (lf 1116999922186387510)) (node (node (lf 1035927981531652230) (lf 7748515297854340235284) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 51133398294557) (lf 3490065) (lf 1135030264486920288))) (node (node (node (lf 13221666949) (lf 131948912115752) (lf 13221666949) (lf 13221666949)) (node (lf 1515577) (lf 1998964) (lf 1515577) (lf 1515577)) (lf 136355549880548) (lf 3309923)) (node (node (lf 14161436819) (lf 9298167918430513791028) (lf 14161436819) (lf 14161436819)) (lf 57729259986953) (lf 1135043461982748852) (lf 107214463729704)) (node (node (lf 1279072873654468628) (lf 9298276029010826690656) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 119311441748119) (lf 1153060609606975708) (lf 107215269298240)) (node (node (lf 15704998062) (lf 9003056024455457079316) (lf 15704998062) (lf 15704998062)) (lf 123709890977949) (lf 3162407) (lf 9150395787665754980368))) (node (node (node (lf 9740205152082650513412) (lf 1080981565829988392) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953526453) (lf 127556503011396) (lf 12953526453) (lf 12953526453)) (lf 7449731119) (lf 3449251)) (node (node (lf 3691175955) (lf 981890277923422272) (lf 3691175955) (lf 3691175955)) (lf 6241755211) (lf 66528306077753) (lf 918841538044854318)) (node (node (lf 1319063) (lf 8560117987306438590472) (lf 1319063) (lf 1319063)) (lf 53332287332425) (lf 2056439) (lf 927853686511222860)) (node (node (lf 16107700398) (lf 134151559610406) (lf 16107700398) (lf 16107700398)) (lf 12987084341976316444704) (lf 3350935) (lf 1008892084880736284))) (node (node (node (lf 5301739535) (lf 963865983540953134) (lf 5301739535) (lf 5301739535)) (node (lf 1441222253865271328) (lf 115462277578826) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 1990771) (lf 3539327)) (node (node (lf 14564139159) (lf 123151745450056) (lf 14564139159) (lf 14564139159)) (lf 130855776862350) (lf 141303956283577) (lf 963877534721294388)) (node (node (lf 15100813469) (lf 7231871355800711905300) (lf 15100813469) (lf 15100813469)) (lf 138003542139091) (lf 17249050865) (lf 119859854393428)) (node (node (lf 1089973376620322962) (lf 120958627840056) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1990887) (lf 3359055) (lf 95662343831592)))) (node (node (node (node (lf 1597575) (lf 105557948629032) (lf 1597575) (lf 1597575)) (node (lf 11437512781245968695318) (lf 9003056044246666379320) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 1908841) (lf 3490139)) (node (node (lf 1204243) (lf 8855364995867386429492) (lf 1204243) (lf 1204243)) (lf 125357547602052) (lf 13724936101522781667380) (lf 878307490923020316)) (node (node (lf 6107389979) (lf 1135019264605585484) (lf 6107389979) (lf 6107389979)) (lf 64327403610181) (lf 16980599003) (lf 918841538850160698)) (node (node (lf 31338833174537) (lf 9002893894868871446548) (lf 31338833174537) (lf 31338833174537)) (lf 68725987057749) (lf 3326229) (lf 6641530507245635469328))) (node (node (node (lf 10134560903) (lf 1080976068271767592) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558569) (lf 127557845188696) (lf 35737953558569) (lf 35737953558569)) (lf 2056427) (lf 3244397)) (node (node (lf 10182981046450943836164) (lf 864791188845625398) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 57730333745161) (lf 7986667575) (lf 13086818344)) (node (node (lf 10805813397) (lf 9002677715489687502856) (lf 10805813397) (lf 10805813397)) (lf 1108004270019068102) (lf 139105000128732) (lf 1080971125838446656)) (node (node (lf 1433767) (lf 101166210285606) (lf 1433767) (lf 1433767)) (lf 139103322218701) (lf 3162419) (lf 864770298124697616))) (node (node (node (lf 10537279621) (lf 1117012562409111592) (lf 10537279621) (lf 10537279621)) (node (lf 1116998273120780468) (lf 9002956971651933814852) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 16175194287) (lf 3219847)) (node (node (lf 1499287) (lf 1135012667535720512) (lf 1499287) (lf 1499287)) (lf 14832738507) (lf 113643749955258445950943288) (lf 981891932828155950)) (node (node (lf 1237135) (lf 7305793433487435923464) (lf 1237135) (lf 1237135)) (lf 136904298930391) (lf 2105473) (lf 1008918479804039244)) (node (node (lf 16107700368) (lf 101167015591986) (lf 16107700368) (lf 16107700368)) (lf 140752589652184) (lf 3473729) (lf 810733699665920028))) (node (node (node (lf 13892722831) (lf 7084369478396991160372) (lf 13892722831) (lf 13892722831)) (node (lf 140750441873568) (lf 8117513259410799607882) (lf 140750441873568) (lf 140750441873568)) (lf 16577896691) (lf 878300893047848976)) (node (node (lf 12416360585) (lf 1008923970718318664) (lf 12416360585) (lf 12416360585)) (lf 102158438002440724053245970) (lf 141303956185305) (lf 1116999922052169780)) (node (node (lf 15100813457) (lf 7305712375291212873748) (lf 15100813457) (lf 15100813457)) (lf 1126020867820241098) (lf 17249018081) (lf 138551552344148)) (node (node (lf 7852171315) (lf 7748515317645549535288) (lf 7852171315) (lf 7852171315)) (lf 1990851) (lf 3490127) (lf 864790088797028392)))) (node (node (node (node (lf 172037) (lf 1116998268757737512) (lf 172037) (lf 172037)) (node (lf 135802102669479) (lf 134153572876356) (lf 135802102669479) (lf 135802102669479)) (lf 66527500509225) (lf 3375457)) (node (node (lf 10134659219) (lf 1080962874132299828) (lf 10134659219) (lf 10134659219)) (lf 1035945575865442498) (lf 139104933028069) (lf 107212853379100)) (node (node (lf 12550627475) (lf 1080983764853276756) (lf 12550627475) (lf 12550627475)) (lf 51132995510293) (lf 16846250203) (lf 981891933633462330)) (node (node (lf 7046897705) (lf 127553281785876) (lf 7046897705) (lf 7046897705)) (lf 68725987057693) (lf 3522845) (lf 1080943082922639376))) (node (node (node (lf 13355835527) (lf 1117005965339246632) (lf 13355835527) (lf 13355835527)) (node (lf 66524816023605) (lf 134155988795496) (lf 66524816023605) (lf 66524816023605)) (lf 925773) (lf 3457393)) (node (node (lf 12147925139) (lf 1116992771199664182) (lf 12147925139) (lf 12147925139)) (lf 58829979639883) (lf 16577880279) (lf 119859854393384)) (node (node (lf 270363) (lf 7305658325498614562824) (lf 270363) (lf 270363)) (lf 1108003719927611542) (lf 1056879) (lf 113262784528456)) (node (node (lf 16040452263) (lf 120957419880486) (lf 16040452263) (lf 16040452263)) (lf 1135030266232520908) (lf 3408183) (lf 918813494458548240))) (node (node (node (lf 10470162564) (lf 1117024657037197352) (lf 10470162564) (lf 10470162564)) (node (lf 172631513325594) (lf 9003056050843736145988) (lf 172631513325594) (lf 172631513325594)) (lf 16040911023) (lf 3441021)) (node (node (lf 12282159239) (lf 1080969471202066496) (lf 12282159239) (lf 12282159239)) (lf 61028197556239) (lf 113643749955257345633878072) (lf 1135014320159031342)) (node (node (lf 4362346525) (lf 108860778528776) (lf 4362346525) (lf 4362346525)) (lf 136354476007638) (lf 8658067521) (lf 113262784577614)) (node (node (lf 102816619602099) (lf 134152364916786) (lf 102816619602099) (lf 102816619602099)) (lf 140752589619360) (lf 3178821) (lf 85767544700956))) (node (node (node (lf 927837190414786694) (lf 864790090139303988) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1614019) (lf 134154512400466) (lf 1614019) (lf 1614019)) (lf 16577880275) (lf 107212047974416)) (node (node (lf 14563942537) (lf 1080987063388209224) (lf 14563942537) (lf 14563942537)) (lf 1089988771729391762) (lf 9445854497302812360920) (lf 107214598111286)) (node (node (lf 30239724216359) (lf 101165002326036) (lf 30239724216359) (lf 30239724216359)) (lf 1126020317460381850) (lf 17248821441) (lf 1117010368419266646)) (node (node (lf 11363716797751741530132) (lf 108863999754296) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 16443547845) (lf 3424597) (lf 1080962874132037672)))) (node (node (node (node (lf 10000343173) (lf 5637734440) (lf 10000343173) (lf 10000343173)) (node (lf 1107986675685277862) (lf 1720402) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1117024664621465828) (lf 3490145)) (node (node (lf 12013723795) (lf 9150548929844295155764) (lf 12013723795) (lf 12013723795)) (lf 48933166964805) (lf 1135043461982863588) (lf 1080971123422527516)) (node (node (lf 1286173) (lf 1135039055815114836) (lf 1286173) (lf 1286173)) (lf 102762974726248130400518164) (lf 8389566557) (lf 1135014320964337722)) (node (node (lf 1523886) (lf 9002956945263654748180) (lf 1523886) (lf 1523886)) (lf 68725718491165) (lf 3227941) (lf 810727102596153360))) (node (node (node (lf 7305658333200028598407) (lf 123151745450024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416639157) (lf 8117477227315245695044) (lf 12416639157) (lf 12416639157)) (lf 7584211023) (lf 3277173)) (node (node (lf 12147925125) (lf 864793388674187322) (lf 12147925125) (lf 12147925125)) (lf 1053962173263995074) (lf 9150697582724241866934) (lf 878300895061114926)) (node (node (lf 221199) (lf 9002812823478508863496) (lf 221199) (lf 221199)) (lf 66526426882133) (lf 1720445434587955310) (lf 123158389325896)) (node (node (lf 16174817455) (lf 8560172046994641551398) (lf 16174817455) (lf 16174817455)) (lf 1135030266232406172) (lf 3391803) (lf 85766739132444))) (node (node (node (lf 13691486340) (lf 9150395804158429397038) (lf 13691486340) (lf 13691486340)) (node (lf 137451504287898) (lf 120959567364166) (lf 137451504287898) (lf 137451504287898)) (lf 1657395039200723048) (lf 3408255)) (node (node (lf 12416376981) (lf 1080976068271767624) (lf 12416376981) (lf 12416376981)) (lf 113813078204559) (lf 136905775456441) (lf 107214463893556)) (node (node (lf 6510092321) (lf 118756383326216) (lf 6510092321) (lf 6510092321)) (lf 12765696388745191374922) (lf 8657969249) (lf 1080977173353726030)) (node (node (lf 837769598330101906) (lf 9002983983354093436978) (lf 837769598330101906) (lf 837769598330101906)) (lf 1925349) (lf 3342661) (lf 1080949679992766492))) (node (node (node (lf 149535729000462) (lf 963869282075738164) (lf 149535729000462) (lf 149535729000462)) (node (lf 1613893) (lf 134155988795496) (lf 1613893) (lf 1613893)) (lf 16309182643) (lf 963877532305375248)) (node (node (lf 972865490509791368) (lf 1135039055815114824) (lf 972865490509791368) (lf 972865490509791368)) (lf 48933972369429) (lf 9445854497302006923448) (lf 963877534855512118)) (node (node (lf 127005875364007) (lf 1212436) (lf 127005875364007) (lf 127005875364007)) (lf 68725987057755) (lf 3326217) (lf 1117012567442522202)) (node (node (lf 101167217918100) (lf 9002902921859335503928) (lf 101167217918100) (lf 101167217918100)) (lf 15638257863) (lf 3424599) (lf 100060390408232))))) (node (node (node (node (node (lf 1204357) (lf 102260219002920) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 8560235107285029503032) (lf 1499191) (lf 1499191)) (lf 16577781927) (lf 3391835)) (node (node (lf 10805715081) (lf 918833285667848244) (lf 10805715081) (lf 10805715081)) (lf 11953868503918561476612) (lf 66528305913909) (lf 1135014318145765392)) (node (node (lf 1269787) (lf 1008918473160163404) (lf 1269787) (lf 1269787)) (lf 46734814781461) (lf 8255135803) (lf 1135014320695902262)) (node (node (lf 3825541159) (lf 7969876226739257507860) (lf 3825541159) (lf 3825541159)) (lf 51133398229021) (lf 3522833) (lf 1117024662070427760))) (node (node (node (lf 2617319431) (lf 136347495497768) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558581) (lf 120960372670546) (lf 35737953558581) (lf 35737953558581)) (lf 876619) (lf 3178857)) (node (node (lf 7748434236364146507923) (lf 9150666023434607001652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 57730333745221) (lf 2023543) (lf 107214597963816)) (node (node (lf 1279072873855819796) (lf 6567707497755597504520) (lf 1279072873855819796) (lf 1279072873855819796)) (lf 135804250415303) (lf 140754468946164) (lf 963877535526600768)) (node (node (lf 1433647) (lf 101166210285606) (lf 1433647) (lf 1433647)) (lf 139103053766861) (lf 3359023) (lf 9297969740255699828752))) (node (node (node (lf 9731907719) (lf 1117010363385823272) (lf 9731907719) (lf 9731907719)) (node (lf 136902151184565) (lf 134153572876356) (lf 136902151184565) (lf 136902151184565)) (lf 16175194347) (lf 3506553)) (node (node (lf 5838921751) (lf 1008911876090298432) (lf 5838921751) (lf 5838921751)) (lf 6241755205) (lf 66528305946681) (lf 927848737299611694)) (node (node (lf 1319055) (lf 9002839845076273135624) (lf 1319055) (lf 1319055)) (lf 66526963769429) (lf 2056431) (lf 112163272949836)) (node (node (lf 16107552912) (lf 9002956955159259398182) (lf 16107552912) (lf 16107552912)) (lf 1585337444088905760) (lf 3375425) (lf 1080949679992406044))) (node (node (node (lf 5301985295) (lf 1008901980485746734) (lf 5301985295) (lf 5301985295)) (node (lf 175930450911264) (lf 120959835799626) (lf 175930450911264) (lf 175930450911264)) (lf 7852679251) (lf 878287698908119056)) (node (node (lf 10805747849) (lf 131948912214088) (lf 10805747849) (lf 10805747849)) (lf 1071970524325265550) (lf 136905641238745) (lf 981891933230809140)) (node (node (lf 1319057) (lf 7748380189865518874644) (lf 1319057) (lf 1319057)) (lf 121510733439131) (lf 17249050849) (lf 123158389325908)) (node (node (lf 1482805) (lf 127555697705016) (lf 1482805) (lf 1482805)) (lf 1892547) (lf 3408207) (lf 95663149137960)))) (node (node (node (node (lf 1597587) (lf 105558753935400) (lf 1597587) (lf 1597587)) (node (lf 11437512781245968597014) (lf 111063828348996) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 66528037642313) (lf 3539291)) (node (node (lf 5570207763) (lf 9150512901047276126260) (lf 5570207763) (lf 5570207763)) (lf 1026932878448541828) (lf 13724936103172250435636) (lf 107212853280796)) (node (node (lf 10537361555) (lf 9298276018015710412876) (lf 10537361555) (lf 10537361555)) (lf 48933972254741) (lf 16980598971) (lf 927848738104918074)) (node (node (lf 57728185999399) (lf 108861583835156) (lf 57728185999399) (lf 57728185999399)) (lf 53332555767837) (lf 3391773) (lf 702640711539064848))) (node (node (node (lf 11208302727) (lf 1117004865827602472) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023607) (lf 134154915053656) (lf 66524816023607) (lf 66524816023607)) (lf 1925323) (lf 3285391)) (node (node (lf 10182981059645083369476) (lf 864791189650931766) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 12101532535098123534344) (lf 16712130791) (lf 113262784528424)) (node (node (lf 14832378013) (lf 6567788562548890320904) (lf 14832378013) (lf 14832378013)) (lf 972895731106496662) (lf 140754468896988) (lf 1116999922857476160)) (node (node (lf 1433743) (lf 9002839861568947552294) (lf 1433743) (lf 1433743)) (lf 123709890863261) (lf 3309875) (lf 1008885487811231760))) (node (node (node (lf 13758505093) (lf 1080987063388209192) (lf 13758505093) (lf 13758505093)) (node (lf 1531963) (lf 9002983993249698086980) (lf 1531963) (lf 1531963)) (lf 16040943823) (lf 3375485)) (node (node (lf 1761431) (lf 918839882737614912) (lf 1761431) (lf 1761431)) (lf 14832738501) (lf 113643749955258445950812216) (lf 1008913530592428078)) (node (node (lf 87971266216078) (lf 107761266884616) (lf 87971266216078) (lf 87971266216078)) (lf 15101272279) (lf 8658067577) (lf 1080976073842098252)) (node (node (lf 1466419) (lf 1458226) (lf 1466419) (lf 1466419)) (lf 123709823844512) (lf 3506497) (lf 9150395794262824747036))) (node (node (node (lf 11745222791) (lf 819754093060210740) (lf 11745222791) (lf 11745222791)) (node (lf 1597507) (lf 9002956974950468698186) (lf 1597507) (lf 1597507)) (lf 16846332147) (lf 878301992559493136)) (node (node (lf 14563844233) (lf 1117010363385823304) (lf 14563844233) (lf 14563844233)) (lf 102158438020455122562727954) (lf 141303956185273) (lf 1135014320561684532)) (node (node (lf 15101075617) (lf 97866467393556) (lf 15101075617) (lf 15101075617)) (lf 990912328639266970) (lf 17249018049) (lf 981902379597906006)) (node (node (lf 3825639445) (lf 7969876246530466807864) (lf 3825639445) (lf 3825639445)) (lf 1089999768121016514) (lf 3539279) (lf 98960878764072)))) (node (node (node (node (lf 4630683653) (lf 1135012667535654952) (lf 4630683653) (lf 4630683653)) (node (lf 135801968418983) (lf 1622086) (lf 135801968418983) (lf 135801968418983)) (lf 13282160193960348811304) (lf 3408225)) (node (node (lf 10403094675) (lf 1116991671688134708) (lf 10403094675) (lf 10403094675)) (lf 963883583311200390) (lf 139104933028021) (lf 963877533110681628)) (node (node (lf 14698111123) (lf 1080987063388209236) (lf 14698111123) (lf 14698111123)) (lf 64327672045589) (lf 16846250171) (lf 1008913531397734458)) (node (node (lf 7046766601) (lf 134150351650836) (lf 7046766601) (lf 7046766601)) (lf 68725718556749) (lf 3359007) (lf 1116971880478474256))) (node (node (node (lf 11208417415) (lf 1135020364117164072) (lf 11208417415) (lf 11208417415)) (node (lf 66524279119913) (lf 108864805060676) (lf 66524279119913) (lf 66524279119913)) (lf 1024077) (lf 3482023)) (node (node (lf 99516339626131) (lf 918834385179476022) (lf 99516339626131) (lf 99516339626131)) (lf 120410416455883) (lf 16577880247) (lf 123158389325864)) (node (node (lf 270359) (lf 91268592222216) (lf 270359) (lf 270359)) (lf 1777753) (lf 1007735) (lf 13086916680)) (node (node (lf 11745419407) (lf 7305793449980110340134) (lf 11745419407) (lf 11745419407)) (lf 1008927827197264028) (lf 3424567) (lf 1080943082922999824))) (node (node (node (lf 112160656195716) (lf 1135039055815114792) (lf 112160656195716) (lf 112160656195716)) (node (lf 12550824091) (lf 111063962566726) (lf 12550824091) (lf 12550824091)) (lf 16040714415) (lf 3539325)) (node (node (lf 14429642887) (lf 1116998268757901376) (lf 14429642887) (lf 14429642887)) (lf 1504245711217672206) (lf 136905775554793) (lf 878301994975412276)) (node (node (lf 6509830173) (lf 7748524298456525225992) (lf 6509830173) (lf 6509830173)) (lf 1794139) (lf 8658034801) (lf 963883583041880142)) (node (node (lf 100617462112403) (lf 9002893911361545863218) (lf 100617462112403) (lf 100617462112403)) (lf 876647) (lf 3195205) (lf 1080949679992668188))) (node (node (node (lf 1187857) (lf 9150449850652492824628) (lf 1187857) (lf 1187857)) (node (lf 1630403) (lf 127557845188696) (lf 1630403) (lf 1630403)) (lf 16577880243) (lf 918841536031588368)) (node (node (lf 14564139169) (lf 1117015860944044104) (lf 14564139169) (lf 14564139169)) (lf 1089990970752647314) (lf 9445854497302812360888) (lf 918841538581725238)) (node (node (lf 10847144907794660253702) (lf 7748461254658811691028) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1810525) (lf 3219847) (lf 1135024766928781398)) (node (node (lf 101716973740181) (lf 7748524324844804292664) (lf 101716973740181) (lf 101716973740181)) (lf 7047274535) (lf 3539285) (lf 1116991671687872552)))) (node (node (node (node (lf 13221568645) (lf 117653516124200) (lf 13221568645) (lf 13221568645)) (node (lf 1107986675685277846) (lf 1769560) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 131957033582820) (lf 3514795)) (node (node (lf 14161207443) (lf 9150566944242804670516) (lf 14161207443) (lf 14161207443)) (lf 57729259987013) (lf 1135043461982863540) (lf 1116999920441557020)) (node (node (lf 10478164982626875818004) (lf 1135043453861691476) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12618104419557713788998) (lf 14020102025499227619420) (lf 107215269199936)) (node (node (lf 15704998062) (lf 9002983966861419020308) (lf 15704998062) (lf 15704998062)) (lf 105181121517887267174711324) (lf 3260709) (lf 7527082309176361648144))) (node (node (node (lf 1122313) (lf 131948912214056) (lf 1122313) (lf 1122313)) (node (lf 12953526455) (lf 115461874925636) (lf 12953526455) (lf 12953526455)) (lf 7584210991) (lf 3252619)) (node (node (lf 99516339626117) (lf 1080966172667084858) (lf 99516339626117) (lf 99516339626117)) (lf 1053962173398212802) (lf 2039929) (lf 878301994572759086)) (node (node (lf 188431) (lf 101164197019656) (lf 188431) (lf 188431)) (lf 53332287348809) (lf 2105595) (lf 131954482479176)) (node (node (lf 16174669969) (lf 9002893904764476096550) (lf 16174669969) (lf 16174669969)) (lf 1843297) (lf 3440955) (lf 918820090991149084))) (node (node (node (lf 1171471) (lf 864786791604420654) (lf 1171471) (lf 1171471)) (node (lf 1581121) (lf 127556637229126) (lf 1581121) (lf 1581121)) (lf 16175194345) (lf 3441023)) (node (node (lf 14563860629) (lf 1135019264605519944) (lf 14563860629) (lf 14563860629)) (lf 130855776895174) (lf 136905775325369) (lf 918841538447507508)) (node (node (lf 1319069) (lf 120955406614536) (lf 1319069) (lf 1319069)) (lf 12765696388745191374874) (lf 8657969217) (lf 1117005970372755534)) (node (node (lf 1089973376620331187) (lf 107764488110136) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 1990885) (lf 3424585) (lf 1116978477548601372))) (node (node (node (lf 1224996691971784712) (lf 1008905279020531764) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 46734412161093) (lf 9002984000946279481426) (lf 46734412161093) (lf 46734412161093)) (lf 2007157) (lf 981891930814890000)) (node (node (lf 972878685320429716) (lf 1135043453861691464) (lf 972878685320429716) (lf 972878685320429716)) (lf 51132995625029) (lf 9445854496202495295672) (lf 981891933365026870)) (node (node (lf 126456052433063) (lf 118757188632596) (lf 126456052433063) (lf 126456052433063)) (lf 53332555816989) (lf 3375377) (lf 1135026965952036954)) (node (node (lf 134152768102578) (lf 111063023042616) (lf 134152768102578) (lf 134152768102578)) (lf 15638257831) (lf 3473751) (lf 100061195714600))))) (node (node (node (node (node (lf 1597573) (lf 1080966172666970152) (lf 1597573) (lf 1597573)) (node (lf 31339772796967) (lf 9002956965054864048184) (lf 31339772796967) (lf 31339772796967)) (lf 15503777959) (lf 3440987)) (node (node (lf 1187977) (lf 9150503893848021368884) (lf 1187977) (lf 1187977)) (lf 125358017388738) (lf 68727329169461) (lf 878297595318222876)) (node (node (lf 3959660571) (lf 1080976068271833164) (lf 3959660571) (lf 3959660571)) (lf 64327135158293) (lf 16980599027) (lf 878307492936286266)) (node (node (lf 2751782921) (lf 8117450179329202356244) (lf 2751782921) (lf 2751782921)) (lf 68725718605853) (lf 3277077) (lf 1135039060579942512))) (node (node (node (lf 4764803079) (lf 138546787188776) (lf 4764803079) (lf 4764803079)) (node (lf 31339772813353) (lf 134154512400466) (lf 31339772813353) (lf 31339772813353)) (lf 1958123) (lf 3211625)) (node (node (lf 1220629) (lf 9298239976024551850036) (lf 1220629) (lf 1220629)) (lf 48933166948361) (lf 8121147479) (lf 107214866432040)) (node (node (lf 10537361557) (lf 7231790284410349322248) (lf 10537361557) (lf 10537361557)) (lf 119311441649815) (lf 1153060609606975708) (lf 981891934036115520)) (node (node (lf 166033638154254) (lf 7231952430489609371686) (lf 166033638154254) (lf 166033638154254)) (lf 121510733389981) (lf 3440943) (lf 819734302656217104))) (node (node (node (lf 9731907717) (lf 1008926169741606952) (lf 9731907717) (lf 9731907717)) (node (lf 16711622837) (lf 7969939303522319876164) (lf 16711622837) (lf 16711622837)) (lf 16175194343) (lf 3539321)) (node (node (lf 1237139) (lf 1080969471201968192) (lf 1237139) (lf 1237139)) (lf 121509793849541) (lf 66527500640313) (lf 107214061338670)) (node (node (lf 1269911) (lf 1114120) (lf 1269911) (lf 1269911)) (lf 66526426865737) (lf 2023663) (lf 963882483530252364)) (node (node (lf 131954281660560) (lf 8560262118987189125158) (lf 131954281660560) (lf 131954281660560)) (lf 1585337444088872992) (lf 3408193) (lf 1116978477548240924))) (node (node (node (lf 9731956871) (lf 1080959575597416494) (lf 9731956871) (lf 9731956871)) (node (lf 1441222253865271328) (lf 127556905664586) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 7852679219) (lf 107212047712272)) (node (node (lf 12416458901) (lf 136347495596104) (lf 12416458901) (lf 12416458901)) (lf 1728595) (lf 136905641238713) (lf 1008913530995081268)) (node (node (lf 1581217) (lf 9002758786880050085908) (lf 1581217) (lf 1581217)) (lf 138003542139083) (lf 17249050817) (lf 131954482479188)) (node (node (lf 3825639475) (lf 134152767569976) (lf 3825639475) (lf 3825639475)) (lf 1990891) (lf 3440975) (lf 1116988373152940072)))) (node (node (node (node (lf 106662426886276) (lf 1008911876090232872) (lf 106662426886276) (lf 106662426886276)) (node (lf 101717107957927) (lf 1605700) (lf 101717107957927) (lf 101717107957927)) (lf 66528037642281) (lf 3293533)) (node (node (lf 5570256915) (lf 963869282075836468) (lf 5570256915) (lf 5570256915)) (lf 1630279) (lf 139104933028083) (lf 918841536836894748)) (node (node (lf 12550643867) (lf 1008923970718318676) (lf 12550643867) (lf 12550643867)) (lf 64327403610133) (lf 16846315739) (lf 107214866645050)) (node (node (lf 57727112241161) (lf 9002902902068126203924) (lf 57727112241161) (lf 57727112241161)) (lf 68725987057741) (lf 3473693) (lf 79169669365776))) (node (node (node (lf 13355786375) (lf 1135019264605519912) (lf 13355786375) (lf 13355786375)) (node (lf 66524279136297) (lf 127558113624156) (lf 66524279136297) (lf 66524279136297)) (lf 8389533773) (lf 3375473)) (node (node (lf 83418980840616371454885892) (lf 9150449851752004452406) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1663051) (lf 16712130775) (lf 13086916648)) (node (node (lf 14832345237) (lf 6789149491433807593480) (lf 14832345237) (lf 14832345237)) (lf 1108004270019068054) (lf 1056891) (lf 1135014321366990912)) (node (node (lf 1958063) (lf 1359910) (lf 1958063) (lf 1958063)) (lf 139103322218653) (lf 3375413) (lf 1080943082922901520))) (node (node (node (lf 13758603409) (lf 1117015860944044072) (lf 13758603409) (lf 13758603409)) (node (lf 172631513325618) (lf 8560280149878373056580) (lf 172631513325618) (lf 172631513325618)) (lf 16040943791) (lf 3391869)) (node (node (lf 12282159251) (lf 963875879145603136) (lf 12282159251) (lf 12282159251)) (lf 120960038027460) (lf 113643491687329514818043960) (lf 1080971124630487086)) (node (node (lf 1318945) (lf 7748515291257270468616) (lf 1318945) (lf 1318945)) (lf 16711885015) (lf 8658067569) (lf 1117004870861127756)) (node (node (lf 32439284441139) (lf 118759201898546) (lf 32439284441139) (lf 32439284441139)) (lf 1153045214430691488) (lf 3522881) (lf 864776895194464284))) (node (node (node (lf 13892706439) (lf 9150404814656219037748) (lf 13892706439) (lf 13892706439)) (node (lf 565315) (lf 120960372670546) (lf 565315) (lf 565315)) (lf 16443662547) (lf 878304191582781456)) (node (node (lf 14564139157) (lf 1080983764853276744) (lf 14564139157) (lf 14564139157)) (lf 1089990970954113218) (lf 141303956054201) (lf 878304194132918326)) (node (node (lf 434217) (lf 7969795161945964691476) (lf 434217) (lf 434217)) (lf 1126020867820241050) (lf 17248952545) (lf 1008923977362178134)) (node (node (lf 7852204085) (lf 8560172056890246201400) (lf 7852204085) (lf 7852204085)) (lf 16443580645) (lf 3162451) (lf 98961684070440)))) (node (node (node (node (lf 565253) (lf 112155286896680) (lf 565253) (lf 565253)) (node (lf 135801968418967) (lf 1654858) (lf 135801968418967) (lf 135801968418967)) (lf 136905372803303) (lf 3440993)) (node (node (lf 12013707411) (lf 1135006070466052148) (lf 12013707411) (lf 12013707411)) (lf 1035941177349128326) (lf 136905641205941) (lf 981891931620196380)) (node (node (lf 14698373275) (lf 1117015860944044116) (lf 14698373275) (lf 14698373275)) (lf 64327135043605) (lf 16846119099) (lf 1080971125435793466)) (node (node (lf 57728185999369) (lf 7969939277134040809492) (lf 57728185999369) (lf 57728185999369)) (lf 51132995575837) (lf 3522847) (lf 1134986279256391696))) (node (node (node (lf 13355901063) (lf 117653516222504) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023593) (lf 7969885260326791331908) (lf 66524816023593) (lf 66524816023593)) (lf 1639378441600843852) (lf 3506545)) (node (node (lf 10537312389) (lf 1080963973643927606) (lf 10537312389) (lf 10537312389)) (lf 981897982156300482) (lf 16577781943) (lf 131954482479144)) (node (node (lf 270351) (lf 8560036922513145774088) (lf 270351) (lf 270351)) (lf 53332287348821) (lf 1007727) (lf 117660831105096)) (node (node (lf 16040452239) (lf 107763280150566) (lf 16040452239) (lf 16040452239)) (lf 1135030266232520860) (lf 3522871) (lf 1116971880478834704))) (node (node (node (lf 13691388036) (lf 1135043453861691432) (lf 13691388036) (lf 13691388036)) (node (lf 16845856947) (lf 115462009143366) (lf 16845856947) (lf 16845856947)) (lf 1974385) (lf 3359103)) (node (node (lf 14429905047) (lf 9150666030031676768320) (lf 14429905047) (lf 14429905047)) (lf 1504262753983479822) (lf 136905775554777) (lf 878304193998700596)) (node (node (lf 4362346513) (lf 9002902895471056437256) (lf 4362346513) (lf 4362346513)) (lf 51133398278219) (lf 8658034785) (lf 981897981551394894)) (node (node (lf 133602945179827) (lf 9002902918560800620594) (lf 133602945179827) (lf 133602945179827)) (lf 1594336947366314050) (lf 3227973) (lf 1116978477548503068))) (node (node (node (lf 1224996691971784712) (lf 918833285130944564) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1663171) (lf 127558113624156) (lf 1663171) (lf 1663171)) (lf 16846315731) (lf 927848735286345744)) (node (node (lf 14564139145) (lf 1135030259721961544) (lf 14564139145) (lf 14564139145)) (lf 48933972369477) (lf 9445854497302812229816) (lf 927848737836482614)) (node (node (lf 10847144912192706764806) (lf 8560117993903508357140) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 53332555817045) (lf 3482023) (lf 1008926176385433690)) (node (node (lf 134702591025331) (lf 7969885253729721565240) (lf 134702591025331) (lf 134702591025331)) (lf 16040927463) (lf 3359063) (lf 1135006070465789992)))) (node (node (node (node (lf 1220741) (lf 119852807815208) (lf 1220741) (lf 1220741)) (node (lf 1107986675685179542) (lf 1802332) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 136355080093924) (lf 3539297)) (node (node (lf 12013756563) (lf 8855446060660679245876) (lf 12013756563) (lf 12013756563)) (lf 40136939708425) (lf 1117027414004498612) (lf 1135014318951071772)) (node (node (lf 10478164982626875818004) (lf 9150593984532266614870) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12618104419557713788950) (lf 139105067245789) (lf 918841539252813888)) (node (node (lf 1917102) (lf 8560280123490093989908) (lf 1917102) (lf 1917102)) (lf 123709890977997) (lf 3309861) (lf 810727103401459728))) (node (node (node (lf 40134926016521) (lf 136347495596072) (lf 40134926016521) (lf 40134926016521)) (node (lf 136902151184567) (lf 118760409858116) (lf 136902151184567) (lf 136902151184567)) (lf 7449960527) (lf 3375481)) (node (node (lf 810733704834072708) (lf 1080966172667183162) (lf 810733704834072708) (lf 810733704834072708)) (lf 1679437) (lf 66528440295481) (lf 878307492130979886)) (node (node (lf 1288047087359016974) (lf 101164197019656) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 66526963769431) (lf 2105591) (lf 136352529055816)) (node (node (lf 16174817425) (lf 8560181054193896308774) (lf 16174817425) (lf 16174817425)) (lf 1585337444088905816) (lf 3506491) (lf 85767544438812))) (node (node (node (lf 1140973575) (lf 95663149350958) (lf 1140973575) (lf 1140973575)) (node (lf 175926222979104) (lf 134153707094086) (lf 175926222979104) (lf 175926222979104)) (lf 17248952553) (lf 3473791)) (node (node (lf 12416376969) (lf 117653516222536) (lf 12416376969) (lf 12416376969)) (lf 113813011087502) (lf 141303956283625) (lf 927848737702264884)) (node (node (lf 10805813393) (lf 127552476479496) (lf 10805813393) (lf 10805813393)) (lf 12765696388745191309338) (lf 8657838145) (lf 1135020368882270286)) (node (node (lf 1089971177462849682) (lf 1507384) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1876163) (lf 3457353) (lf 9150593952646429409308))) (node (node (node (lf 149535729000456) (lf 1080962874132201524) (lf 149535729000456) (lf 149535729000456)) (node (lf 11953868503918762827842) (lf 9003002015344788996178) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 68727597867123) (lf 1008913528579162128)) (node (node (lf 972878684649324680) (lf 927853679062138956) (lf 972878684649324680) (lf 972878684649324680)) (lf 64327672045651) (lf 2056315) (lf 1008913531129298998)) (node (node (lf 126455515504774) (lf 134150351650836) (lf 126455515504774) (lf 126455515504774)) (lf 51133398294605) (lf 3408145) (lf 1080987068958376032)) (node (node (lf 1098979476296319124) (lf 118759604551736) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16040911047) (lf 3490135) (lf 1080963973643681832))))))
set_option maxRecDepth 524288 in
private def p19328 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b840904acb8abe2b2c1324b6987de107a5b3c63308b52d96083812096c70e3444a4b61837e22925afc16b07a12d760b183d096b70d0c44a4b5985220ab25abc02b00912cf6084850116792d56563863696a7178c2be4b51873222525a7c44303512d0603e863908b5163e2c0858e9667185c57ec5fb063d2b960a58100958b18ec30a4abd82d20f4a2ecc5d90b2d2a6e31086128cc7056454d83c4805700a4015814c8cc32a6c5a546398b0a18e232fc44905c519661c588948ca31124230464f8a022b4a324c0a308f60782095c01f025516361be858c8c870de45464635894e2d0230ec345166518460aa8ae485f70be417d460b8aae2bf22e8c50915790bae2af8ac48503055c549426f84de0a0213fc26f04fd0a16137828484e309c4175413f8ba204fa2e7c5d10b9d17062e885c08b6f17442db45858ba216122c8c61d0b2117ae30e85ea8b87187430545838c3a160a2d0c5c30b4115ee2e1857a8c1f184430745f18c2217c2319c6350c6517a631a85e88bbf18d42ef45f38c8617ca2fdc6430bf5177632185dc8c77194432746058ca218122ddc6510b75188632c86208b2b19642ca46038cb2180a2fbc6590bed178e32c85e28b7319642dc45b18cb216c2316c62d0c750f5e32483d68bdf19242f7453b8cbe14ea32ec6630a75196e32d853a8caf198429d46238cba14ea310c6570a750f5e31083d68b2f188c1eb413f8b2e04fa2cac595027d0bb613882ec8617056c185428b84e60a2a590c54516410a36139828c964709e45914b4d84862c2a5a5c15915d92a0e2af8a82856f09dc15b401584de00525a4c3f1153d2a561d48a94850f09cc14342bd84ee0af2177c27905dd0bc613c82f0853309d414c429784ea0a5a149c27505250a5613a8294857309dc15c42bb84ee0aea17ac27905e92a1e13b8a86930b09044c24b47806205fa2ffc61d0bfd16d632185b492cf258c4b34b45835a067a523c50d0a0e078a4dcc06d001d0a0e1378282932f0f94005817e930b12c44b2c0cb04390c2e2af83c285f3259417c830f0616260a4b2c965060e0c0c4c24965932e0c5c52342f384f20bca4b1c96312ca0c5c4dc4963860e0c0c4b14b43871a2cba524c30714912d062ab8b3f05d2180c30286590ca2184c2fc8afd026a0c7a571c557068a0e34526815515c5164e2e88592965f056c5974b3f8216141459ec2e906b92cee0b280f8851700741454b3987fa107a59bc447088a0fb259ac0cb04312cce2ab8afd09922cc630b86418c861902526c155071a0f0a513c1ab033927160d9845d03850bee4c58a4d05f6292a4dec9a114a20c1453f42f388f60bca4b3c967138a0c144de497f92fe289c509c30514250bce05182f2965f157c1e18ac904c92cb600f805296570f940058180851b00841464b298282051c07c4b2796362c960ae814702612c8e04c82f4964315042944b1f805a060258ec4050802152258dc15d01f12c66286825a957b158c55e4b178ace09aa58ac27905e52c4e0b281009623032c10f4b0f84ea0fec14b4b0d87fa05f2585c16704d52c2603081a8960f10b40d044538a9a120c28e444f88a6113c1f64b058ade0f4a581c0cd065d2c060a0814701f5176630885d88c3705040a381008b1318442c4458b8b86162a28cc3e107c614622c6c55f02a6042c30986150c361964328861d0b7216342e68ac1023e2a0c0e680a7044607fa548c40715212bfe054811e95fb0d141e14afb8ae605b41354af98ae60f4257bc5670a512bd621e8061034d2bce2a88af182b60992577c55304c52bb62ad83c495d72b642b08548820715cc08144ed89b613b42a445ab8c9216aa081c16d07a503fe07f8143020515e62bc85d495d3034c007810d02992b9e2e285a58cb21692572c3c515c70474570c61515bf19442c64add82ce2b6e066810095b3142428383ec95af04ec03d4ad58a160ea42944ad382120d7a568c43d08b52a8e0388aa2959f056c566ca8315970f14564c5cd158f187430d4ac584562a0a561c01f0126003a560c5050216094255fc515157b11142a44abb8a2e152255cc47b0146077a325c46b07da12b424f45798c9615e227ec50d0a9113e627e853f09f12ade28d831509152ad600c808700ad18f60ae80fc8257014c093812b029918ae31e862a9567115c0e24015802a0c5c142428d859a0a32558c4790a2e0782057c307011a02ba557c4b901ae0cba556c0af0b0f167431685869557135426f8548955313442d886590c7d2a9e26c84eb0a91189613b8624954b00d40c04625885a0ae204ac1ab033d024e04a80930299168e31285a295471154170452d88aa0b92144c273051114ae295853d0a592a86065823b01f118be29d845b0cae196431746258c921892313c0cd029915d62ba8626953f09cc1454a9d8c92168a54dc07f153318642c0c6350b01034e06880d5001d033e06980cf001d2a5e06480c7001d2a56285811106dd2a4e030807c952300e40c04a8f8b7219643264a8d8ab622be03087f982b20f142bbc619094715dc2c0807a83eb07d424ec09703bd089e25183dd093908961138233044a08c440042278ff222bc11388128ff308a411a87f8951711c40ef4a8782220aea4e9c10f150d27264e481ef03ce274a544c2e90e8d2a1e04b800f07d607824e4c9c903d6279a542c031006a0532541c15b04c5) (ReplayFast.packedGroup 6 0x11d2501c97303e2280a601c56f16bd30060b480cd079e14fc1984bff82d62c125fec0cd01f52b2e0ac806315960f1a2fec0630bfa17dc2f4861305b214cc5db4bfb822e145c1b748a58aa222925fcc56b09ed2fde033800e97eb04345f8c047008a003a5f2c16917c315945f84b7596ea099a5efc1070a06094257cc16d15f112de25b822097bb15441bd83c494cb0de41588a6497ab058c1e74bcd82d60f4a5dfc15917c12ede0ac83c6976712ac062820c97630e4c0904b998b6a16f25c0c5bb0cb52dce1c98840819f033c00781d504392dae5b583c296e310344264b6f81ae0cca050c4a709990276050809d02992d8e087814c8feb067c22687f496c3115403882e29137031444d4b5b95ce069a5a8c15b16dd2bf60878b1895af11c424f442382120e0c57f442188420f64211459182a2160c2c88ad68aef15dc5e24ad18032014a558c54315620872565c2d70bd21862560c1cf15812b1606b83309153033419848a587862286562851c86db09e413b836c913b043c098489b8956082a44ac2b51129179e5db85e6912b14f42a0888d86e205241704887972a04822eac10906b915d62ba85d49103058c5df4875803600ac007486f80ca2f323fac42d05c11f3620182988dd715bc5bf46598cb21f344378875009e021c443888116ba22843fa86eb16e2157c4ae8191159d1bae32c886f10ea1f344408b5d1142157c043804b0dd60dd40978acf04462a5c58d48818cb21f34027888c90df19643e681bf114a013c21988868f9b1f344438895110209f45d68a0e90b70f6c1f3849e8f9b1f3432c886f175622840aa885b16c621d242dc7cd0cb221bc5d588a102aa159c0df81b9114a1fd442d855b010e251c0ca8ad10c6e2b1c5f2486f915221bc446c887086a22a2437c86f16a21f32437c7cd111a0dd40aa8153114221d41cf8afb020622744378894911b1f3432c8acb178a22844468afd0aa617342e385c30b2218ec44d4acb8cb2187c2e78afd111b21d42188b608f47057409846598f462d6c32c8b5d114205645cc8875111a2dcc443488d96b619645ae88a1173221d42af888d0f4605645658b9700c62e025ccc88d16b619645ae88a1143e2ecc5ad865916ba22844468a1f17622d6c0b0888d02621bac5ad8b9900a22a5c0d6812a9733223432c8af70a12067a446c7a316b619645ae88a106ea0ec44468bd5110e21d442d81bb086622925c8c5630a5122365ad865916ba22843d1815906ea2b2a32ccb5b0f4622a432c887502ae154c5cc8b9710b6018c4468aa3172222840b18bdd07a215bc21888a497bb22a432c88750f46055c2a98b9700c622345cc885b15462e444508bdd16b52e46565838f06f62e44443465991522d6c0b08659114215cc1e88bdd875a10d44434b7d92be062449a465991521e8c5be88a50376216c32c8bd496fb10c44544b5b8f461f340a88bdf11522f74452856316b621d402c8b7d11420eac294852b0a8a141c2308beb87de127a5e1cb07059d2df65e18aca96b72f7c4548bdd114a158c02c8b7d17be22a45ee88a50f461f340a881bb10b6018403d85810c32158c5e18b5b07812f765ef88a90f461f340a8845717d621d40e3855d172e016409d8bdd17c622845f9c3750aca2dfa5f5cbdf1152159c02c8beb16fb2df44504bf187560f425f5cbdf1152159c3d187cd1786128a5efc7a30f9a05445ef8875086222940dd885b0fea018403d85810c322f144508afb02062fac07b894697df2a645e34bed8c0a18525f5c03f11012fa60b183ad177d2f9e11e8afa97cb2f0c1e24be384ca04842c885cc97bb1e8c0a88b971596018c1be8bdd11192f86031807a97bf1e8c0a88afd0b9a16442c18bc700f62b5c42d806307360e1c446888717bb2dec44e4b5196a2287a5edc5a105052d762b28b5c97b303341994ae980962ba25ebc10d001d17862c285e08bcb18142f24b41882200fc5a04bd582b2018403d857d0b02169430c8bd3878a14cc0d34bb182222ec257ac6130b4a2bd25e8c53f0a8614a25e7c2b108860b5a23ac4750a912f3622181a69797173456383c69793142c1d0852896a72d4c03d45dd8c2e17741564bc780c201ea5e2c3930aa20f125e1c37506fa14a4285889c9783041c2818252977f15bc1e84bbd84fa28e25ddc3f3153d2ee631d85c68bbf177c30c4b93816e2e4a5dbc5fb06412ed61a68ada97672dc44434b81911a2e045d8c89d06ee22525c0c50b02222e025d7c15b15952eb60108288975715941d58b5e8b4316842ed4ba995320f1a5d3c5a50af92e960a580f897471414158835e9743033c10f4b6d8a2e0dca251c15516962db430c813b09452e7e19e8291173b12ac06283209737018c16c82a308b52e660308b9784ca2dd403d4b958b2619522c7c1210b1e01ea5c9c0b1001d2e4615a889c971f05140a580fa95af2b5c0904b8d889611825c5cb7504c92bf62a9826491370dd41cf889d112a0424280835d023e0c1c28e40778b1e01da437c335026a0d3411e889b10de0ba459e84ab15fa181a5c4c11106e12e1e21d82d6970b101c14c4b838a020d7a5adcb5b11012d8e5b18aca97030ad41b84b7f82d20f425b6c15516d92df61d5816d07a12dee15a8aa296f3058c1d683d096ef054c2ae826496eb160c2e64b7395962dc61c4889496bb0ebc5ae4b6f8abe09925b6cb4b16d7)) (q (ReplayFast.packedGroup 6 0xd141c588a48c53304c26745b3986a16ca2c5c58b0c5133e61bf8cd899ef0d3407e4cf582b60f1a566c55f1599028e05182f499e7251414f89f099d302e458d4c638172080a504c1d319d2096a4fbc159193127b60838c628bbf27dc504829d13d90ab62ef82ac94b301ac16f403b80ce00ea51fc95b147e0a7c52c48e186fa0e344704a7592b628fc1548a7499e30ffc1494ca98042014a190c4a7052232a41904cef872220a2676c38d189930e61a28c3899d7049c02d4ce9828e0872646c00300b52ec66468a1095c30e4c5708bb099cf109c0ce4ce586a22ffa671c3f7083933860a9826283af08ec0eb4cdf8716313266ec2331899336e0a98aef1826332a66ccba30a0a333208fc399023d114e2a6815508a52bfe0838afe99af043c0e9825a99ab109c0cf44538726120c22983c299a715142a0852499a3193428e4ccf967a1404666c6050cb51136228844c9997153424084cc9703001c02d4b138aba2e02195c27904ea0caa269c0cb04822c4a0ebc1d712c9133e2698531099d332628184810a39331e039814c9873155c242838918712b360ad8acc88a7185c30a86410c76133429a8452998b05546624c6398c60f02662c3c10c2a2b7c635490d91fa23a42428882911324342428888972b29d451f829d14b117965d185e5179d179e03280c50bcd047e28e8b95023d330e24386588bcf0a4425585e6937726fc4dd49f3940227cc14e89e8987330e41df4cc185d229ca65fc3a9171132f62ab83c6997705b45f04cb9818a0c7a570cae1078532de2ab885298c72b846314cb58aa20e2c1e145e78bce0b6251dc37f056228ea659c2b114c5275e4eb8a449963074c58c4caf82aa2d92566c391159932b62ad83c69957156c1df4ca9827a0b6206ac0d50305329e00b828481af035c10f4aa9802e05c249dcaa9176508362d8820c924b13c42104125924a24ac0f4893a8247048c0998124983f15142a08c1e994b02a45714ca3902208b43ff4ca18492108264fc2cd0511327616780569937241c218890a9933155c64548dd886210cc46e4523874a148a64bc03902fd168e2188433105d05d61fa81750b461052628c48318a1268e2548c3a864f00dc1938298931326244cf89a2992b153424184cc9927000c0294bcb82b62f2a2efc5df078d32461488320991f12a42664bcb8abe2f2c5414c8d8a0a2a6a645c349188a0f1a2ecc4a909a100562ec801499132cc41e34c1d825e3072643c82b086a21522bac57504dd2cce19b8b3298d30ddc6344c3b8a9a30ea5d8c155176118d619f8634942305545084c6b86fa31aa642c08715a1316e0098c5a979f01945e74ba382162e8a59ec383167930061a68c00978b05545e24bb582d22ed232fc06b0cbd2d362b38b4c99070084164805a9903024c05f4ac589722b1263fc3ef09ca2ce263ec3f707f2152263dc47103ee127a613c3fd184d30ee1a28c3a98f312a41054c778746220263ac3e507be106a630c0370529308e019814c94bb057c033814c933f0c4418b899e93b327646118a5d0546290a611cc61129927664ec8c611295276652e8a3493af297c14e8a7a931f263c0f481f113b1263e611899492d725ac0f581e9131d25ae4b581f113ad2976154829f14b931864af829d12a526fe154829f137d2e6e58e8a850301286623a81e094230df41e14a0d867e3182161c2c3058a0b0450c42c394220b0c50641f3839e07ca44ac43b00c617342e585830bd618cc5cd807c889b11341f64371873e0ad444a83d1028205141b8854505c12f8e0aa855f17c52b3e2af8ace98e7018c21d82d898e305b42b983ce98df05841354c6d887630fa635c10918c531a619b8b3f17da0f02633c155023d31960ac8bdc98c705540904c618aae0282233c46703a1317e0fb81de98bb08f407e4aad80262ab40b84c5b83da05c262cc019005a302a62bc1ab03351226183848898ab0064605c087009118ae60581708baf175c21bc62b086d2f6e00b8bda98a7008454f466182b21982628c485123505d61fa8025031e05d2627c4a90c4131360ad855f04ce2b241854c4b8fae0df447a4ba9975201f2624c09703c1311e238809703f20782311c4c90c82188a622cb3109a130261f98c08988711c40f04c4182aa2d541e24b5b80ca110c5ad4c3f8ab62d2c5aacb5508b52e062828b8115812d9e5b385ca987b07c40b84bd58aca0ebc5ea4b8580722e1261dc38b0902182c61ccb31099930de2b484fa89fb158c27e45758aea105261ac5bb04a124960f581f1124930ce1f381a08b5b17c42d64c318ad213cc617c54708c130b6285836a98570f840bf4c29885a0aea613c1ab02fd03d607a80e3029930960888372984707ac4b64c21819a0cb260fc4990a492dbe25c8b6e95af07e456b4c1d803e016a60dc55904c6304c2664c1982a62f8a60bc1530aba2f8a60ac09108d20bb2609c5cf0c8d30462ac8266981f0f6c1f3849a8bb7001402b457b87c60f7420f4579800a0152141c5790505010e2ed857b0085303604b81e2917308ac45c4bdb97b605c255bcc0b156d161e051847b03c50a1e1f8828683bb11c40ee40ad802602b42c38170981718b42ce428b87e60a2a604c023153d301e1f8828a96670c4c1828b33061530162818620972f15740ab8b9694d709e438f87210e4a1c9c39182e905620dfc535447588f2) (q (ReplayFast.packedGroup 6 0xfb2068c0d1065d2a960cf819b0856096a4eac3f50ae901ae0358d5493930334257834f065d25a60aa837d078921ae117886a8bbb1774656492b82b232f2494c0cb1549226e0e78ac11732226a1b3c42906ce0aea485c42d033d106e1f183dd083522362588d2e9113055c5c5460997f2074c4c245e98ada35721afc3db07ce1282045c08b05e90b5e4e48658826f0ac4282810b17460d7c30481370bd20b5a04cc01b013101fe0d58c2b012901e603c813700fd172e2aa85c90b9619043198d2709a1203e0a3825a8c7f0de4158835f878a2fb41af462b856a0e94224888c8bb30dd457c45c182fa16f61f0819e847f15b411f45b3846e2a0a2d8c4b109f516be2ad8b551a590d8e57a8d2c85df0d8c177458b925224aa265c90b198622220e8c71f001d024604881d0891725a44ea81e91315116621984351235105656288ed01ad0bb6258821c849f13945b4420d8886179a104c3490aae104c11781730bb2322c31f8135041907ce1fe841c827300845dd40c38c56122a046c08d060e119417640ab839e140c05585bd049d02ae24185030a9a073c11485b10c9a14741ba84a90c7e132c20585af03e6325419a8013014e04e42d98aef03ca081425e85b5041231e40c483f50182030c2e0843908b202ac4078c71049605a407e40ab86120e4c1a480ab0b161052407c84d101e15c423045b38452073c2d945b18b6216e461a4d67872605544524d659a5a2b24680460587022cfa2eac3830ba914c6298852f05d20c7c1ae85f98c0a17e25b5c15516d5221e443851c879b05ac1e64bb98a3a2ee4608423f847e31ba6b1c22d19b5357e08b851305e6357a6b0c1171abf145c12d4d5d84922c2a6adc3ef0935356616582ba822b045400742db82920b6c1b94d57883e1182582c16916092af62b28abc96db0b7416f854702960cca289c11716d9143e287851307d9355622482e089670fe425983ec9aa706ac47643cb8ad60f2a5e6c565179935462b283ca9a9f15a42304c9f8042327a6a6c56f08c1352e00e804898b7064c62d40998132003a234c0110087010c13741d188d207426a4c43b071a29aa198c34f0661351e1d08af89a8b12c42a444078072101a6a1c1690799350620c841707d925a60f881eb12d1101e20382969a7f0f841ed841e921b243466188790906239a69ecd3d0ed61e2424286ec9a7b330c3b484830dc1330e2408cc288e711dc23985489a7712cc2a484770665242e485888509062422547ca8f04a534e62a6850308db2f04547851c88d711b423585489a6f054409040a584b6029428b851105dd228645083be969f01945a745c7888605cc584425f95be171c12f4d35851e2d82699c56d048a31ba5fcc0cb02d212c44c2824101fa311c5fc4d31848e1082697c241162134b62ad8bb69a5715545db86170c32190431984c91a4f14e422d4331895e0cc25a4c0211691346e2428481110533ce68d881a99e30a4c6788403880615224fdccf313f50f3e2b58351079d29fe20687f284cb055c13249998aaa266231bc38105d229fa318c43b0aaa103422d86310c6e17ec6934b7596ea01ea694c0cb01f126364c6899284cf055c1334d278bd60c82692c27704e60b3a648c4a7068232425c5cb8b00fd348e0248029005e0b8a690cbe9009e0eb457c81ca9a3f0a4c14c803305c1347601780489a3720fc206883c9a2f090c63745b3826a04cc2d941398b9217142da85b90272082a681c5450a7a118265fc40b08c1325e2aa8d0296b7106420b8ad896a32d6c5a84c4182d20d441e9c56b07a502b6182808d015929ae2ad8c40931b260414e898c8fa30e341bb87d08f83211c42883870f8518d61c687c0896b0ddc31a41d7896a075a4bcc50b197d035e25c80d691db101c64b48eb84ee29aa459c5450a820fdc459852491bf237c47588f5066e23b2459c4991a2d22ae4bc88b3045e08dc45548b3916608ac4644d19940206244d54d138aae0f0a475c8df068a23aa46fc8e311ce0cfc46f430d8ee21de4174876685ef0bec17c830d05ee266a4d8ca2b031226c2503c9af031228820bfc02d02fd1ff611687fc880310040be49799016209411687fa92e3202c567882092cf344c49e49618826104448c47c186ee1f024a8c18712cd253e54b8b3a925725c44bc830312e9083e101820f0401062e0c5892b0326061449b492b9256250a0bfc40102fd24ae0c4892e925324a418b8305140d24a64f8830713d5249e4a7892712520c0c495494f929e0c5c1828960929f2544183894e891711942454d17892a107a68ac117163123ae19d88ea983f06f466a4bd997b20d4a248c5450a82149460f8491166d34465d689d89947328c4294197926a34420c5cd13032e062c4e04d139402063c4d54935832224d2688c9ab030e24fa49ac1851269343e4f4893f05522802686cb430d19342e40d8821071a1eea684c82510360d144104b7d96fa06540c389c088f7251c51082a9141d040654b8100814711ec0514d07845a2b3a5b3c55d16ce2dda30dc3530c3518a607c80ff019a0d4a133c5590c52099a682c09d05e1340e656840d16a92666206845a930f266418189869a0315741334cff82b6157c1e38ac916a133f624a84f499f70e3c1e24c898aae0cfc6448a0c8b6716cc63c45c1895208a40e7865d0b6e170461acc79027304e41284c138902) (ReplayFast.packedGroup 6 0x1b641d5872907621a2c0a883750e46081435f8061047e1c84354807b0afa16042d286190b8e0f0430586f10bda12c439646d98016001c006865b1a4a074232dc6d90cb61c1c39442f7866a0bda383c671040a2e5c35f465b857e2d020c1c15900f5047e32d81830e52047c345837506f623aa36cc23f0e41196e0c187290aa2081435f865b115e19c232dc11f0d16013c21a871e8bdb0cd419b832b0e4916ee1d68d248307047c34586610e4e348438f8723030608fc39082b10bd9060e08f868b1a421c7c217872a823f1ce408f872d1ada153436c81830cb616ec5e0418383061ca43838725065b03341964707823e1cb42a686d91ada09e413b87070a261c9c66787228e7309dc13c85031ad1060e36c811f0e5a15346b6827704f205541c981830786184c5638657180a35a236cc2050d7e09d413b843908860b74390418398021c7208fcc410e520e4c0aa8551040a002c13983e504ee09e439187390a261c1c0838503023e1b646b78725066e0f0c45286130c2a16e456f8bdf18ce07340538307062e261412389eb03061bc410389628e731c8c620872904f21c9c38189c90e491c0e1c981550aa20cdc59e8bed0785120e08d8b80847f09d413b8ba6840b08fc10281b90e5e120c0de8204847f08140dc82e50e42081411f8bab0e3e153c39386ed85621c8c2f6c71f04e609dc5de871c8a9f0e84616423f8e461ca411f868b05ca1c8410281bd0e561aa46a484110e39120e218872a847f08140dc81bd0e56013c219871e840b0fac006854f193a35fc11f82050906077c0dd8b870bda1ba41f484310e061bb22f6c16f07d6081400681df07d217b4381cafd034117b635b84310d71120e0dd8b4d1b0634cc12185ec847f153c64e8d7f090608fc1ba82e519121ce434486f71a66090c0dd870315f61c0437f843b0d4a103c61f4c89969a120a39cc54f1afe36142a782391a660fac1ef849b18c517b61f583df025e126c10144838e723614241823d0daa05bc3524483847e0dd417281bb18de2bec2b685ed04ea09e43c386e90efe1e1435b870102b2120c11a8b6f191117b6218875f0f061e242f686b89b0f06c40a64d858376360e34d84310d3d1ce639c8689188b059c11e8b168e73001c622432d84ea09e41a6832c8e1309dc13c87090a261ce26c0c24315f535fe08d8b869617159c5854d7d8dfe2dbc3b7467b96de1bd211fc007047e19fc0298007075a015a11fc23f03761a0211fc23f0bd21a0a332c66d16de19ea11fc375047e199417286770876199c535c40f14d519ae0a0826a847f0b9433b8375000e09dc13c823f0cda19ac3418557095206ec340843b0cde184c31084ff184a19f42808685188b0ec402b466f8aae0efc1a486728cd706ec1ba823f1a660fac00681df05ca19dc13b86810876156c6be83b115fa25e433a866f026e19f211fc66b047e1a0a335c161188a19ac11c8b17037635f634284310d01311613a827916de19ec253833f0aae199c11a81bb0d02103c62283be96ab2d541df4d7b871a0ddc3328d270cf935e66bc87810ab61e126bcc5550aae1dfa6bbc161162d3276139800704ee3272644c77f0f0a32243b84d758d122dbc34a4c2d84ee09e46164d739ae60e641c987649ae71a4c1c586989ae3220402a4b418e3e2d0421a872e9adf09e44e44d6d84ea09e425484a70de22dbc3924d6b86ea056463683c48a9f153c64bc00700ad153e13b82730a9e0b3a636c6190b022efa475cd270e4d153e17287210ce2153c5cf872902b2018c5c383b1074e1cbc3938bdd0c32160403e867111d61aa2600c3430e452e7e5f48b87800e014a08fc0a9090e047a5a0c00716ba01522a7c54f0d51256613e87228cc30e8c69345858692325a1e7c169079d0d2e257834b0655153e17287210e5610ec33880630b0a1cbc2a78661173e1ca44ac8b8716821c725c3c1511a421a2a4acc72b0e5e10bc38f466191d619c22c2c72b0ce2161439388eb0cc116166b686710b0a23ae01f871c8bdb103c636458586aa1cac172872100c609d46b5872912b22e1c2f6858500fa054434583af1a4230044754959801a002c00382b103a20eac1398279129a25644ae82fd0e4535b60058007009135ae330872702b201f42c0861916960ddc391466184ee09e4285836b06ea0e84330872888ab0e9c69342e588aa0b926b4c7070a02144c3934b9f80c6056403e85810c322d2c6328bc506ea1c9c693868a8bfb0a445cf833d0bf90b9613a827700e20b926aec27906860d1c19c87811aab27243b74a3b84fa09cc13b829114761db2697c4e517d5349e088836c9a130e541bf877c992b14b43494ba788920b725cbcbbf174e21ba296c6e1029214b43b281110ec609cc13a827705be1d4c53282cf0e8914b6296804f0e8a09cc13b82c28a5b1b840a4867915f21c8c2968881172e1d9a296c27504ee0184031852c8dc332543708cd182ba02e40984cbd8df22dbc3b0452d8ea614b43634c9582de1aba645c501167a15342408c798c063342638c15d16c530d66848c35109e0d1c41d4c3586920d0c41f47c1939219244c246358c6a1f02615c3491121082625482089733041c1c88b6a971708f406b4af5869a040a156c34908260ab21e9c38f071221020b5c16b07a525be4ce81eb12dd2bbe2b084fa93fb0b044fe4ac188de0bd2197c48f0926)))) (q (q (ReplayFast.packedGroup 6 0x1c7c29d863313321cea217c50505ca35e408e86ed04ea09dc1bc83bf158e10bc3978656885f129c25488af0c8619920e8cd79085e08140e8843b026e193e3b187770d9619f41c48a8c885f35e4376842f026e1d8c3bb867d071231b41df46119686047a0e8c77f0ef2074436745e38bda0d7432786110bc610ec22186ce8bc735e42f1468384ea09e425384a90e39193e6bc811d0dda09d413c87450e961d343388749096a0ddc28287470c7e32aa308cd79023a09d413c82050c221d143a5874d0ce21d2425a815b06ee14143a3860b0c7f2dbc3098c4f0de9184610285ed06ba35e421785e3826e10cc3bc41378bc60de409b45e3823a258c67c8764885f14dc21d877f0ef2056c085863e86bb35e408e86ed0ea61d643ad8757096a0ddc2828959077e12a45638657087a1b146838204823b04743a7835d08661e121e0c2e504110d761e0827906ba1dec54a8789023a10d43a7435d885e1e0408e874f04ea0d7432f875d0ed20e2437681bf023e0c2c30985e3179e2b4a1e0c35d023a1d3c217878104ea09dc32783b50ef60f0432f8a650eb90f0634e864f0ef604241e0842f0f0205543b4811d0e9e0e243c28d7915da184430f80a90b9e19645a68b77023d193e13b82790a261c6421787810d3a05543b4811d0e9e0e2437689ec878310bc3c0869d02aa0d743b4811d0e9e0e24376827504ee09e43c48551196a2cac309865f0c061d74327877b0a262e6438c435d8d0610bc3c0811d0e9e1da41c486ed02b20f0430c8581178e1b441728bbf0eb9047621787810ed204743c2835d0ef60ddc57086d10ee62a34341477395c21b443b986130b4a17b4437875c95c304743c287730c3e173c10284310f1229645bb869c94b30ec46924773885e1e043b4835d0ef60ddc08e8d790b1b1bb41df435d86ba115434e435d885e1e0432d878904f209dc2898719023a35e4376835c823b10bc3c086ed04ee09e408e85130cb61c643c485511a4a0e9c34e835d82aa041c570411d9a4a1dec1f583df06ba0ec408e849f0b1a2d3408f458d885e1e043b483770dda2cba08ec69d021210bc3c081550ed20ddc376858d0cb202a408e8adf0c2a0f022c6c42f0f0205543b483770dda0f042b18b4d023e10bc3c085250b1a143438c435d885e1da43bd83eb07be09e424d8789076e013c1ae877305d229cc4c08cc3142702e45cb498184e609e451e831714e50d76280842f0f021da41bb868318ca184c301898106ba04141f4815d168a189a4c0c12f0ed209cc4c08307142526063b482730e7f26541818980885f10bc52c874f173e0e7c3bd832d0e7e1dca5cfcc03173d1cfe3b482e90e7d2e5e13c89908e7f10bc11f875d04ea09e439f8b358522295a52cc769172e29643bd866112b52966217823f0eba09cc13b82b1147110be0038b35085e1e245ae8055085e1e242a7877b166a1d3c3b4827304ea09dc52c875d056228e45cbc27d0e7d10be59a874f085e1e1259acb3507561e242188784966b349459a4b41800e2d745d58052966b001c595856516ba2d7c02a4b2b8e9e1e14217878895a706f436849f7882608bc4fb42d58c26178c30b85fb19220a4409e82d49423155c50842d984ea09e425382d8959308f44cb8b10941b08cc541472b84ee09e43108c050a021caa36bc27704f2140c28086d70a261b9236ac27504f2129c25486d493ff0f7c1f2841e938f15441328ac9176d1bee25486fa933b258c376871f081a188a4b4c57118dd258e13a8279094e12a46be495b857e2e024acc27504f21bdc5b787548ccb09d413c866491d7155c376827504f2133450682d989520b62457c27504f21af45b786c88e5b09d413c86b116de1a92392c27504f2129c2548d748e3b1db45b786fc8ddb1c74392872d0dd91ca61398275010e2762376c6ed0e51203e2af85530f051ce60a380fc8e5f10e416e47298e521cea396c33d066e1cd2395c7770a261c52394cd5d0ec91c7e21d843d0eb20b9436646ed8dda1ca419c83410e3d1ca639a833b18821cfa376c3350dda1c92393c1bd0cfd1c96392876f0ec21cdc1a38c410ee51c963b083430e6d1c8e34c83b10e951c8617286c68e3f31043b4471d866a1bb2327c2b10c9d1c1e38885130ed91bc60df8cc68ddb09d413c8c208dc7222433f46d9837a012236ac6d516de1b8a361c223166901de091815100ed1afe0de89968d1709cc13a8a3f0d15086e0e9821b0432150c407468b8d161b0c595895b0db20f7c1f2841f12b6091c35f46d98db21aac0c389c68db3065435546c392b61a2c11d86bf93fe0644355468b8db605bc3554671887a10ec36182e50e850cae25284a706561d1a2e3c25d039516564ce830514f9120e2a1852485b31c145b7877484130fa40cf41d186f2179208fc71d03a2047c397827304ea09dc52c872104121c7c16c868b12f21c9c158895914710b6624182098b8e1ca438e827503a209dc52c8721040a1afc03284431802047c39782790cb619c402787270d160df40aa83c10c26178c2ca82d901820a443928b6f06661bc425782088d530ddc3054671823e1cbc32d872703a20424027868a8cb70e9461645ed84ea09dc52c452f95a614bc4b445c7823e1cbc2a7872703a22eac38f827504ee2964376872083a308140e881c884131cb410486a883a319c408f872f0016001c006865b03a2) (ReplayFast.packedGroup 6 0x1cbc3af436b80b61dac060869f06da048408e82d90dda19841b587830ebe155c1df86130c3e18842e784430da60dc4102436d86ea349c68441378aaa04da131c05b0e0a030434f8121023a0b6437682630cc2349c3c183750aae0dac3af83bf0c26187c31085cf088610bc369436b80b6030434f827704f230942a2827505b9098e02d870501821a7c3b5811d0efa0db43c1826306ea0dfc692875084c71df413185550ab21e1c1028be9047e1b4c3a885e50ebd098e13186d306d6048416c86ed0cae17fc1ae85d484c70b6417282050ebe08b41e185c504c6055c34281bd1a421e1c09b8750878704843018621174610ec3a88be90f0d0db602d877d0e0a030434f8121023a0b643b5855706ee0db4309861f0c420f0c2e7842f840a08b454143c386d61b4a1b6c5570b19048613b827909fe1414612877c818309341f481a3023a016c09080c10f06055437685570ed60db41e1861f0b9e0dc654182370d710dae221843d0ebe08fc3c340c1823a016c23681210ed60db4083811b049a00341b583710aaa15643c38205023e08fc5cf816d073e04643be85d50dda002c29880c10de10dae13b827909fe14143be839f06d50dc608e805b08da04843b5836d05b209d413b82790c621d7c172823f06e21b4c3c38b6d0efa10f421787748c63047402d846d02421dac1b682d9020e18fc3c38b9f073e1df431886d318320812318c4430cae170c318463f823a016c23681210ed60db416c843b0cae170c692839f0efa18c659f85d5865a1dd21b6c27704f20dd41c1838d0efa0db43c14121823609dc13c812106ea35cc1c383990ec60db61b6836b028214f41e841218baa0474376863f0ea604840aa815302a21d9408f8679065a06fc3b087350c621d9a090c63f0baa1d4c0e8811d0a9a04843638205023a15340838c188243140c0838443024118fe2ea81d1023a1534281810705ca17b411f86c70cf21d9c0a8843d024319742c981208bab04742408d3888db016c23685030baa1d42236c05b0c2211b2319c32d0eea09cc13a823f0ebe1d0413e829114691846308839b072e1daa308c75107321d12236c05b023a17543a887450a9a120423645d58236256a02dc05b0a5b196c13c8a9517010c1e1838980834708140d1442f999a2cfa0e8c11d04ea09e4296413f8aaa09d413c86710cae129c254867b0e8d04de21d8cd880b704dc0038b5d1682016a09bc11d027e04dc3b187770aae1bb4139827703a21d2411f8757085e19f402782cf0d2e0dd40838b6a885f1bb45db86130c3e16942e78265040a21bc36541d18aae1bb41c481d10cfa056430883c70d96187c10285cf04c907460df8baf023d04de09b813f03a210bc10285d48c2305645f7892a8bab09341f481a2885f14ec376830b0c26180c2ea8ba3047e10ba2eac53b023a1bb413a82790e8a12d43a38b6f097e1bd229dc37706f21d12217c11d0dda1d4c25a853a826f074409f874b085e04742ac876506fe08fc3ac8ba3026e183422185cf0d9a0994393442f8e961d941bf82050d9a08fc2f2875883a304fc08e81d1057e042c1398277059e0dd4391842f0ab23062217c27704e60b3c1d88007023e06fc02941d1823a1bb40e88a590d2628441be861515be32ba0e8c27304ee07441d882ce83a30ddc08e84b50aae08fc28286ed04ea09e40e887250d221a545b78689097e081434384430c42184c1df41d18dda07445a1820483a30ddc0aa86ed023a284430a8adf15fe12d411f861103a22d3435d41d1823a155c37681d112b2110c5d88b4d0da90746376855709522ec42218b4d0dbd04fe08e827504ee09e46bc81d1027e1d9c3bf8779096a0ddc3b88b6f0e0210bc2ea82050d9e110c5b6875a8bab1bb425f442f84ea09e425a877116de1c04254850506ee1bb45d886210d36184c3058159009e1a0209fc1d11af21bb409f87630eee10bc3ab82e50bda1b2c1b1867c885f10bc2d285d48bc71bb45a145d5887617543768cf50c3e173c57845d5840a1b2c03281a6885f1bb43098a4d1a5a1a5c027867c827f141409f8d79023a1d9421787651af204741398c750e7610344ce8303148510be38f89630cae170c2ea82bf0e4634921aec2e9197104fe6bc811d0dda04fc1ae85ed085e10ec21e87530d8a12d41bb82050a77256425fc22d189910be6bc811d04ea09e421784bf0a5b129c2548cbc897f1bb45d88693076214b2217cd790a0a047437684b506ee0efc3098621095210bc207872c885f1bb45aa435d8a0a047433c84b506ee1994254835d0c42184c337435d887610f433b82e50cd104fe0858505023a1bb40ac8d2d0c2604fc2538c6906b904fe3768d2d0c26047413a8279027e1d845b786f909520d76310843b087a1c843a9413f8dda34b43098377027e0d742548621087610f43aa82e50d910d763768d2d0c26056429d8621187e12fc6b28363040a22ba09fc6ed1a5a187c309815904ea09e41ae853b0c42129419980c1027e0184031842e8a7710ec21e842f92b20b94457435d8dda34b430981590952188421d843d06ba08141168d6486bb09d413b827916da1b120e8cd79023a09d413c85e303a21d143a5874d0ce21d2433a84b506ee14145a5863f0e8d074608e827504ee09e40e8835d085e1d9c3bf8779096a2db43b8442f83a20d741728d79023a193c282842f12c6)) (q (ReplayFast.packedGroup 6 0x53c131401580b6047413b827903a21c3c3b585130a9a1d8c28080150ea60b9411f86c70ece10f4317840d0e69005639a81cd04ee0f7c1f28275002a295414e841f14cd00560e6811d0ed6153413c827700b61c3c28987630a02023c0e880c50e8a0fac1ef849b04da09d4159820b08fe068c52b835714b60eb4349815b0876110422182d30ece0f5c00a86c7037a174c33c8285002201da0adc27904ee016c38785130ec6140408e854d03a21bb432b85ff0bd60c840ad420b8dda09d452f82d1053a188a0e6c08f04e609d451a873503470a440adc32d0ec1023e13b827302b628e40ad86ed023a1dac13c827700b61c3c28987630eca0dec09b86130c062e0c280835b011e15340e88621088210fc062826d034611fc1eb85970ba617c413f82d504e1068e1f583df093604820adc7650dda04743b5827904ee016c38785130ec60dec09b854d0c2614040e8862108861b1c220843f07d60f7c24d827505a2068c52f820502b604742a680c504da11fc1eb85d304fe0a1400882ad0d5d068e13982751469005623f8014829f1cdc1748708827f1d5c174832d0ea904de2ab83be818b031413b8a16826709cc13b827914720c0c531412184ee29a2062c12100b604741f583df04e609dc13c8133018a0d54289854f09361c6c24081a31489031609980c5047e048415f811d07d60f7c09b849b027e1204003814f180635c20a7c27304f20ee4097897e827f1df4158875e826f04cc09b83af12b504de37580c48267048409b8375026630b409f4137826e14b40a741a384fa1c220a7c11d00b609e413b81370a2604841f583df04e6126c38d84810582291209bc0c5047e048415f805b023a1bb41f583df029e155c1df86170bf6190409b870d0eae068c1da83b3021614340e6847d093e335c37b84a9045a13320e6c50d02ba043c15f86ed07d2001c0cf81cd090a1b7c66b86f700ae12a41ae80690c4e1d520e6c273148a09f439941a3823a04841f583df04e6068c24d875f09020b0452841a380b61c3406283eb07be14342b181a3093e149a0d1c6ed198a1a440878cd0826f0ac409b86fd023a1bb425f810a826f0ac413a827916de016c3898121057e04741f583df034604dc24d83b30efa120453c41a3857e0ed4090805b0dda09cc13a870906a609f451d8a36826f14343418cd7021604dc372414f8eee0ac43ac40c58242016c13b827908661c5c2898779018a0c34139827504ee09e45b6875b05620932062c43304f209dc02d87170a261de413a80c50ee22db4659875a818b09e41398a3d023a0484219805b0e2e09e413b85130ef20dfc4ad81a30efe053c253810f07d60f7c1b5849f09362c646588c7b15ae1c046bb80c5023e2ccc1168974829f129c13c82770a261de43768481090a1e1c374850d15fa335c0e68701018a0d7430085f70b6e184c105830b0c16088c08f814f162d0dae13c8a728347256c13c827700b610cc38b8513024204741f583df03460c345ae849b0f0e098e2408a72834710cc13181a30eb5098e219827904ee016c38b85130ef20484158827304ee09365de873c834709d413b827916d904fe15f8611072a0db434f4137846630e2099c38906fe1dda090c12108661d9a090c11d0242156421a876b04f209dc02d870f0a261d8c37681330d26043c3708375075e1d943578237189904ce08483851831048615f811f037e325a085c2050411016e090843500b5030611b86b480b70474090854d0a060fac1ef805b09361bb413a82790216030433081330e8a1d24240813716de1d1c253863705d2181453e86070b860f24320813f0cae13243a68439197d04de09987450242042c060811d0dda19843a486f509520dac19687468267042c2dd80c182420474060869309020fac1ef805b093609cc13a868d13fe275a085c10b0182047409086990d2612046b9854d0a06304c28e8133151d042e09081371a4e068c3b287770702042a0d1c1370182325408e8121049a0fa41b881a2826f09dc13c805b026e0ecc612853d023a04843a2874b06e2047c00682630196345c11e8ab084c709dc13c805b026e0ecc612853d023a04843a2874b06e2047c37a80ab1a2e1b7209bc375023a04842a685030dda0e9c09b83c303a21d9413186f887870dd41d3811d0242042c1ba85030902153437688a086e3140c0ad8c128217048408e84810a060fac1ef805b093609d44b1877702160dc45c183c30efe08fc3ac842f05a2297a217c54d0a0618843268cc8878712042a6899d0e750dc6240854d0a0631e21b5c35d0bf21812131c2630ea60dac2e68657088610bc3634137823a04842a685030dda04dc0e8876504c61d4c1b5865708861b1c597820486d72b1c1df42638dda0b942f6823f0d8e19e43b38d2d087a2a6a09bc27504f22dbc08e81210a9a140c1f583df00b6126c13b8481026e1dbc4b187770c0a0ba42e18a6d14c2195c168871f0eb208fc3bf413782420474240827504f22dbc2a68503026e1db40858a8f0a3904de090811d096a129c240854d0a06304c28e815902b6193433e8205180a17b436584430ead0486060805b023a09d413c876b0d3e098c5b7877502421d442dd8783096a11543be412180b609d413c826316de1dd4060869f0242047416c876b04ee0db41b5877d096a2cfc3c185c30c661e1c2aa81370cae) (q (ReplayFast.packedGroup 6 0x54120888d0196073467485e30d19074600a888d132e002c00386d8826f04dc00a888d06a209040e68015011e09cc13a82790416162c27289f2826f00544468351048226140e68275011e1bb40068273000e03b410d80bf03f227ec0e88137011e09cc18189dc8437005412080ed01d222344cb89850196002c0038ce913a6361a105c08f0dda07465e58764839b08144cb415f8e7a057c00a824104ea09e45b7808f0dda0f7c13983e5039a074420e85de83a3023c00a827304ea09e40768767061a162c4fa89eb09ca0a7450241cd802a26141f5800d04ee09e428981e10346056c3bf41a386a218220afc0cb002a2614120827504f22dbc04786ed07d6003413b868b06a21cf43bf8767026e0c3428981e119d233b434d4137811e09cc13a827913ea27ac14f8940818b12ac1ae408f8346057c0478137018a005408e86b5101e08ac37f888d132e06f433f803f0dc5068e0af808f026e031400a800b04e6001c13a82791392047435a876f046208ac37386ff092a22344cb876505ca06f43ac80490cfe0a4401f894b12ae0c0c4aa411d802a1bb4005800719ca0472047c13f0346023c0af8782811f04fc1ef83e5083a057c09b8223002a1ad4118822b0dce1bfc258808e8347057c09f84310efd057e09b815b8dda33fa0a7c38d15fd04fe6208014826f0f7c09b83e5018a10740058007027e1ca4024413f87be04dc1f280c5083a09cc13a89d8826f047c102800b000e06fc0248997026e24d433341378dda001c00a811f037e002c06280490d1608144cb827913920d4444689350d621ad435281338bfa08fc35640778ce6055c376855f078e01dc30c87330b020b9414086c0818b005462080c4823b01241a8868a818b031400a800b000e0124355873b023a04862f4811e823b1bb439a8223046208ac36d86f3019633a468640c5818a088c00a86ab0de60594115811f0ada09aa062c223002a0f7c1f284b1018a15ac6728351083a13ea062c15b0dda33fc39d408f8ac233f203bc0631751016e2b68569038d005603b8121018a1a3402d80150e79016e2f6873308760474047873b00b61c2439a838314d61aaa062c121002a31d439440c18a1a14a200ac3e9002a112c0cf4015802a158c06040778242013c090815f011e031402d811d0dda0fa4385874b027e1cc408783c10a761d0c09b86170bf6067c034862706a61d1c03b832b05220c72090cb87000e015c52c801481830f7c1f28d56811f0cb400a80c504ea09e45a0874700ee023c3a18b350e61023e00a8b41018a01dc11f874d0e62047413c840d18ea29c203bc0c50e8a2a2409f4015818209e413b805b0e36144c3be801502421dd4174808f04ea2cd403b4121818204cc1968782818309dc13980c106ea00541c082cf027d03061f583df0936005408e848101820484047814f05a2153419681cd0a0214740d1864d0c42129c37d41cd811e016c0e6829100ed073613b82790e0d068e060832d07d60f7c24d8015023a1204090808f029e0b442a680c50a3a193432a85cf0c42129c0d18747044608f4690811f19c21c920d1c32d002a0fac1ef849b018a016c08e800d000e129425389650e221d1c0e98d210daa02fc39280a91329053e13a8a5e8183005408e84810a9a04cc047805b0dda09dc13c871512c6144c3bb85010a3a194c32686410e56332c22186cd01820812099c14f02660814376801507162cba099c1cd03461bb408e8015029e0e2c09b86130aae023c105822303a204cc36b86bb08861882099c11d039a082c099823700b6265c35381d30d85082e09986ed002a337c0a74133839a068c376811d002a053c1c581370c2e190408f813319961b5411c81d0826707340d186ed023a00540a7838b026e185c32081330aae0fac1ef849b00b6088c0e884c9132e082c0c689c284171a9c10d86a283a309d413c8b6f00b6047425284a70daa1c440e98964839b1bb408e8015029e0e2c09b86170c82016c0e686ef0952332c11786a6839b1bb408e8015029e0e2c09b86170c822b1c2ab808f04ee09e428981cd0952332c116822f040a074432b85010d65074622186a0839b09e413b85130dda047400a814f071604dc30a863b0266155c37e85010a39068e376811d002a053c1c581370c3e173c30985a50c2e19040478a0d040a068c0e6886f0d79073625482291995068e376811d002a053c1c581370c3e173c506815b823e081411e816704d614fc564414f82660474376801504f209dc02d871b0a261df41bb81370c2e190447583eb07be126c13a814f0e0a2dbc6608774829f08bc35c4133823a155c1de808f002a016c376827304ea09dc13c84811a7a1c6c16c85130efa0ddc09b8ac70266053c1818359146a0b4432b414f84f209dc02d871b0a2600541f583df093629bc4c08a13076d04fe062805b04ee09e438585130e91023e047801507d60f7c24d805b04e609dc13c813f148a29cc17e830514f21cfc0ad870d0a26053a0adc27504ee09e416f82dd029215141b9814f825e0eda09fc08f002a047437684810ebe1e0c17285ed047e1b4c34283630f0d023e047801507d60f7c24d86ed04e609d409f823f18ea27644eb8b9501da0c1c4c6413f802a0fac1ef849b00b6047413b82790ebe1c342408513027e29ca047c32d00ef00541f583df0936016c08e82790e82) (ReplayFast.packedGroup 6 0x22621ebc96f03e207a44ed41e787ae07b40f3896c87af25cc0f489ca8773044c007432986521f3202ac01f01ca0ee402a812700550f560b9822f12750f2e0a28ba4878f032c0a642ad8aae056401f82ac878702cc05d822a87830594034814c877f08ec674413f83a604fa1dcc01f02b601521dbc169019a33da1dacc81024e0532188c4af069e13da17ec3b505fa266c188898285fb0bf417f898a876b261c4d043af9546067a1d0c5031acd0e3e46e88db086a23ea12fc2250fd2196411687ea8417054c12f820a870308dc1a28c4c86e72a8c3fa437187c60f7420e436d90fa0cfc43d436b867a24421b1c2cd050d0d761f1849e86b7312c4784359955216846534357846e22e21a5c341121d0cc600c8056865f0d5c18089028473000c02b4221843e088411d81e0843b121c1cc851c82870e845af413f847204fc504821d0a7a050a129c1170a2e096c4858ab90a25069e0d3853704a50cb61c78bae8657142c29143218ab6116a18ecadf1a6d0c3613180fa86170fbc2504307806e308a182c1170a2e2fec179825a85f70aec214852885f301bc00742f782b2304a0dac14d036a2d1a177c04b04c50bae4768aa3080d0b6620c808f05b20462172c3fd07de137c555846b085609820c0c3ff080503160c080c4800f001c1974099800e026216cc0070a1d0b5600384b2822b001c08a42d3800e2ba2168c00717ad0b060038b5a8567001c5d042b1800e3502080c00702010a8e003894e8543001c248429b800e1132148c00717e10a160038bf48503001c5fb40cf800e033a13fc007158509e6003844e84ef001c43a4275800e2cda139c00715d509c6003864a84db001c56c4263800e2a5a069c00701a5003e003800e84c3001c1f6425d86fa2f8a0a7c155029d093625489f6848b11dc177423f86a22fe2115c007137108362a98cc88417054c21142098aca2f22102c0cb044106a60d482b88287050c13541f9819a0cc20f5c55304c907962b184608017055c2ae800a83a3055c68041cd8206072a0d4c39f057906062fc8b3e82bf15c4135401b869e006a0adc0071725006e25788a9019a059c0df824915ba03f400d8d1c827f150c29f866b04b504de12d81338856067a090c1ab0385047e26b84e10a9104761ea85d6821712b420440bf85f20bec17b859480ef05140a48130802b28fc03b80150536254a047c0070a2214546a04077929a005615082a71469003619e89b080172254680400780ee0034003800b08ae023c00a83df04e60f9413c8351083a1ad439d86e70eca104412389ef140a057c182894301da25da03bc15b02150036376868b0016115c104820504ba021c0e54007802a0484003861f0b9e002c047855d04c1001e00a8c41023a047c00586ed07d209cc13a871f000e067c1028b6708162e5439d4007823a047c08d800703ca003405f8765015201da08fc00b0dda0554656411d801610c408e83df0016115c04780150dda0f9409f87831796081408f8249083a265c68c86b8823b002c04780150dda04cc08e8687040a2f2c34c835107960eac219868e823b04cc00a85610016023c376827712f204742f4811f179604dc28684330e4614a209bc01507d6079400681e1130a09e44e4800b0e3e1b343b787770e2a1bfc10284ab162504ce1f481a5033d04761a88bd480ef023c00a827304f226444b984e90e7d01964a889268017074403b811d0266002c09b8007030201940fc82750cbe06f40d481cd02b61bfa0e6c1eb02e607320f5c15b0d9907360ad86cd011e005413c8759169e169c2da8bb31aa906a6672801480cb023c00a82750de619cc32f81bd0e661b04032844302e606a42d385a50b6a17145d982eb0e6e0d2c39d4181823e06040df86728303047c102800b07ca060400a86ed04e6001c13a81bf0cda0124334868b039a05cc2788933126e0a7449841d187ca023c00a83df04e609d439e841d03a2047c12489f283a300540ad8c410efd01de03a8133001604dc003804900ee07443794077800e002c03a8049023a04cc09b83e50302023c10581eb125e05cc3608077040907ae3768007001601d4024868b07ca060400a83eb001a13a403b8205023e1b04122817303be1b6c49c81eb125901de3768007001601d4024868b002a01dc1a8873a841704cc003800b00ea07e602481d18dda1a2c047801504e609d44ec84f1127d0476099800b026e001c35b86a503a2012400a811d0d6a056c08f8249039907460de86a10d5609d432f86ad0886005437682791392179c3584133826e0054376827504f200f434589c906a2074435b86ab0d4a1ac435a81330cbe06f4356820d0d4104ce35581330ccd0746005813707ca06040e881f90456082c376803d0d160054139827909d203bc4a8422b8e6a00fc33c420b802a1bb401e868b06a2023c105873b02b6081436081731355082e04786ed007e082c33f867902e619a41028c4d06ea35ea0fcc6f3007e19b20e8c1f9001604dc1f2818107be09cc13a873d083a061c0e8421b87122b3a105c08f04e609d44d4829f134d07e60de820883a326ec4df82a313690736047893e82bf023c13a829f055227e209bc0150dda002c003888d039a057c09b868b0d7e012209bc0150962261444681cd011e1bb41f5800d06a2265c22581370e761cd40e881f903c2337c27e874083f3))))) (q (q (q (ReplayFast.packedGroup 6 0x5a422e8d290c7a080c2cd84ff033d166e0dd81be81d3166c035805901d202dc02b40e981d218a22cdc59b01d201ac314812f059e04ac0d6890a8b3703a40358b2d0c5110de21b859a8463001402940ad92f6283c0568a1a81d303a40af815d00d6324c4ef81bf04620f7c06b83d905320a7a074c14508be03a469f81a1040607ec12b86368c7f01441314097812e2862265c63d0406132c4f3463798fa093a256c06b095915762b4855c8b0f35841d945758ad2023c50c447988f218da288c511034111de68189d90ca211da0baca01135605d449f418f941626b40c7894484df279449e89dd134a00444ea411d84de04742ba40d183c6161c068463d88d6356a31bc1fd181a080a159c039056508c6118880b0fda08cc412463393fa27a2318c8230862209a317c09b03bd188e0e086218ade2e32011c023190105160a280ff02560594263415f82ce057a309c60705c518462f481ca8257007c131812a8c1320943fd82290fd905160a28ae48c0f0fec26242318462232411a887086ab31f4130408b86aa022a302c1ab0b82070409f819a8b8306ac2e041818a92060425d404180220102300c09b03c517f65008195127d17e66bb81ca8bef31cc0318b528bcb06bc66a44df89be1354139846b0615168e04d81e08773168c643425b8772096a0e1c5e511c507060e181c0821712c408545f1960e2a8a085c279021517b6464840f118d17ae5b8884e8bcb313446041e9939a07a44bd410b821609ca256c1c1171a072a0e1c06b03850c066148aa285fb12b417e8315060116c62b585b08ba7174c2f2410b82f6042a2f3c87d179621c204fca8b0137027c04d814c8bc719642f187ed081e21fa2f1c41314fd13d62b084f48b8726242f185c28baf175c48545d38826174c46b45e58ba620422f1c989133e0c4c54045df83a634521b3c3670a9110761f083db0839175e5b086248bab0e341c587d889e7150c29e84f285370a6c17145d38822103440945c394a60c54527442d945a25f418a8a28811f15a40474221819608820d4c42d035116b62388c5e877f032c1df41438aca050a089c06b0381029608980a48a5f0e0c645437d86fa14ba0bac18f02e90d5e1ab88ad045e235225bc23b162107be0f78a02862f288c507831712f5024660a85ad012112ce25b841e86030c042598a4a8b7715345dc45b7907e1ff4406434b8696245a2dac56909e9169e3dd8821159a202a2d0c97d03d2273a27fc3e7085613fc2a44597858213ea256c9bd095a292417e436b86860d241b542a992ba29041548a768b2b09d42a44187935e061c4a34085810a078a237c46f040116362358bea846308c411b86588b17143427d455d891e124c05ec27508c102d605a80bd001d0a4608982908aa70bbc07c454f963a05f22a2cd3f08c114ee0c084c48a6315a422e84db011d031640187fb103e2074062881a8a472dcc3df4515850a110a25ac3930fa5097e0e984b4844b08943de83890f7d08961c68cee82ff112c0bf41bf844a097a0dec01f190101ae0358083010e14b40de851511da06fc0cf819b0fea0f841ed85d1157e15bc2988b7d0a4514c614b8003153e11ea296c53f185d14560358515183e11820c4c01707ea0622293c0070a4906260c485748a2b01ac0de81bf0cbe158c2b780870a2a251c29181951441148e40c87e31016208429188268a2b27640108515033d126e1ec83e30935148e4378ae715e514561ed8a9e898f131c080406b837a242c0354369858a2eba035c36900d6148c0de856908ba14521b4c5230ad206f422e8369161a12c4047819a86d3117429184d90a4e06fc0de80870cbe148c20c8bff0a5a14c41b48c53136d14c6629894c8a5b021c291841918a60052293c45d0a4613640df81bd010e197c5ff827b002a251c1b489ae809b01341314369830e0da2291cd3f037a067a28ec263001e024c07e419d8856067228ac41703360a4c257808e8a2310ac2a4450f901633fc410450590162f2c41044d989b215a40478aa7085606821b4c80b104220645a887e28667051c199836905e9097e12f8659046e21aa27fc3f9097513ee2b1852488eb11ac23a820088f311e40fe44c98cb230ac43c41ef83da07bc4ca43d787ae122c1538124896f2ce425b44c7803e03fa255c55509a111b602682a2850b007c67540858a922afc25540818102021400c828508d911ce2398b14875f242c1d744c5860e0a6225fc4a91ac512d611d896489670c4c17e44ad85fa0c5c4de44ab8a220982250c7b90f3e1edc3d380ab0f5111561f084548923027458a4487922e24741c987dc88ff1f841c587de88ef060414b446d84c6053222dc1a107ce078a22ac3e70975113e2aa855711e50ca626e84ef0a9100de01b8328888311042278a33098a28aa227c4c3098e28b214eca0f14420a7450a444d91c623843e9444381ba03a40a6444193ce279426089e0887f1584292443d8a8614f427a4439825a04a40a6442f862e07c45ed43eb87d6288a14fca15128e0a7c507442984c631c2211c0f101be0532204c0e101e60532044c08901060532201c1090a02221a1ffc2630c790fb60098c3c86830d0432c43d589520f521f5c1f112f50fa60f88a2c87cb11d40ef43df962222341fc841e85b3002420b82d886db117467142bd88520af2047c08f0a910d061b683490682) (ReplayFast.packedGroup 6 0x8e01b8165008200840114041806e059403582a5028608f412481030372031c0204143806e0a940b280c7044600dc0b280fb01960134125816b032a0aaa011c30d0106008a063c083037902fe5fe83d7092202fc4498433110900465fe8b8f1602181c24880bf002101065fe80fb0082237c06383e90b5a1682099cd0b12e100460088878815b2cc425540a78ba6169c2f54037810e00da049ccf312c213fa01bc1650106024c01b80a701de110c0de8105015a0d3c1a685a30c0a062c41287bb10362b8c41040ad82ca020c01b81bd088603bc2f28605015a0964446834103f902b601b808302ca06f4302851501de024c035835317c2168c0c58630806f024c041833502ca01ac01b834f019a0d343138b3b124a04140568243047a170422640ad80d6143c04ac12116f900de2f28165012a34a401b81b9033e04cc2f483e707c212ec2a4857306a500de04a8093066a01ac01b83510242065c2874037812a0a8c010803708da175c0b28d29012601ac2d181211156062c26540958bca020c07a825b012a08f40dc83f308aa067a04ac5e5010603d412d810501260cd40358095024202b44928165154201ac0d484d906ea04965be880b0f76305c41140958106179407a825b0446024c03580ad124a048404a814316fa0492056c08301ea179412d8352806f024c19a806b006e03341a68325167624941f982231aa60a0a01bc5e50106059405680f908da00da056c5e5010603d412d80ad047a06e4134819f02660602056c5e5010603d412d8d5301260cd40b2806b124a0d4c1058095154206a204ac90d044e288a049c08302ca025406e827f037a024c302803a8127059404180950886024c00f840101de02b406b8341069e168c0de847b181207f2056c08302ca0254049801f080206f422180ef015a22341a085e503fa096626b84e104b2047a056c5a30106179423d8c8318a60b841ec8292812b17940418165012a098c07c846d018e0324066803713b2309c2d184e509d611cc0f78197015900de06680c9018e31841938037052e0dcc18083e3160e2c545fd8abb06ce0d4c2b083ba891709642a443f38bca06e413483338266152214bc19f0fea0f8414b4263812a01ac492847a84b71374277832904b30964288420b97c2050c6468c29041502562f2808319060084629833305c2098c1ec83db07e603d40d0819f012a096412a825b03720ca4100803b0496081425c8292841714b414a41258fda202c3dd881b0416207a008c48b024a00444b5454f80d62492226cb7d0899100601c800e866711b45d640d591da10042a780d5066506a65be81a88c671f2c438887d168621e22d1c06b0841116e2728420889f035c4468352889b1fb440d8825104232943dd435d87b20d721eac44d03850d0604d825508b5009e12a8c330b4500460138010832b0654510428396fa1412020c6590bc621b443d87ed10b20d0422783d480230104008828283030f9c0c0461398e204c408685a30476078a2f6c29307c206822d3c5a7179617b22e5c40d0b9517b62e985ec8b4f18cc30985a68c67104c20788f28bd72f2c2f54613882223d22fec01f00ad109e12181ca832317f40c8819312bd06de21381b68b1f05442c743338a860cca201c38708050ed600f83b48a4f1584293418f8bca063a304cb4d0395063e0c785488bcf01c40e341b7836e067a2dbcc49093a032c63845a792422f2c46b459b8136076a1f4c3e912f914b617082df08a20a62291c02d1a95130650e8a210982288a171c2f905c513fe472840f11cd13662b28b5e88df18d423742d585aa22a2243c857109e0e4c3e3447f890e11fc1c68399124513362ab84cc82f305e4125436787920d9a06ac3e301aa34ea1b2c15d02b60c32155c5a7102d0a9653a8365054a0aac4a6436594860a9c4af4205840a092a19cc3470672247a122c2450c2614ec1b28d04897f263c2f34303948629c41818a7a832b06544a3447788ee0e641cb882e88ef1f241ca87bc88df148c41d434b90762f2c40641f583ea077c06380fa84df237c1b5834a8147028c23782f4837f05e4065815b163505d60968129150a03a60968129198d00960ba80e90049063e2158257034105d60128175028903a62b480e9095905d622e84d881d317a4012c0e904de00946bb84fe808708ac0e0402582ea057c1378025016e02e40a281bf01ae12fc021402584de00940ae8b1b019203a4314856f08ed05d62cd8024808701ac02b402584de03a40ba8025017214b458885b6804b09bc0ba80b9044e02dc074806b00ae0afc486818f13e226b44a28011004a010a0bac26f164e057c137815d025e34a4455815f01d205d22dbc18b0c110d5e1ab85b68c27052429d459b81d2343a2bbc1590aed13fe2b184ac834b202c4138821138e1e3a0bac457038206940ba426f84de03a42968b1102be11ec455426f81d209ba265c633102d09be035845700b2343c15f896704dd12fe5f4835288eb0fec12741a9901620943fd88270f7612fc40d40e981d206a422f8b7f0c6e30720d4c0e90c6e01ac0d48b5d00b106a622e80e9176a05a4309845f16fe06a469484750c6e117c22e84ff033e166c31984ca88eb1174074845f0c6e01ac02c8b5d017211d46ad82028c272ca41e586128c7b2bec0e0463781d22fa40358b2d01d22ed422f89df17ca)) (q (ReplayFast.packedGroup 6 0x6fc00281ef0c662a7c14f417f8092078450c817f06e101962f482410962004403281ca836706cc2f489850022072c2b482571a8906ce2f4888d0366070205ec5e9038e12c4120809503ae2234107849704ea02f41728c3682f705ec0e040bd812a22340e3820f09ca15a40eb84970179071e05c81428347261412084b10ad6068c1a8823f09ee16c40ec830a838707040d680fa837b11742ba40458b0a1034022415b803a056a0dcc2c900ad012e0d5804b066506de2c985f48363316c2ce862d03da130c18a851b091906062ce862d030106a624284a90999063e19f8d1282eb334c0f24153881e209a0a5c153182104ae216830f061228c2029c01100a5047e13685288227004402c4101817216da07dc011025503a62a3818e814b0fbc26f407d80fa18e4190408f954e13b40a24073807e1fda038c149150e14b2032c56909ed016e5e88b2104e5010e0ae80a480630574008810f0062010c032805b01f631c407e802b0492136c04a808f0892112c039405b80ca00c4021807101fe14c4021803100e2016c07f406582ba00c40218065014b03f407f80718022006431f805680db06b40e040698762176a032c05b00ca138c12484ac80cb092400881cb006230c202dc2490129010e05880b700b6092406d804318e1016e087815d006202c405b804d84ee0402018c031002217f4018835100ca0134034404f8b6a072a026c03106a201940ae804d00da013c1d98011069e016c2eb8512809f0ea4614804e80db0194018834f06a2043c0ae806d07661584286853a80db01341a7810f02ba131422883e3170a223400883510062016c28b82db023e0ca4101862e80cb057444e405b821e0bcc57e805b0bb60bc458a851717120f8c26285d680b70ecc1b08aa3009e16f4262404f85ba06dc16f404d80620d3c1a88011009a0bcc03485db04720bc414a85170bae2e22026c03106a20044087815d0bd204c43128513076606e40e5403182ba00c431f8b6280630044018807100b60044026803100e206a40e3404d806215a40d48071022500c6018810f02ba04c402681b100620144026822b02960d3c05282f300da0a5464f85e907620dd4027801102ba00c408780510379013e1a883350022088c07b804e809b00c40878c9f0bd20ec41ba814b069e0d4419a801101d205d409b804d00660bcc1e58223009f13c427489d9009d00c605b810f088602c4115801105f202e406e815d198e04dc018888d093a0f9c03241bd96ae0f2a0dcc5690b16147c247849309ae16520d4c24918dd06964ef8a210986288a08ac11505e9012e2a1853f163a012a0c7c53f04220f920c5c15f03890606232848882fb12542cb41798aae0d2401f8ba882ef08e4074805882d70a9c5ed416588422ce4012415b802234720a1c011165904ce00881c4824b1174171412187de139406a8d5a820b152408f885b04e1037e29f848281ab148428f846b06a9031e1f881f2817f0ac427940a782b22a4a051c457012b00440e540898b960742043c5cf03d5020e041855b196d020e4268555109d020654c807880eb0c4c162835880cf09bc46f836b0671019606e80b7016206840cf822b18e1013e0e180650349012600280090091013601480728097084c0be4047831e2a92022c539193100ee166852a8073116464d403786461242011c3f502ed004600881650096008c05c80448047008c008804b01020a8a011c023002205940358d31007200ec07582ef006e0ed201dc0390022012c0b28081061900e62a78022806f0044033815b171d008e0438011006e02e40118011006e0efc05c816500d6088c12382430096013c5d68039061a2a4419a80e3010602240e08c71087204340888301056e00ec05185ed069a2df4026834b14e2299c521899314ee09f4197403b95220c0419a8243044617b41a68282807300dc1218011009601ac177808905a2048401d40378022059401b8023016e011201bc01102ca00e405b80b101b600da01cc04700220594025830d01c601d4274822716ba0d4c0418089064a0b4c638810d0072310c1f9820480eb0594008804b008e0c340718083011231c421c8075069e09240e085f10bd901d6008804b021a10040278bad00d60fac2f185c316fa1fba023c01102ca012c0238023008b02c402240478022013c025804705de0a140778a5d06c9011e023801102ca038c04a84e9044e2d741a9808305a601d401d409581c60cd41118011009e2eb44ec8165012a0d441248241010631c42cd84be812b0044071804b0106022421c810d05a200ec04a823d03722be413480d506a502560bc81c080eb0d7403a81b902f101d60e0823d02f901a657e8586809b169c0538504808f00440b282ef01f50116177803785020ed2011c01102ca154a008c095002200dc0348165008e011428e8023002201ac04a841d01be0f0414881a0802302540348023006e05940358075028a0dc42108d3109a6139c0fa81bd01f6013414380bf00210256011806b084201062f481c08047021c01b8145006e01ac0118247048601045d682cd079a025461a8a1c808305940118243044600dc03582a50082036c00f80b30502053408280c71a860dd40908124818f00dc152806b012a04ca020c037054a05940118243048e088c0358bfd01f601340208bcd071d010646f81950a09) (q (ReplayFast.packedGroup 6 0x18342c98d3681c70e341c1884f0216212a070cafd00d6003c2c540af81c203cc0d68b6303420f6c215817a80b72d2401240418396159c5e88b21025d00ee2f48658803b1174071401382c60eb4098400d8022062a000c011000200ec00e8a9f07ba0a2c0788c0b16ae00a4006820104760954300400d800203dc006803b0516301c1f584c10cb100360ad801d05120b34000801d153e0f641208b1f00760a2c12383dd0092077c4c78c07048e03dc0fc83cf00821fbc4478891001a21e2000cc9f007625ec14581ef0406301c075843d003a2a7c1ed83d90a4e288c0098a2f0002278a009c51b062a225a000c03b12f6004c14580eb097a288c10181ef032605c40d8805b0b32289429189b3015e00044e840eb80760a2c10181ef180e069432c403b82020074144828b180e0b3401d80eb01da110427c8d4308fe287a080c28b003a2a7c1ee8c07181600a407580ed0172040422084f905ad016e0c083ec8047016c22d40018b562a74103818d08ce0004011402b838e059c0df81c9036600ac09383fe839331540e3c167098d06fe6428144837313941278097158202f421041af89ca0a1c12783fb07f2126c5f28bd8834f0fec193417d838225a4649417b954e03220bbcab707d904b61e98851072a20ea092c021037101f60ac807c823f05141f784e502c904660b0889c821b158c56a4105820e069a06bc2c1154d030e0a08738815f0bcc06b8ab88133059c0658c5c805f033456d8b0301fa00bc04c409f910610c443f4081810224aa042c2750109026e1f6851b086d01a60098068811b2dfc1a9406987da167c2c485990bde07c4061808d070e02ba02dcc7f01ee01ac27283ef01da093c2bd8049012e111c1fc835d07be13f40f181fa805b016c50c802d0135013602680ff00d2027c5e8817d00e102ce09282bc813f013407f84b70542158c2a4806b0092291c0fd406980d60124034404d809a037c27d858b096e11e2026c0b3017602e40be82a107de01340388bd0809b158c27e85490a162a7c01280e502320132034c1ff01be13ec25b8a46805b06b40cd400f88e2003c24c802d03c20434623815d00d204c2016c10f001e12641ed815d168a0f1c04f400f88e204142b1800f0182047c0ee81f70059047e00781050ac603046238b2508e22f4408f81770062127c0fb817b043d003e238810504ea158c018851f051a31ec24f8549025a085c0ea8215087200940148019001d04b609681290762158c5cd8331004905de01881610ace31ec1354157953234b2082c03118f617e206dc0110c11016e0d78ce6806300c406d848f092612542b0819b034209e41f08509020a016c0a280dd87622ad206dc4e70aba0192067c0db01b203740a2402d817205745e88b2500ee227459386010032033c016821e825f0304288412b8bb62b0207cc5d5096a23a2073c0db01ce0ed2071c3ef08d60982064cc7d083d01c669f857b1ab60fbc5f588b301a90106095897a806f12b404a40338066348455a4033806e07341a884211a422d7401980371a220e3a01bc0370c4622040ae8011008207440e683511a7e34841438071004a038c63881a080e30ff44948438808306b40e080378ade31dc01981cd06a2348401b8ba70ca234fc15d4037837615bc44081cd1a42004463780e302ed00ce0e6834d16ba057401983a3079200dc0208607098a11446a681cd1a4205741a6803307922d741d18037060204ca020c129006500de0e3829319e2043c28c40339a4200dc5d68032806f34840088331006d00ce0e680e3044605741e885410a7e152c57c834d170a04bc1a88b5d1a4200440388009060e00cc08781111a0a03241708301150e0f9c607861304420bf41008041094206fc0308156819307340388033069a057407183d10a7e2be45c2812f06a22d7414983e30936184c100820480e307341a68d21052a0a641f08071039a0d3414a80e302ba220457c80110bce053201bc15d07a214f409781cd069a348407c83cb165203241938c6107c20f8c296803706de0aea097c127025e00440e680b1016e110c1158af9110207220abc15716e9074600c812916ad07360088b05039901060208872838f0c1c14a4041919e234445d889b1159002e020800a83670064263400b80221e640df886100c6217c434800b10ca00443cc815902f21f92005c00b069a218c19a885f00221e640df886110d21f9401f841316b2178403c400b90d206fc42f801102062c1442e81b3001506fe434885f037e0cd41a48865160a00440e4886910be06fc19a8349020621920dfc85f10d200443cc81bf10ca155c5db86190b021f9401f8078837f18f40df885d020603dc42f88690fca104c0088799007e252469f83ae837f18f411181bf10ce217c43480110f32055c2ac8c110b9219041118b05069a218c25384d108261f920dfc011156506ce11b87e48347224c628891880172174433886100161e620c2cd19030a064c4e0417f82120972085c56f073e2dfa05ec5630a1631f204bc57b1ab5013e02782410962025c27a8493130a11c44468aef069e2e140858040812f013c44684b107fa019416085d10a4d013e02781b3017a0d7c0d040658bd20252027c5e9048212c4008804f017a17a40d987c1034622344c2824109620044032833509d62e140bf81cb138a07040de8419012e) (ReplayFast.packedGroup 6 0x1ecc01f809d12121564444409d802220a446c87b3007e3104482855f111102360068142811300cc02c40878bca1182041c2490ae206ec0cf8cd50a8901f6031843b00f901ee0cd8cd50a62353a017c00d1659000e04a883d00061f14019884d005e21241bb80110f2605642f4802d0c160d1430b864100f621545858b4d044608f43f981a90ffd01ee41e80030f8a00cc426802f109200443c985e9005a140417b402f80061f140ae800d022200bc42a8091074e10d4415402f82220ea40984003907a00443c981510006210c046802d0676020c403807b109a0e34305861515be053c05b802f0fe501ee0418807020e0234016883d00f620442ac808710920e0c60c4087811a01ec01688110106201c0088793107a082442a8399041a021c32a40838006210c046802d094e20f419d80110f26054404e87f3090a020c03d88110466306a041c08d005a20f404e87f3090a02a40018843067600443c9815102362134041838d0c16337405086170c2a204411485f30c761ffc18c8c4505ce0ba442a88490112087204ec0031086023401684a7107a0cec008879302a2046c06d88550732120404e884d0c161c0c30e86171092102c2fd8101027e1ffc1828d5f173a0eec163828f053a208a04ec0db10aa000c421808d005a129c41e833b02d201ec4088cdb0446328c29780cb04be028c4248405022e06d2046c003108620f4620884d066e17a40794089822e145c1b785130a6e0eec15782b5159620c2017c855169a03ca001c02f188200bc03d8811069a05a4066802d0112088c1198ca3076e1fcc06781d709721054557800301760f0c04e408980221e4c0a8802f00f620440448855107a0e6424085bb0a6a306c1a3882281130234017c0110f26054441e884d071a041442a80890fe603a4017802d0106182c2428cdd0c2e2044320856702ce311413587ff0446323a017c84d01d20d3c257810102ce00ba044c10510aa213441e8109068a00b412380888213041442a884d169a0402082c84d0022039c3c94101907a03ce1c68b2f102103a6426883d0686208a073c393020101ee41e8c41005a00443c9815100f621542a683990902100c4248d81044e10d4415839f146101ee41e8c41005a32ec4158103066a208c03d827d169a1fcc24280a9024606dc18d40cf869a2b12060c34511d102760a6809d022902361a68abc805f07e4124802e8113158424a831080f70dd403d808d018202242b382bf05f62eb416140c180f602345ae80cf10760de441c80110181033e03d808d16ba0dd41c4837f108e02e60888091801a1e8a046c08d00f604b400883751102072a046c5d9025902260b08111001a04c203dc2bf00f611dc3df839b108101ee05c80cf072e20ec1ba856516be033c1c283971072351c1ba80cf072e0e1441c808d0f22206c406883d079e00b40498d51069a0cd441b8089094e0d5c11682330fde177c402810716ee2d9c2e685c50a6e01ec2dc809104a102366a883cf069a0232067c0b917e61f0a05cc2bf044902de1c98b6480f717fc2c1831f027a04d403d40a1867e0284598818e816300440208563054233445e8848a808f11c4300400d819e057405880b7024e0534115800d038609a405c80b1016e039c1158149033604dc074804681cf02e4073400d801a070206ec0dd15a103c62868b9109f6079406a8199038103ae0ac817880d30bfc034400380060aca071c14901c5009e0a4802681ab0fbc06a40e382820d02013c141004d028e0e98218811b158c046402d805a20b40518162805b00b442780f10ae6038c5bc87c681c700b4427811b01d6038c42940eb805a213c0788cbb01d503c604a80a3805a213c05187c716ba215c5f484351059028e08d80a300d60162051c0f3005b00b41de80a3090e215c3e380f110a601ac3ca81018aee2f1409d831d0c2903c605180eb8862215a051c02d0f8e04040518853005a1f1c00884a30f29028e075884b00d61e54051882d005a1f1c1c88baf102616442d485bf169a06ec3f38061020a2024622825281d701ac3ca80a3105a00b43e38391175e204c084858f00c2042a051c06b0f2a00b43e380a310662efc2bf8adf01d631ac42540eb8ac6142c1d28528814701ac3ca85630892194405181bb0fce34fc075884b0a1618aa075c02d0f8e05545e385810c3215f4301837d055e2d1417040a3805a1f1c40981c102fe2dec425402d8146214c016810d102603ac42b832d01e220b2051c0a3021b0434416815b02c710cc429410d821a214c0adc02d12d10436008843110ae115c1d8804081d735dc4098cff1aee00443ca80eb1096204c2af8335028a00f43318377107d03ae0088d77018304340e5402d844600b441680c11026086c41f40c180d61e54016882d02b215c40dd87e700c22f1c2be85810b4a1864060885715aa212c1bc8bd28183154467d402d805a088c40983bd186a2f2a016c02d037601ac3ca8243047a20fc129884b06ee0302016c1610ae2090c11e88090cb220040e7802d139903060dd83bd0182215c0ac883f048608f466182531096140461a88a48183158c1d880c101d6204c0dd819d15ed042e0dd87e682030e3441f40f381c6213a078c0f117d2038a078c83f109e0e2c5d740eb975e213a071c7c7107e01ac3ca80e302162f94582884b10ae0d340848845167a)))) (q (q (ReplayFast.packedGroup 6 0x66008878f0f76039c410400b8016310400580190bd2002a00cc023118d002e00e8033001623e401287d511e60d1400c802f10fe2d3447d8481074222f409f8030805f23e400c82350005006600c802f161623ea019c01915f500be00c8afb11f2002c24080250faa23cc1a281551876114c1d089a3094a21fc45e825f1161009647c801900160044019800d02ba1ebc479862902b20d1401780351aee009447d89a3116100d64798bcb118d00be47c802f006322c41178002805f0064006815d006618a4012c0330032057400680cb01fa316422740198032090c00ec07d118d006600c87d510fe088c005801100661ebc4798159012a17a411e88f9116212141a289a3095223ec26685670c8a2b5456386a911dd006643f811b001602a40a1897a802f0034593401584d2090c11e83e4800f00545108b49002e01ac0178019000e0fac22f845d009600740d68a0f000e251c511818712f60c5c217816b00ea0d6414f8a1d143e0afc0d3843900b1007600b819f00f634fa00cc01700d6301c55a8ad1009e00640d68423085204a45e14017803a005451085e502be01ac22f81c100da03ec00b806b004a2ca41b180911951007600a8a21035601ac0be8c26802f006456880af07fd00560358017141e049401080010062115c00a82bf059a25ec50b8a1f084a026c5dd8a22802f102c035827b002e00d423d4017802e102c00e844b03ca18840dd8457035626bc5038189086a04744288369102900d600c8d1d05390076205801c806301ac0174023802223cc01a87d5006223ec0118bae806b23cc5d7838d001500a601e83350101008e1c5800a803f1034208802c80030234000400981063282000ca0f000200245078b4903562df2004ca0f0046007c0cb8191184e2c3400383f1001200d410180c716720bb425881bc80470004507401f809e04ca00ec1c10ae2021a00dc011009100560108056800f0044003800507de005407f80c3003231640248b5706da0f7c0b381cb08be006c04b804d0b19006e22f846b000e0fbc26a8417010a07ec0524015802200543088421002b007c6048011000e0fbc22f845d002a34fc20f8165012e03241fd80550092035405e80b3059d00560068aab002a315406c80e500520b640a64015802a001e27380070022106c2138bea800f006c01f84e7000e01c405840078ac600fc003823b010600442738223000a0fbc23e840b1a7e107c03880c907f602f46a8850d05aa019c1ea8039003a008c06287ab07021eb201fc4e707de31ec1f7808309ce092c06584b28037139c04b4005800a139400d8096807323d44648b430fad008e26782670c8a230c46287cf158e284200ec35b099e191c2e7801d04ce052c3c6401d8fa2231200dc023003613941f7842106da0594041801d0381006e27285a30036139469f80390572093c1fc847509ca126c5ae897902562f6201cc24f07ee139469f83e3024211d41f7829b00de01dc05a8d2e8037093c272849b09ca108412784e507ee34fc1f1812108be02f45bf824f09ca0fe423a8bd90af22b0200ac145023e00165dd81af000a06e2003c03907fa00540038b69088a00fa00ac01500720b0462c845d011d005600d80390ac601ac2bd8b3907e2316411880590656037c29583ab05960bd41758bd90029006e01c801b1a7e038451340398082020c01c845d01ae34fc07881a0803b035c69f856307de007406a8475019202f41678b610579010601c806b00b6008c02e403988ba018402d80890a56020c2b1809d0a92142c27e808900c201042bd8d3f06c600541fd80391ab2347a01ccb0300722c8c25b8098813b022406f409981a20802044c061008234fc00e83fb16920052030c563008234fc0358c070032348c03083ef003a035406480bd057a0b3c55a406180d6017606e852a8083010401f8596808310641b6403f85822aaa01cc6490409001e0038b688017002c01f80408017002c3ed80110f6a246c01c8c4100ba068c1138421012629ea02ec01100ba360406d8061123500fe0058011007e0162030c00b0fb600443da803981ce2452005c041001600e202ec5c711a5010603e88d2801700cc48a804112361544005837500221ed431f843900ba1fe2005c0110f6a00cc48a8159001a002c46980390232010445f891b0c7e17a404889190222244c5ee837b0c3201842c0889300f2090c01e8ce8801700443da8033122a05642af8089001602e44898379078a187c2e7801104ca1ed2044c04100662454006815d0112244c08881308113246c00887b502b22f7430f85cf15e501f600885c6807f32ec48a88e5007e17a448c403f80221ed41a4803f010101061d8804080c3246c28180110f6a056462880ab114a22dc19a8098807f00fc00140418022010201cc003007200443da8b5d122a35dc2f4823d123222dc12688e4809f020c0e0401d88be0072018c6110037006c0188596803700c40ba400b9052236403e806b0f6600fc0508223013a233457d89050376002c05385810c3215f42d2815900c205e4484801b009e240445a833d02e62edc2998b0880fb028411188d91052241c2088089120a00443d981c5007e056403e88ff16c20a3c2ee8335156a0512044c0110111028604e88cd10520284121816f1109028641488d900221ecc01f8ab5127d027641488d90022) (ReplayFast.packedGroup 5 0x6008805300c2019c1138659081e00a4000827b0022014c030806715f2089c0b6857315ea005c00e8303048a0a72012c7ed0006001c008805300c2019c1138659081a0094014ccc300a9001e008806100ce001a012c01100a61fda008c06100da004400180290062009403a80630bd21964075800a804b00ec0088003006200a40058d350559004601580370cb200a40178011066a0204017802900220cd4015805d00be00dc32c803d004a10cc2348038807b05642078068807300845074011807200bc012802b006e19642198029007e020402e803d00be00440228469141d01160ac840f028a088c032403f805600a401b80590cb100e6012843300e221da017c039004b00ac01b8659005201ac017802502aa00fc022402f886601ac017807180560ec45e88b2100c2159c097406b805200ac01b8659069210340ac806980ca00fe111806a805710c4014808500560d0c44b402b807e34b430c8581005601e202cc345099100a60308071005210c445140298052088c585402980b221f403887f1082200a4030405980ae21f40388659081a0164500406786a2040a00fc413003d014e5f28b5d0225008609c8a23011a2eb41668a1f12f609ec0008bad057e0084034831503e20fb42cf860f0a36019c23180730236014a039caad01160e72034c069143500d600b8431001500ae039803e802f01840058827002e092447e840f005300245104017802e23dc0148883104e23a40158c4111f900ae00584bd046a103c68d801d044e282a014c0171b0223da00bc05711fa030401a800b11fa056400b815300c9005e01a800b11fa24ac30f85cf0446209c20782350b6634ac44188cb08fa005c0438c630fb1005e1ba8035048603e400b80290055021e01a84a30015007e00f800280d72c2c0304007800e01aa005c0070015000e0038002810b001c04f4083800e18c203ec007077101ee00385e280ef001c4924075800e222a018c007006101c6003889e80df001c453406d800e04ca035c42101262882032c5af195a14e40564037806e334c036806b00c901b62f48037087e142428380bf012901ae06b81e4806f17a4035856100da2aac01b406d891e124c13a806480d701941608d0280870034021406783e205da030c007012901760ab818280b717a41a940198032209a02cc007012a17a42104057800e0192026c15d00990156003842114f5013e0d6843880230044654400f8022003a026c01103a1012e00882308093004411c40418022324a01fc0110f4900e6008879a806b00443d8403380221e3a018c0110f4100be008879c804b00443c5402380221e5a00ec0070841)) (q (ReplayFast.packedGroup 4 0x1625e801e800700240d68001097a001c0308167000608f45c583c717ce186a001c061035a000c07a824301de009c007400380c206b40b3808d000600140238012801306b40768409028e050407b8007000a038c10f853f04d60182000c05700c2000464280150012001c5be802c800300b400a800100120652000c0150486006c11e800d0002000c0ed81e8802b00b400e8007030900260048060801f07a4000400780c2000c62b400583f6079c0004003811a01b40078003023200140268015009201fc5be807c800b0044028800700b6034c027400380060014642801516fa064411e8a908007044c0018b7b190a0054007802115460b2c57c801908de0aa200ac5e90039000e002828f001e0054001801708621f2200bc003002e10c40114017800605442fb8431106900560028041080e2c3c6428b7c800b0044642800f004200d4002807713b100160098005053900460088043037e0046012804b048602340008011131e179400a40118486005c00840258486005c0078001001a089c1f54017849215b463781be802707bc10180008023089c007c50d0ace149400780111615003e0078afc8023143404685670a4a012c5a6823d000216b40f44007821e003400940018022014c0308067044e001c012800100de330c00e807b14f5) (q (ReplayFast.packedGroup 1 0x425e801d000a2882001c061000e00cc000800b0aaa06b400180110342040c583842b010620841b98af71ad62062003c001097a0074005840f1441) (ReplayFast.packedGroup 0 0x6d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19328 : (runProg 6 (evenMask 217) (s19328,get4 s19328 0) p19328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h76 h82 h84 h86 h88 h94 h100 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6505 u30 30) u40 40) u94 94) u104 104)
  have u95 := (R (R (R (R Z6506 u30 30) u40 40) u94 94) u104 104)
  have u47 := (R (R (R (R Z6507 u30 30) u40 40) u94 94) u104 104)
  have u111 := (R (R (R (R Z6508 u30 30) u40 40) u94 94) u104 104)
  have u18 := (R (R (R (R (R Z7241 u30 30) u40 40) u82 82) u94 94) u104 104)
  have u54 := (R (R (R (R (R Z7716 u30 30) u40 40) u94 94) u104 104) u118 118)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u21 := (R u54 (R u22 (R u18 Z1083 18) 22) 54)
  have u6 := (R u54 (R u22 (R u18 Z1095 18) 22) 54)
  have u50 := (R u54 (R u49 (R u18 Z2548 18) 49) 54)
  have u70 := (R (R (R (R (R Z6985 u6 6) u30 30) u40 40) u94 94) u104 104)
  have u85 := (R (R (R (R (R Z7437 u21 21) u30 30) u40 40) u94 94) u104 104)
  have u69 := (R u85 (R u70 (R u65 Z226 65) 70) 85)
  have u81 := (R u113 (R u85 (R u65 Z856 65) 85) 113)
  have good : Claims4 f s19328 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5245 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z7670 u40 40) u104 104),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,(R u113 Z2633 113),Z3724⟩,⟨⟨(R u70 Z380 70),(R Z5549 u100 100),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1735 u50 50),Z7850,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2977,Z4040⟩,⟨⟨(R u76 Z616 76),(R Z5796 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,Z2143,(R u63 Z3127 63),Z4460⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z7130 u40 40) u104 104),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,Z2354,Z3395,Z4716⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5273 u84 84) u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1393 u95 95),(R (R (R (R Z7715 u30 30) u40 40) u94 94) u104 104),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R (R Z2698 u84 84) u100 100),Z3765⟩,⟨⟨(R u65 Z450 65),Z5582,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1827,(R Z3016 u106 106),(R Z4196 u84 84)⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z5869,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,(R Z2214 u47 47),Z3215,Z4524⟩,⟨⟨(R (R u85 (R (R Z1074 u69 69) u81 81) 85) u86 86),Z7169,(R (R u85 (R (R Z1074 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1074 u69 69) u81 81) 85) u86 86)⟩,Z2377,Z3496,Z4823⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5297 u84 84) u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z7750 u40 40) u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u63 Z2823 63),Z3860⟩,⟨⟨Z512,(R (R Z5710 u100 100) u106 106),Z512,Z512⟩,(R u54 Z1930 54),Z3085,(R Z4332 u100 100)⟩,⟨⟨(R u79 Z742 79),Z6823,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2250,(R u127 Z3250 127),(R Z4588 u100 100)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z7380 u40 40) u104 104),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R (R Z2476 u40 40) u47 47),Z3596,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5481 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),Z7786,(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,(R (R Z2906 u104 104) u118 118),Z3885⟩,⟨⟨(R u76 Z600 76),(R (R Z5769 u100 100) u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,(R (R Z2027 u104 104) u111 111),Z3109,(R Z4396 u106 106)⟩,⟨⟨(R u79 Z787 79),Z6873,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2326,(R u127 Z3291 127),(R Z4652 u106 106)⟩,⟨⟨(R Z1286 u81 81),(R (R Z7638 u30 30) u94 94),(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u113 Z2530 113),Z3660,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5256 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1363 u31 31),Z7679,(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2645,Z3738⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z5558,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,(R (R Z1760 u100 100) u106 106),(R Z2989 u50 50),Z4140⟩,⟨⟨(R u15 Z622 15),(R Z5800 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2149,(R u127 Z3152 127),(R Z4476 u100 100)⟩,⟨⟨(R u18 Z974 18),Z7134,(R u18 Z974 18),(R u18 Z974 18)⟩,Z2359,Z3418,Z4732⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5278 u84 84) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1398,(R (R Z7723 u30 30) u94 94),Z1398,Z1398⟩,(R u113 Z2743 113),Z3800⟩,⟨⟨Z478,Z5586,Z478,Z478⟩,Z1834,(R u63 Z3025 63),(R Z4212 u84 84)⟩,⟨⟨(R u70 Z706 70),Z6742,(R u70 Z706 70),(R u70 Z706 70)⟩,Z2235,(R (R Z3227 u94 94) u118 118),Z4540⟩,⟨⟨(R (R Z1154 u24 24) u31 31),Z7334,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,Z2384,Z3542,(R Z4842 u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5304 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u76 Z1439 76),Z7755,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u127 Z2840 127),Z3866⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5715 u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u70 Z1957 70),Z3092,Z4348⟩,⟨⟨(R u79 Z748 79),(R (R Z6836 u30 30) u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2259,(R u127 (R (R Z3263 u95 95) u111 111) 127),Z4604⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R (R Z7567 u30 30) u94 94),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,Z2492,Z3616,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z5492 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 Z1650 88),(R (R Z7802 u40 40) u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2932 49),Z3992⟩,⟨⟨(R u76 Z604 76),(R (R Z5773 u100 100) u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,Z2084,Z3113,Z4412⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z7097,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,Z2340,(R u127 Z3295 127),(R Z4668 u106 106)⟩,⟨⟨(R u18 Z1296 18),(R (R Z7645 u40 40) u104 104),(R u18 Z1296 18),(R u18 Z1296 18)⟩,(R u113 Z2535 113),Z3684,(R Z5222 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5265 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1371,(R (R Z7693 u30 30) u94 94),Z1371,Z1371⟩,Z2666,Z3756⟩,⟨⟨(R u1 Z426 1),(R Z5568 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1770,Z2998,Z4160⟩,⟨⟨(R u79 Z648 79),(R Z5841 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2153,(R u127 Z3163 127),Z4492⟩,⟨⟨(R u18 Z984 18),(R (R Z7152 u40 40) u104 104),(R u18 Z984 18),(R u18 Z984 18)⟩,Z2363,Z3456,(R (R Z4777 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5289 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1405,(R (R Z7729 u30 30) u94 94),Z1405,Z1405⟩,(R u54 (R u22 Z2768 22) 54),Z3828⟩,⟨⟨(R u76 Z486 76),(R Z5614 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,Z1873,(R u127 Z3051 127),(R Z4232 u84 84)⟩,⟨⟨(R Z720 u94 94),Z6769,(R Z720 u94 94),(R Z720 u94 94)⟩,(R Z2240 u111 111),(R u63 Z3233 63),(R Z4556 u100 100)⟩,⟨⟨(R u88 Z1161 88),(R (R Z7348 u30 30) u94 94),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2394,Z3572,(R Z4867 u100 100)⟩⟩,⟨⟨⟨(R u70 Z291 70),(R Z5309 u84 84),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R (R Z1470 u30 30) u31 31),Z7765,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,(R u127 Z2849 127),Z3875⟩,⟨⟨(R u79 Z551 79),(R Z5733 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1989,Z3096,Z4364⟩,⟨⟨(R u15 Z760 15),Z6847,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u76 Z2287 76),(R u63 Z3267 63),Z4620⟩,⟨⟨(R Z1259 u17 17),(R (R Z7584 u30 30) u94 94),(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R (R Z2504 u104 104) u111 111),Z3620,Z5143⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z5532 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7820 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2947 113),Z4008⟩,⟨⟨(R u76 Z608 76),(R Z5781 u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,(R Z2131 u106 106),Z3117,Z4428⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u50 50),Z7108,(R (R u18 (R Z888 u17 17) 18) u50 50),(R (R u18 (R Z888 u17 17) 18) u50 50)⟩,(R Z2345 u111 111),(R u127 Z3299 127),Z4684⟩,⟨⟨(R u18 Z1308 18),Z7651,(R u18 Z1308 18),(R u18 Z1308 18)⟩,(R u113 Z2570 113),Z3704,(R Z5231 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z5269 u84 84) u100 100),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1388 u95 95),(R (R Z7708 u30 30) u94 94),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2684,Z3761⟩,⟨⟨(R u65 Z441 65),Z5573,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1815 u100 100),Z3009,Z4176⟩,⟨⟨(R Z669 u69 69),(R Z5850 u106 106),(R Z669 u69 69),(R Z669 u69 69)⟩,Z2159,Z3175,Z4508⟩,⟨⟨(R u85 Z1064 85),Z7159,(R u85 Z1064 85),(R u85 Z1064 85)⟩,Z2367,Z3488,(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5293 u84 84) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1421,(R (R Z7741 u40 40) u104 104),Z1421,Z1421⟩,Z2806,Z3832⟩,⟨⟨(R u76 Z497 76),(R Z5636 u106 106),(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1920 u69 69),(R u127 Z3063 127),(R Z4252 u84 84)⟩,⟨⟨(R u15 Z731 15),Z6778,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2244,(R u63 Z3241 63),(R Z4572 u100 100)⟩,⟨⟨(R u88 Z1216 88),Z7356,(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R Z2399 u106 106),Z3589,(R Z4888 u106 106)⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u86 86),(R Z5421 u100 100),(R (R u70 (R Z297 u69 69) 70) u86 86),(R (R u70 (R Z297 u69 69) 70) u86 86)⟩,⟨(R u85 Z1493 85),(R (R Z7777 u40 40) u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u54 Z2860 54),Z3881⟩,⟨⟨(R u76 Z593 76),(R (R Z5754 u100 100) u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z2002 u40 40) u47 47),Z3105,Z4380⟩,⟨⟨(R u15 Z767 15),(R (R Z6863 u40 40) u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2312,(R u63 Z3271 63),Z4636⟩,⟨⟨Z1274,(R (R Z7617 u40 40) u104 104),Z1274,Z1274⟩,(R u113 Z2525 113),Z3639,(R Z5156 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R (R Z5544 u100 100) u106 106),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7829 u40 40) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2956 113),(R Z4024 u106 106)⟩,⟨⟨(R u76 Z612 76),(R Z5786 u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,Z2139,Z3121,(R Z4444 u106 106)⟩,⟨⟨Z960,Z7117,Z960,Z960⟩,Z2350,Z3352,Z4700⟩,⟨⟨Z1324,Z7657,Z1324,Z1324⟩,(R u113 Z2622 113),Z3718,(R Z5236 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5248 u84 84) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z7672 u40 40) u104 104),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,(R u113 Z2634 113),Z3733⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z5550 u100 100),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,(R Z1736 u50 50),Z2978,Z4044⟩,⟨⟨(R u76 Z617 76),(R Z5797 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,Z2144,(R u63 Z3128 63),Z4464⟩,⟨⟨(R Z969 u81 81),Z7131,(R Z969 u81 81),(R Z969 u81 81)⟩,Z2355,Z3397,Z4720⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5274 u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1394,(R (R (R (R Z7717 u30 30) u40 40) u94 94) u104 104),Z1394,Z1394⟩,(R (R Z2699 u84 84) u100 100),Z3773⟩,⟨⟨(R u65 Z452 65),Z5583,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1828,(R Z3017 u106 106),(R Z4200 u84 84)⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z5871,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,Z2219,(R Z3224 u118 118),(R Z4528 u106 106)⟩,⟨⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z7171,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,Z2378,Z3498,Z4824⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5300 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u76 Z1432 76),(R (R Z7751 u40 40) u104 104),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u63 Z2826 63),Z3861⟩,⟨⟨(R u15 Z524 15),(R Z5712 u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u54 Z1932 54),Z3086,Z4336⟩,⟨⟨(R u79 Z743 79),Z6826,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2253,(R u127 Z3253 127),Z4592⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z7382 u40 40) u104 104),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R Z2477 u47 47),Z3613,(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5488 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1629 u30 30) u31 31),(R (R Z7797 u40 40) u104 104),(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,Z2912,Z3886⟩,⟨⟨(R u76 Z601 76),(R (R Z5770 u100 100) u106 106),(R u76 Z601 76),(R u76 Z601 76)⟩,(R (R Z2028 u104 104) u111 111),Z3110,Z4400⟩,⟨⟨(R u79 Z788 79),Z7058,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2327,(R u127 Z3292 127),(R Z4656 u106 106)⟩,⟨⟨(R Z1287 u81 81),(R (R Z7639 u30 30) u94 94),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2531 113),Z3680,(R (R Z5212 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5258 u84 84) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1364 u31 31),Z7686,(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2647,Z3739⟩,⟨⟨Z406,Z5563,Z406,Z406⟩,(R (R Z1762 u100 100) u106 106),(R Z2990 u50 50),Z4148⟩,⟨⟨(R u15 Z634 15),(R Z5801 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2150,(R u127 Z3153 127),Z4480⟩,⟨⟨Z978,Z7136,Z978,Z978⟩,Z2360,Z3420,Z4754⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5282 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1399,(R (R Z7724 u30 30) u94 94),Z1399,Z1399⟩,(R u113 (R u85 Z2744 85) 113),Z3813⟩,⟨⟨(R Z481 u12 12),(R Z5598 u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,Z1838,(R u63 Z3037 63),(R (R Z4216 u84 84) u100 100)⟩,⟨⟨(R u70 Z708 70),Z6747,(R u70 Z708 70),(R u70 Z708 70)⟩,(R Z2236 u111 111),(R (R Z3228 u94 94) u118 118),Z4544⟩,⟨⟨(R u88 (R u85 Z1156 85) 88),(R (R Z7336 u40 40) u104 104),(R u88 (R u85 Z1156 85) 88),(R u88 (R u85 Z1156 85) 88)⟩,Z2388,Z3553,(R Z4849 u100 100)⟩⟩,⟨⟨⟨(R u70 Z284 70),(R Z5305 u84 84),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R Z1442 u84 84),Z7758,(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u127 Z2841 127),Z3868⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5716 u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u70 Z1959 70),Z3093,Z4352⟩,⟨⟨(R u79 Z751 79),Z6839,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2274,Z3264,Z4608⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z7571 u40 40) u104 104),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R (R Z2501 u104 104) u111 111),Z3617,(R Z5105 u100 100)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z5510,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1655 u94 94) u95 95),Z7804,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,(R u113 Z2940 113),Z3996⟩,⟨⟨(R u76 Z605 76),(R Z5775 u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,Z2107,Z3114,Z4416⟩,⟨⟨(R u79 Z793 79),Z7098,(R u79 Z793 79),(R u79 Z793 79)⟩,(R Z2342 u111 111),(R u127 Z3296 127),(R Z4672 u106 106)⟩,⟨⟨(R u18 Z1297 18),Z7646,(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R u113 Z2537 113),Z3686,(R Z5224 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z5266 u84 84),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1376,(R (R Z7696 u30 30) u94 94),Z1376,Z1376⟩,Z2667,Z3758⟩,⟨⟨(R u65 Z434 65),(R Z5569 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1812 u100 100),Z3002,(R Z4164 u106 106)⟩,⟨⟨(R u79 Z656 79),(R Z5844 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2154,(R u127 Z3164 127),Z4496⟩,⟨⟨(R u18 Z985 18),(R (R Z7155 u40 40) u104 104),(R u18 Z985 18),(R u18 Z985 18)⟩,Z2364,Z3458,(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5290 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1407,(R (R Z7731 u30 30) u94 94),Z1407,Z1407⟩,(R u54 (R u22 Z2769 22) 54),Z3829⟩,⟨⟨(R u76 Z488 76),(R Z5615 u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1885,(R u127 Z3056 127),(R Z4236 u84 84)⟩,⟨⟨(R u15 Z726 15),Z6770,(R u15 Z726 15),(R u15 Z726 15)⟩,(R Z2241 u111 111),(R u63 Z3234 63),(R Z4560 u100 100)⟩,⟨⟨(R u88 Z1162 88),(R (R Z7349 u30 30) u94 94),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R Z2395 u106 106),Z3574,(R Z4869 u106 106)⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u86 86),(R Z5310 u84 84),(R (R u70 (R Z294 u69 69) 70) u86 86),(R (R u70 (R Z294 u69 69) 70) u86 86)⟩,⟨(R (R (R Z1471 u21 21) u30 30) u31 31),Z7767,(R (R (R Z1471 u21 21) u30 30) u31 31),(R (R (R Z1471 u21 21) u30 30) u31 31)⟩,(R u127 Z2850 127),Z3876⟩,⟨⟨(R u79 Z555 79),(R Z5735 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1993,Z3097,Z4368⟩,⟨⟨(R u15 Z761 15),(R (R Z6849 u40 40) u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2289 u100 100) u106 106),(R u63 Z3268 63),(R Z4624 u106 106)⟩,⟨⟨Z1262,(R (R Z7587 u30 30) u94 94),Z1262,Z1262⟩,(R (R Z2505 u104 104) u111 111),Z3632,(R (R Z5150 u100 100) u106 106)⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z5535 u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7822 u40 40) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2952 113),(R Z4012 u100 100)⟩,⟨⟨(R u76 Z609 76),(R Z5783 u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,(R Z2133 u106 106),Z3118,(R Z4432 u100 100)⟩,⟨⟨Z922,(R (R Z7111 u40 40) u104 104),Z922,Z922⟩,(R Z2347 u111 111),(R u127 Z3300 127),Z4688⟩,⟨⟨(R Z1311 u30 30),(R (R Z7653 u40 40) u104 104),(R Z1311 u30 30),(R Z1311 u30 30)⟩,(R u113 Z2575 113),Z3710,(R Z5232 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R (R Z5270 u84 84) u100 100) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1389 u95 95),(R (R (R (R Z7712 u30 30) u40 40) u94 94) u104 104),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R Z2694 u100 100),Z3762⟩,⟨⟨(R u65 Z446 65),Z5575,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1820,(R Z3012 u106 106),Z4180⟩,⟨⟨Z671,(R Z5851 u106 106),Z671,Z671⟩,Z2162,(R u54 Z3194 54),Z4512⟩,⟨⟨(R (R u85 (R (R Z1070 u69 69) u81 81) 85) u86 86),Z7162,(R (R u85 (R (R Z1070 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1070 u69 69) u81 81) 85) u86 86)⟩,Z2368,Z3491,(R Z4816 u100 100)⟩⟩,⟨⟨⟨Z139,(R (R Z5294 u84 84) u106 106),Z139,Z139⟩,⟨(R u76 Z1423 76),Z7744,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u63 Z2814 63),Z3847⟩,⟨⟨(R u76 Z499 76),(R Z5656 u106 106),(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1922 u69 69),Z3068,Z4316⟩,⟨⟨(R u15 Z732 15),Z6817,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2245,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R Z4576 u100 100)⟩,⟨⟨(R u88 Z1217 88),Z7359,(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R Z2400 u106 106),Z3591,(R (R Z5063 u84 84) u100 100)⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u69 69) 70) u86 86),Z5429,(R (R u70 (R Z298 u69 69) 70) u86 86),(R (R u70 (R Z298 u69 69) 70) u86 86)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z7778 u40 40) u104 104),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R (R Z2884 u24 24) u40 40),Z3882⟩,⟨⟨(R u76 Z594 76),(R Z5758 u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,Z2016,Z3106,(R Z4384 u100 100)⟩,⟨⟨(R u15 Z768 15),(R (R Z6864 u40 40) u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2316 u47 47),(R u63 Z3272 63),Z4640⟩,⟨⟨(R Z1282 u81 81),Z7626,(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R u113 Z2526 113),Z3641,(R Z5175 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R Z5545 u100 100),(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1712,(R (R Z7831 u40 40) u104 104),Z1712,Z1712⟩,(R u113 Z2958 113),Z4028⟩,⟨⟨(R u76 Z613 76),(R Z5787 u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,Z2140,Z3122,Z4448⟩,⟨⟨Z961,(R (R (R (R Z7121 u30 30) u40 40) u94 94) u104 104),Z961,Z961⟩,Z2351,Z3359,Z4704⟩,⟨⟨(R (R Z1335 u82 82) u94 94),Z7659,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,(R u113 Z2623 113),Z3719,(R (R Z5237 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5251 u84 84) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,Z7675,Z1341,Z1341⟩,(R u113 Z2635 113),Z3735⟩,⟨⟨(R u70 Z390 70),(R Z5552 u106 106),(R u70 Z390 70),(R u70 Z390 70)⟩,(R Z1737 u50 50),Z2981,Z4048⟩,⟨⟨Z618,(R Z5798 u106 106),Z618,Z618⟩,Z2145,(R u63 Z3140 63),Z4468⟩,⟨⟨(R u18 Z972 18),Z7132,(R u18 Z972 18),(R u18 Z972 18)⟩,Z2357,Z3399,Z4724⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5275 u84 84) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1395,(R (R Z7719 u30 30) u94 94),Z1395,Z1395⟩,(R u54 (R u49 Z2706 49) 54),Z3793⟩,⟨⟨Z455,Z5584,Z455,Z455⟩,Z1832,Z3018,(R Z4204 u84 84)⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z6735,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,Z2223,(R (R Z3225 u94 94) u118 118),Z4532⟩,⟨⟨Z1129,(R (R Z7332 u30 30) u94 94),Z1129,Z1129⟩,Z2382,Z3536,Z4825⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5301 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1433,(R (R Z7753 u40 40) u104 104),Z1433,Z1433⟩,(R u127 Z2834 127),Z3863⟩,⟨⟨(R u15 Z531 15),(R Z5713 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u54 Z1941 54),Z3087,Z4340⟩,⟨⟨(R u79 Z744 79),Z6828,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2254,(R u127 Z3254 127),(R Z4596 u106 106)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z7387,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R (R Z2478 u40 40) u47 47),Z3614,(R Z5070 u84 84)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5490 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R Z7799 u40 40) u104 104),(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,(R u49 Z2920 49),Z3980⟩,⟨⟨(R u76 Z602 76),(R (R Z5771 u100 100) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,(R Z2029 u111 111),Z3111,Z4404⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z7062,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2328,(R u127 Z3293 127),(R Z4660 u106 106)⟩,⟨⟨Z1288,(R (R Z7640 u30 30) u94 94),Z1288,Z1288⟩,(R u113 Z2532 113),Z3682,(R (R Z5215 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5261 u84 84) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1366 u31 31),(R (R Z7689 u30 30) u94 94),(R Z1366 u31 31),(R Z1366 u31 31)⟩,Z2664,Z3741⟩,⟨⟨(R u1 Z415 1),Z5564,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1763 u106 106),(R Z2991 u50 50),(R Z4152 u100 100)⟩,⟨⟨(R u79 Z645 79),Z5816,(R u79 Z645 79),(R u79 Z645 79)⟩,Z2151,(R u127 Z3154 127),Z4484⟩,⟨⟨Z979,(R (R Z7138 u40 40) u104 104),Z979,Z979⟩,Z2361,Z3452,(R Z4758 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5283 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1401,(R (R Z7726 u30 30) u94 94),Z1401,Z1401⟩,(R u113 (R u85 Z2745 85) 113),Z3823⟩,⟨⟨(R Z483 u12 12),(R Z5601 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,(R Z1843 u40 40),(R u127 Z3049 127),(R Z4224 u84 84)⟩,⟨⟨(R u70 Z712 70),Z6766,(R u70 Z712 70),(R u70 Z712 70)⟩,(R Z2237 u111 111),(R (R Z3229 u94 94) u118 118),Z4548⟩,⟨⟨(R u88 (R u85 Z1158 85) 88),Z7342,(R u88 (R u85 Z1158 85) 88),(R u88 (R u85 Z1158 85) 88)⟩,Z2389,Z3560,(R Z4864 u100 100)⟩⟩,⟨⟨⟨(R u70 Z286 70),(R Z5307 u84 84),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1447,Z7762,Z1447,Z1447⟩,(R u127 Z2846 127),Z3873⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5718 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u70 Z1968 70),Z3094,Z4356⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z6841 u40 40) u104 104),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R u76 Z2275 76),(R u63 Z3265 63),Z4612⟩,⟨⟨Z1235,(R (R (R (R Z7581 u30 30) u40 40) u94 94) u104 104),Z1235,Z1235⟩,(R (R Z2502 u104 104) u111 111),Z3618,Z5113⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z5511 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1659,Z7807,Z1659,Z1659⟩,(R u113 Z2943 113),Z4000⟩,⟨⟨(R u76 Z606 76),(R Z5777 u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,Z2108,Z3115,Z4420⟩,⟨⟨(R u79 Z794 79),(R (R Z7100 u40 40) u104 104),(R u79 Z794 79),(R u79 Z794 79)⟩,(R Z2343 u111 111),(R u127 Z3297 127),Z4676⟩,⟨⟨(R u18 Z1302 18),Z7647,(R u18 Z1302 18),(R u18 Z1302 18)⟩,(R u113 (R Z2540 u81 81) 113),Z3688,(R (R Z5225 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5267 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1382,(R (R (R (R Z7698 u30 30) u40 40) u94 94) u104 104),Z1382,Z1382⟩,(R Z2670 u50 50),Z3759⟩,⟨⟨(R u65 Z437 65),(R Z5570 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1813 u100 100),Z3004,Z4168⟩,⟨⟨(R u79 Z657 79),(R Z5847 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2155,(R u127 Z3165 127),Z4500⟩,⟨⟨(R u18 Z986 18),(R (R Z7157 u40 40) u104 104),(R u18 Z986 18),(R u18 Z986 18)⟩,Z2365,Z3460,(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5291 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1409,(R (R Z7734 u40 40) u104 104),Z1409,Z1409⟩,(R u54 (R u22 Z2773 22) 54),Z3830⟩,⟨⟨Z491,(R Z5618 u106 106),Z491,Z491⟩,Z1899,(R u127 Z3057 127),(R Z4240 u84 84)⟩,⟨⟨(R u15 Z727 15),(R (R Z6772 u40 40) u104 104),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2242,(R u63 Z3237 63),(R (R Z4564 u100 100) u106 106)⟩,⟨⟨(R u85 Z1167 85),Z7353,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R Z2396 u106 106),Z3575,(R Z4886 u106 106)⟩⟩,⟨⟨⟨(R u70 (R Z295 u69 69) 70),(R Z5311 u84 84),(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨(R u85 Z1490 85),(R (R Z7769 u40 40) u104 104),(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u127 Z2852 127),Z3879⟩,⟨⟨(R u79 Z556 79),(R Z5736 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1999 u40 40) u47 47),Z3099,Z4372⟩,⟨⟨(R u15 Z762 15),Z6850,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2295,(R u63 Z3269 63),Z4628⟩,⟨⟨Z1264,Z7596,Z1264,Z1264⟩,(R u49 Z2514 49),Z3633,(R Z5154 u100 100)⟩⟩,⟨⟨⟨Z353,Z5540,Z353,Z353⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7824 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2953 113),Z4016⟩,⟨⟨(R u76 Z610 76),(R Z5784 u100 100),(R u76 Z610 76),(R u76 Z610 76)⟩,(R Z2134 u106 106),Z3119,Z4436⟩,⟨⟨(R Z940 u17 17),Z7112,(R Z940 u17 17),(R Z940 u17 17)⟩,Z2348,Z3320,Z4692⟩,⟨⟨Z1317,Z7654,Z1317,Z1317⟩,(R u49 Z2598 49),Z3715,(R Z5233 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z5271 u84 84) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1390 u95 95),(R (R (R (R Z7713 u30 30) u40 40) u94 94) u104 104),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R (R Z2696 u84 84) u100 100),Z3763⟩,⟨⟨(R u65 Z447 65),Z5579,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1821,(R Z3014 u106 106),Z4184⟩,⟨⟨(R Z693 u6 6),(R Z5852 u106 106),(R Z693 u6 6),(R Z693 u6 6)⟩,(R Z2210 u47 47),(R Z3200 u30 30),(R Z4516 u100 100)⟩,⟨⟨(R (R u85 (R Z1071 u81 81) 85) u86 86),Z7166,(R (R u85 (R Z1071 u81 81) 85) u86 86),(R (R u85 (R Z1071 u81 81) 85) u86 86)⟩,Z2373,Z3493,Z4817⟩⟩,⟨⟨⟨Z141,(R (R Z5295 u84 84) u106 106),Z141,Z141⟩,⟨(R u76 Z1426 76),(R (R Z7748 u40 40) u104 104),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u63 Z2815 63),Z3854⟩,⟨⟨Z502,(R Z5669 u100 100),Z502,Z502⟩,(R Z1923 u69 69),Z3071,Z4320⟩,⟨⟨(R u15 Z735 15),(R (R Z6818 u30 30) u94 94),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2247,(R u127 Z3248 127),(R Z4580 u100 100)⟩,⟨⟨(R u88 Z1218 88),Z7361,(R u88 Z1218 88),(R u88 Z1218 88)⟩,Z2454,Z3593,(R Z5064 u84 84)⟩⟩,⟨⟨⟨Z300,(R Z5457 u106 106),Z300,Z300⟩,⟨Z1606,(R (R Z7779 u40 40) u104 104),Z1606,Z1606⟩,(R u88 Z2892 88),Z3883⟩,⟨⟨(R u76 Z595 76),(R Z5760 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,(R (R Z2024 u104 104) u111 111),Z3107,Z4388⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z6865 u40 40) u104 104),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,(R Z2318 u47 47),(R u63 Z3273 63),Z4644⟩,⟨⟨(R Z1283 u81 81),(R (R Z7633 u30 30) u94 94),(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u113 Z2527 113),Z3654,(R Z5176 u106 106)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R Z5547 u100 100),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1723,Z7836,Z1723,Z1723⟩,Z2965,Z4032⟩,⟨⟨(R u76 Z614 76),(R Z5788 u100 100),(R u76 Z614 76),(R u76 Z614 76)⟩,Z2141,Z3123,Z4452⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z7123 u30 30) u94 94),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,Z2352,Z3392,Z4708⟩,⟨⟨(R (R Z1336 u82 82) u94 94),(R (R Z7660 u40 40) u104 104),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,(R u113 Z2624 113),Z3721,(R (R Z5240 u84 84) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5255 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1343,Z7677,Z1343,Z1343⟩,(R u113 Z2636 113),Z3737⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z5557,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,(R (R Z1759 u100 100) u106 106),Z2984,Z4132⟩,⟨⟨(R u15 Z621 15),(R Z5799 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2146,(R u127 Z3151 127),Z4472⟩,⟨⟨(R u18 Z973 18),Z7133,(R u18 Z973 18),(R u18 Z973 18)⟩,Z2358,Z3417,Z4728⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5276 u84 84) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1396,(R (R Z7722 u30 30) u94 94),Z1396,Z1396⟩,(R u113 (R u85 Z2739 85) 113),Z3794⟩,⟨⟨Z459,Z5585,Z459,Z459⟩,Z1833,(R u63 Z3024 63),(R Z4208 u84 84)⟩,⟨⟨(R u70 Z702 70),Z6738,(R u70 Z702 70),(R u70 Z702 70)⟩,Z2224,(R Z3226 u94 94),Z4536⟩,⟨⟨(R (R (R Z1153 u21 21) u24 24) u31 31),Z7333,(R (R (R Z1153 u21 21) u24 24) u31 31),(R (R (R Z1153 u21 21) u24 24) u31 31)⟩,Z2383,Z3539,(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5303 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u76 Z1436 76),Z7754,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u127 Z2837 127),Z3864⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5714 u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1955,Z3091,(R Z4344 u106 106)⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z6832 u30 30) u40 40) u94 94) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2256,(R u127 Z3257 127),Z4600⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),Z7389,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R (R Z2479 u40 40) u47 47),Z3615,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z5491 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z7800 u40 40) u104 104),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R u49 Z2921 49),(R Z3984 u84 84)⟩,⟨⟨(R u76 Z603 76),(R (R Z5772 u100 100) u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,Z2083,Z3112,Z4408⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z7067,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2329,(R u127 Z3294 127),(R Z4664 u106 106)⟩,⟨⟨(R u18 Z1290 18),(R (R Z7642 u30 30) u94 94),(R u18 Z1290 18),(R u18 Z1290 18)⟩,(R u113 Z2534 113),Z3683,(R Z5220 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z5264 u84 84),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1369,(R (R (R (R Z7690 u30 30) u40 40) u94 94) u104 104),Z1369,Z1369⟩,Z2665,Z3747⟩,⟨⟨(R u1 Z424 1),(R Z5566 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1765,Z2992,Z4156⟩,⟨⟨(R u79 Z647 79),(R Z5839 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2152,(R u127 Z3162 127),(R Z4488 u106 106)⟩,⟨⟨Z980,Z7144,Z980,Z980⟩,Z2362,Z3455,(R (R Z4774 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5284 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1403,(R (R Z7727 u30 30) u94 94),Z1403,Z1403⟩,(R u54 Z2767 54),Z3826⟩,⟨⟨Z484,Z5606,Z484,Z484⟩,Z1871,(R u127 Z3050 127),(R (R Z4228 u84 84) u106 106)⟩,⟨⟨(R u70 Z715 70),Z6767,(R u70 Z715 70),(R u70 Z715 70)⟩,(R Z2238 u111 111),(R u63 Z3232 63),Z4552⟩,⟨⟨(R u88 (R u85 Z1159 85) 88),(R (R (R (R Z7346 u30 30) u40 40) u94 94) u104 104),(R u88 (R u85 Z1159 85) 88),(R u88 (R u85 Z1159 85) 88)⟩,Z2390,Z3563,(R Z4865 u100 100)⟩⟩,⟨⟨⟨(R u70 Z288 70),(R Z5308 u84 84),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u31 31),Z7763,(R (R (R Z1469 u21 21) u30 30) u31 31),(R (R (R Z1469 u21 21) u30 30) u31 31)⟩,(R u127 Z2847 127),Z3874⟩,⟨⟨(R u79 Z550 79),(R Z5732 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1971 u104 104) u118 118),Z3095,Z4360⟩,⟨⟨Z758,Z6842,Z758,Z758⟩,(R u76 Z2278 76),(R u63 Z3266 63),Z4616⟩,⟨⟨Z1236,(R (R Z7583 u30 30) u94 94),Z1236,Z1236⟩,(R Z2503 u111 111),Z3619,(R Z5138 u100 100)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z5519,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7819 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2946 113),Z4004⟩,⟨⟨(R u76 Z607 76),(R Z5780 u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,(R Z2130 u106 106),Z3116,Z4424⟩,⟨⟨(R u22 (R u18 Z875 18) 22),Z7102,(R u22 (R u18 Z875 18) 22),(R u22 (R u18 Z875 18) 22)⟩,(R Z2344 u111 111),(R u127 Z3298 127),Z4680⟩,⟨⟨(R u18 Z1303 18),Z7649,(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R u113 Z2569 113),Z3697,(R (R Z5228 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5268 u84 84) u100 100),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1383,(R (R (R (R Z7705 u30 30) u40 40) u94 94) u104 104),Z1383,Z1383⟩,Z2678,Z3760⟩,⟨⟨(R u65 Z440 65),(R Z5571 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1814 u100 100),Z3006,Z4172⟩,⟨⟨(R u79 Z660 79),(R Z5848 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2156,(R u127 Z3166 127),Z4504⟩,⟨⟨Z990,Z7158,Z990,Z990⟩,Z2366,Z3467,(R Z4783 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5292 u84 84) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,Z7736,Z1412,Z1412⟩,(R u54 (R Z2774 u50 50) 54),Z3831⟩,⟨⟨(R u76 Z496 76),(R Z5635 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1919 u69 69),(R u127 Z3062 127),(R Z4244 u84 84)⟩,⟨⟨(R u15 Z728 15),Z6776,(R u15 Z728 15),(R u15 Z728 15)⟩,Z2243,(R u63 Z3238 63),(R Z4568 u100 100)⟩,⟨⟨(R u85 Z1171 85),(R (R Z7355 u40 40) u104 104),(R u85 Z1171 85),(R u85 Z1171 85)⟩,(R Z2397 u106 106),Z3579,(R Z4887 u106 106)⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u69 69) 70) u86 86),(R Z5312 u84 84),(R (R u70 (R Z296 u69 69) 70) u86 86),(R (R u70 (R Z296 u69 69) 70) u86 86)⟩,⟨(R u85 Z1491 85),(R (R Z7776 u40 40) u104 104),(R u85 Z1491 85),(R u85 Z1491 85)⟩,Z2859,Z3880⟩,⟨⟨(R u79 Z557 79),Z5750,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z2001 u40 40) u47 47),Z3100,Z4376⟩,⟨⟨(R u15 Z766 15),Z6855,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2300,(R u63 Z3270 63),Z4632⟩,⟨⟨Z1265,Z7604,Z1265,Z1265⟩,(R (R u49 (R Z2524 u17 17) 49) u50 50),Z3635,(R Z5155 u100 100)⟩⟩,⟨⟨⟨(R (R Z374 u6 6) u24 24),(R Z5542 u100 100),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7827 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2955 113),Z4020⟩,⟨⟨(R u76 Z611 76),(R Z5785 u100 100),(R u76 Z611 76),(R u76 Z611 76)⟩,Z2138,Z3120,Z4440⟩,⟨⟨(R Z941 u17 17),Z7115,(R Z941 u17 17),(R Z941 u17 17)⟩,Z2349,Z3335,Z4696⟩,⟨⟨Z1318,Z7655,Z1318,Z1318⟩,(R u113 Z2621 113),Z3716,(R Z5234 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5272 u84 84) u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1392 u95 95),(R (R (R (R Z7714 u30 30) u40 40) u94 94) u104 104),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R (R Z2697 u84 84) u100 100),Z3764⟩,⟨⟨(R u65 Z449 65),Z5581,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1822,(R Z3015 u106 106),Z4188⟩,⟨⟨(R Z694 u30 30),Z5858,(R Z694 u30 30),(R Z694 u30 30)⟩,(R Z2212 u47 47),Z3209,Z4520⟩,⟨⟨(R (R u85 (R (R Z1072 u69 69) u81 81) 85) u86 86),Z7167,(R (R u85 (R (R Z1072 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1072 u69 69) u81 81) 85) u86 86)⟩,Z2376,Z3495,(R Z4819 u106 106)⟩⟩,⟨⟨⟨Z160,(R (R Z5296 u84 84) u106 106),Z160,Z160⟩,⟨Z1427,(R (R Z7749 u40 40) u104 104),Z1427,Z1427⟩,(R u63 Z2820 63),Z3858⟩,⟨⟨(R Z510 u106 106),(R Z5690 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1924,Z3080,Z4328⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z6822 u40 40) u104 104),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,Z2248,(R u127 Z3249 127),(R Z4584 u100 100)⟩,⟨⟨(R u88 Z1228 88),Z7367,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R (R Z2475 u40 40) u47 47),Z3595,(R (R Z5066 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z5466 u100 100) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R Z7781 u40 40) u104 104),(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,(R u88 Z2903 88),Z3884⟩,⟨⟨(R u76 Z599 76),(R (R Z5768 u100 100) u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,(R (R Z2025 u104 104) u111 111),Z3108,Z4392⟩,⟨⟨(R u79 Z786 79),(R (R Z6866 u40 40) u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2319 u47 47),(R u63 Z3274 63),Z4648⟩,⟨⟨(R Z1285 u81 81),(R (R (R (R Z7636 u30 30) u40 40) u94 94) u104 104),(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R u113 Z2528 113),Z3656,Z5188⟩⟩,⟨⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R Z5548 u100 100),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R Z1733 u50 50),Z7839,(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2966,Z4036⟩,⟨⟨(R u76 Z615 76),(R Z5789 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,Z2142,Z3124,Z4456⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z7127 u30 30) u94 94),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,Z2353,Z3393,Z4712⟩,⟨⟨(R Z1337 u94 94),(R (R Z7668 u40 40) u104 104),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u113 Z2632 113),Z3722,(R Z5244 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19328 ok19328)
