import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s27587 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086556184) (lf 1098987173883461700) (lf 57349)) (node (lf 126456052375686) (lf 1080969471201902616) (lf 126456052375686) (lf 126456052375686)) (node (lf 981902380672499858) (lf 918844288031850560) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315707) (lf 16376332479) (lf 16846315707) (lf 16846315707))) (node (node (lf 79174032212100) (lf 112163273834560) (lf 79174032212100) (lf 79174032212100)) (node (lf 8120623157) (lf 837755300651417628) (lf 8120623157) (lf 8120623157)) (node (lf 12839492374438441861148) (lf 963883578008715342) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3195139) (lf 1044909887320621064) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 702640714760290320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663171) (lf 900819985864507432) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 882786897200971796) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 134150351044628) (lf 3391803) (lf 3391803))) (node (node (lf 990879889489084564) (lf 85764591550488) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291233317385788735498) (lf 963865985822670894) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 16376389692) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3228003) (lf 7248412714) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1597579) (lf 981891931620196380) (lf 108858899562566) (lf 1597579)) (node (lf 16040452263) (lf 981897974504865816) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248573974) (lf 927847084408291392) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140754468946164) (lf 990866690986311688) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1206973497100812292) (lf 123158994116704) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8120508441) (lf 963882480913006620) (lf 8120508441) (lf 8120508441)) (node (lf 794719) (lf 8855446081551400173658) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 118757188075532) (lf 3195149) (lf 3195149))) (node (node (lf 98966516703364) (lf 6641611572038928285712) (lf 98966516703364) (lf 98966516703364)) (node (lf 98530627489893313900199942) (lf 1135009369000722472) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 105014500868134) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162439) (lf 1044916484390387732) (lf 3162439) (lf 3162439))) (node (node (lf 1319067) (lf 105557411561496) (lf 1319067) (lf 1319067)) (node (lf 121509793849541) (lf 918844287226544180) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577896691) (lf 122608700719172) (lf 16577896691) (lf 16577896691)) (node (lf 3457393) (lf 8117459203021131530290) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1105927) (lf 109955994943523) (lf 118761349333072) (lf 1105927)) (node (lf 102816619602099) (lf 131949449314328) (lf 102816619602099) (lf 102816619602099)) (node (lf 14564376776) (lf 8265069196502723313736) (lf 14564376776) (lf 14564376776)) (node (lf 2105567) (lf 118756382949384) (lf 2105567) (lf 2105567))) (node (node (lf 11745222791) (lf 1080983764853276739) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026781) (lf 8855446047466539712540) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345441441) (lf 891787499385962504) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391773) (lf 115454224334860) (lf 3391773) (lf 3391773))) (node (node (lf 1677910025) (lf 9297996761853464100880) (lf 1677910025) (lf 1677910025)) (node (lf 44535120453701) (lf 109959216431144) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957033582792) (lf 14496292906) (lf 131957033582792) (lf 131957033582792)) (node (lf 3211601) (lf 801732000385220646) (lf 3211601) (lf 3211601))) (node (node (lf 2214830097) (lf 95665565057048) (lf 2214830097) (lf 2214830097)) (node (lf 131405532684431) (lf 9298140896832749518900) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135041812513980596) (lf 1004418179181199434) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3441021) (lf 1044932977333436466) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 138551552344104) (lf 1044950569519480914) (lf 1122313)) (node (lf 16443154611) (lf 1134992876326158364) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029675210) (lf 981902380201885782) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 74774038937608) (lf 8658067521) (lf 8658067521))) (node (node (lf 1543675923) (lf 112159849906192) (lf 1543675923) (lf 1543675923)) (node (lf 1581247) (lf 95665565057064) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 105014500835340) (lf 1892547) (lf 1892547)) (node (lf 3195179) (lf 7248412684) (lf 3195179) (lf 3195179))) (node (node (lf 14698111115) (lf 1008918476381487120) (lf 14698111115) (lf 14698111115)) (node (lf 128107668906181) (lf 119854821228584) (lf 128107668906181) (lf 128107668906181)) (node (lf 1639378441600868452) (lf 134152364744754) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3391835) (lf 134154915463206) (lf 3391835) (lf 3391835))) (node (node (lf 319523) (lf 1080963973643681816) (lf 319523) (lf 319523)) (node (lf 12396716473473078771784) (lf 8265123229802647207990) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8658034793) (lf 16375218239) (lf 8658034793) (lf 8658034793)) (node (lf 810727101253836816) (lf 120952453726268) (lf 810727101253836816) (lf 810727101253836816))))) (node (node (node (node (lf 90119) (lf 109964249595928) (lf 107759387934788) (lf 90119)) (node (lf 7046766601) (lf 981894675969933336) (lf 7046766601) (lf 7046766601)) (node (lf 6241804357) (lf 900825486644019264) (lf 6241804357) (lf 6241804357)) (node (lf 9298289549712696230074) (lf 122610311331932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 109960827576454) (lf 1080971125838446656) (lf 109960827576454) (lf 109960827576454)) (node (lf 3691323417) (lf 7600923335263932383260) (lf 3691323417) (lf 3691323417)) (node (lf 139103053766861) (lf 8855446074954330406990) (lf 139103053766861) (lf 139103053766861)) (node (lf 3285391) (lf 1098993766926794760) (lf 3285391) (lf 3285391))) (node (node (lf 1946361877) (lf 819734300642836496) (lf 1946361877) (lf 1946361877)) (node (lf 125907840344261) (lf 1008906378532012072) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 81370236452884) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 118757188403220) (lf 3350935) (lf 3350935))) (node (node (lf 120957017759892) (lf 864776894657298456) (lf 120957017759892) (lf 120957017759892)) (node (lf 129207314784459) (lf 1135002771931463726) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856913489) (lf 1004413780731969604) (lf 62129856913489) (lf 62129856913489)) (node (lf 3178857) (lf 14496399402) (lf 3178857) (lf 3178857)))) (node (node (node (lf 872488965) (lf 98959536488483) (lf 134154915725382) (lf 872488965)) (node (lf 1974447) (lf 1135020364117164056) (lf 1974447) (lf 1974447)) (node (lf 119311441649815) (lf 8265123235300205346880) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056891) (lf 972858892499451912) (lf 1056891) (lf 1056891))) (node (node (lf 1140973579) (lf 963883583041880142) (lf 1140973579) (lf 1140973579)) (node (lf 67624059232299) (lf 112160655999004) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843423) (lf 1080987063925211232) (lf 1843423) (lf 1843423)) (node (lf 3375377) (lf 1044926379994693644) (lf 3375377) (lf 3375377))) (node (node (lf 3691192343) (lf 7379508356586416799760) (lf 3691192343) (lf 3691192343)) (node (lf 127007486189767) (lf 963875879145439272) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642281) (lf 122610043371558) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 990910675210174484) (lf 3162443) (lf 3162443))) (node (node (lf 1826977) (lf 117653515862040) (lf 1826977) (lf 1826977)) (node (lf 14765629642) (lf 9298059832039456702516) (lf 14765629642) (lf 14765629642)) (node (lf 16577880275) (lf 134155385471044) (lf 16577880275) (lf 16577880275)) (node (lf 3252619) (lf 8560199075189475590194) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 13690757160) (lf 127557845188688) (lf 4764803079)) (node (lf 133603213615283) (lf 810733698323644444) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278219) (lf 8265123239698251857992) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 801715505831755784) (lf 2056415) (lf 2056415))) (node (node (lf 1187857) (lf 123158389522528) (lf 1187857) (lf 1187857)) (node (lf 68723570860061) (lf 1134992876326813724) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564909216) (lf 74773166686216) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359007) (lf 118760409694220) (lf 3359007) (lf 3359007))) (node (node (lf 1946378259) (lf 8043645186436697161744) (lf 1946378259) (lf 1946378259)) (node (lf 44535120453641) (lf 131955086458920) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742795) (lf 16376389674) (lf 7315742795) (lf 7315742795)) (node (lf 3227987) (lf 134151559151654) (lf 3227987) (lf 3227987))) (node (node (lf 4362346521) (lf 112162266054680) (lf 4362346521) (lf 4362346521)) (node (lf 1071978770998018190) (lf 1080962874669400116) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147495) (lf 1044946171204460618) (lf 8121147495) (lf 8121147495)) (node (lf 3383707) (lf 107757508788284) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541666230281) (lf 963877534318641198) (lf 127557845221480) (lf 22541666230281)) (node (lf 1499191) (lf 7379508363183486566428) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 1135024767532761174) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 972885280778911752) (lf 8657969249) (lf 8657969249))) (node (node (lf 5570224147) (lf 1008885487810838544) (lf 5570224147) (lf 5570224147)) (node (lf 1581121) (lf 864790088797028392) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 122609640030220) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 120960775323660) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 8043708236831480463376) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044953874296258756) (lf 1135030259721961512) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584211023) (lf 122608700391484) (lf 7584211023) (lf 7584211023)) (node (lf 3539291) (lf 134151559544870) (lf 3539291) (lf 3539291))) (node (node (lf 1876149) (lf 112162668757016) (lf 1876149) (lf 1876149)) (node (lf 1728595) (lf 7379562422871689527354) (lf 1728595) (lf 1728595)) (node (lf 8389615707) (lf 122610043732050) (lf 8389615707) (lf 8389615707)) (node (lf 864770297789153296) (lf 134154512121916) (lf 864770297789153296) (lf 864770297789153296))))) (node (node (node (node (lf 1106053) (lf 131954482479128) (lf 1044953873959944260) (lf 1106053)) (node (lf 10994736874783047434250) (lf 113263388508184) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 186923151409220) (lf 981896881838440512) (lf 186923151409220) (lf 186923151409220)) (node (lf 68726792364093) (lf 127550597431391) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5033271307) (lf 1135014321366990912) (lf 5033271307) (lf 5033271307)) (node (lf 4362510361) (lf 918844285615931420) (lf 4362510361) (lf 4362510361)) (node (lf 123709890863261) (lf 1135020364117508174) (lf 123709890863261) (lf 123709890863261)) (node (lf 3350935) (lf 134154915217416) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 112159850037264) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 918844288368394372) (lf 864793387331960872) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911015) (lf 118757188689940) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 882786896194338836) (lf 3506497) (lf 3506497))) (node (node (lf 778273) (lf 1008892084880637976) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 7084387492795500675124) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323209296) (lf 1004418178778546244) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3178861) (lf 97861904072754) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630618117) (lf 100060054863912) (lf 118760812445770) (lf 4630618117)) (node (lf 16174817425) (lf 117655797940248) (lf 16174817425) (lf 16174817425)) (node (lf 8191327264458147414166) (lf 1135012667536113728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007727) (lf 747672310303211528) (lf 1007727) (lf 1007727))) (node (node (lf 5301723147) (lf 1080977173353726030) (lf 5301723147) (lf 5301723147)) (node (lf 94905178124558541550600218) (lf 8855364982673246896156) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 105015306608690) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 127550328487948) (lf 3277077) (lf 3277077))) (node (node (lf 12282159251) (lf 8043591143241168617488) (lf 12282159251) (lf 12282159251)) (node (lf 127008023109831) (lf 105561169854504) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807456308923179341512744) (lf 134151559438374) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293515) (lf 1099005862360186900) (lf 3293515) (lf 3293515))) (node (node (lf 1826971) (lf 8053391384) (lf 1826971) (lf 1826971)) (node (lf 44535523139655) (lf 112162266611764) (lf 44535523139655) (lf 44535523139655)) (node (lf 16309182643) (lf 122610043633734) (lf 16309182643) (lf 16309182643)) (node (lf 3449251) (lf 97863783284786) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208302727) (lf 123151745089571) (lf 134155183292496) (lf 11208302727)) (node (lf 1089973376486105234) (lf 900805692213231644) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 104576584825608357357895706) (lf 1008916275747618888) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 1098976174740488200) (lf 2023615) (lf 2023615))) (node (node (lf 10035389073414974177288) (lf 702640708586242064) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 68723570810909) (lf 864786790262095912) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 122610043125768) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 134153706717196) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 7600959357463881646096) (lf 6107389979) (lf 6107389979)) (node (lf 57729259970569) (lf 1080977167783411752) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 97862910869554) (lf 16846250187) (lf 16846250187)) (node (lf 3391829) (lf 990883183661285414) (lf 3391829) (lf 3391829))) (node (node (lf 6510092321) (lf 1080962874132037656) (lf 6510092321) (lf 6510092321)) (node (lf 44535523123217) (lf 7600923349557583544374) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986667575) (lf 115455096930384) (lf 7986667575) (lf 7986667575)) (node (lf 3506559) (lf 108857020432444) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79790579942186610048679940) (lf 1135014320159031342) (lf 134155988729960) (lf 79790579942186610048679940)) (node (lf 855784546461073558) (lf 810733702887145500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555816989) (lf 1135026966556016730) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050849) (lf 972886380290555912) (lf 17249050849) (lf 17249050849))) (node (node (lf 10403094675) (lf 702640709391581200) (lf 10403094675) (lf 10403094675)) (node (lf 140750441922720) (lf 963869282075574312) (lf 140750441922720) (lf 140750441922720)) (node (lf 16443580645) (lf 16375341068) (lf 16443580645) (lf 16443580645)) (node (lf 3506479) (lf 127550597431308) (lf 3506479) (lf 3506479))) (node (node (lf 51131384569877) (lf 8855401004873196158992) (lf 51131384569877) (lf 51131384569877)) (node (lf 1044953874296242312) (lf 810743598491795502) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175194343) (lf 122609640030268) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 127550328635434) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120682653817520134) (lf 102262634922008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7718264915) (lf 9298023806540972556346) (lf 7718264915) (lf 7718264915)) (node (lf 8255266907) (lf 134154512228434) (lf 8255266907) (lf 8255266907)) (node (lf 927848735286345744) (lf 16376332348) (lf 927848735286345744) (lf 927848735286345744))))) (node (node (node (node (lf 1138823) (lf 85766403588124) (lf 1099005865581412420) (lf 1138823)) (node (lf 61026049810471) (lf 131955086458904) (lf 61026049810471) (lf 61026049810471)) (node (lf 186923151294484) (lf 1135019269169315904) (lf 186923151294484) (lf 186923151294484)) (node (lf 14020102025498287898684) (lf 666607512983797768) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 111061010333835) (lf 113263389466702) (lf 111061010333835) (lf 111061010333835)) (node (lf 8120606745) (lf 8855337961075482624028) (lf 8120606745) (lf 8120606745)) (node (lf 1008927827197264028) (lf 8855446079352376918102) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3260681) (lf 1099005861554880520) (lf 3260681) (lf 3260681))) (node (node (lf 85771907383428) (lf 1008885487810969616) (lf 85771907383428) (lf 85771907383428)) (node (lf 1630279) (lf 981886979388424232) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 122605479493652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 972888580119150612) (lf 3195205) (lf 3195205))) (node (node (lf 778267) (lf 95660598951960) (lf 778267) (lf 778267)) (node (lf 8043708269824413548682) (lf 7379562419573154644020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 1004423676336767044) (lf 1990771) (lf 1990771)) (node (lf 3309933) (lf 8560172053591711318066) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13221568645) (lf 107214866432040) (lf 972892981789605962) (lf 13221568645)) (node (lf 92484965266054652776169490) (lf 1135026961187029016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709622509769) (lf 1080976074177642568) (lf 123709622509769) (lf 123709622509769)) (node (lf 115457138689183988937637950) (lf 1098969577670623240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11745239183) (lf 1080981571400237142) (lf 11745239183) (lf 11745239183)) (node (lf 137451705688242) (lf 8265123215508996046876) (lf 137451705688242) (lf 137451705688242)) (node (lf 106390194929471084095471648) (lf 127556167467103) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424537) (lf 1044932977064558604) (lf 3424537) (lf 3424537))) (node (node (lf 14429905047) (lf 9297969740255699828752) (lf 14429905047) (lf 14429905047)) (node (lf 8486430125394151096454) (lf 963880277192015912) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461640) (lf 6375997482) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457359) (lf 7453286337776762372134) (lf 3457359) (lf 3457359))) (node (node (lf 1564815) (lf 864786790262095896) (lf 1564815) (lf 1564815)) (node (lf 100949364644899552838074382) (lf 8265105214304626065460) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554908754148) (lf 134153706922054) (lf 138554908754148) (lf 138554908754148)) (node (lf 3219847) (lf 990910677223440434) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 8053612584) (lf 1044953874899468370) (lf 11208417415)) (node (lf 3557187605) (lf 981870486713860124) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139083) (lf 1008919579919646798) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 74772159889416) (lf 2105473) (lf 2105473))) (node (node (lf 9731956873) (lf 819734300642705424) (lf 9731956873) (lf 9731956873)) (node (lf 532543) (lf 963865983540641832) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 122604674187272) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 115454224498700) (lf 3309863) (lf 3309863))) (node (node (lf 14698127515) (lf 900799098364952592) (lf 14698127515) (lf 14698127515)) (node (lf 110514274869385) (lf 1080981565829988392) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 122610043469874) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408215) (lf 1098993768940060710) (lf 3408215) (lf 3408215))) (node (node (lf 12953329809) (lf 112162400288792) (lf 12953329809) (lf 12953329809)) (node (lf 62128917192777) (lf 918844287360761910) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 120952655151184) (lf 16577781943) (lf 16577781943)) (node (lf 79167186206736) (lf 118760812396604) (lf 79167186206736) (lf 79167186206736)))) (node (node (node (lf 79791760605869320014209030) (lf 1008913531129298998) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 9076653868811560468630) (lf 819740902141902876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 131955086524528) (lf 8389402717) (lf 8389402717)) (node (lf 17248821441) (lf 1098989368880218120) (lf 17248821441) (lf 17248821441))) (node (node (lf 14161207443) (lf 918820095554453520) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 98964099989544) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 122605478952980) (lf 2007269) (lf 2007269)) (node (lf 3277107) (lf 1098969578475929620) (lf 3277107) (lf 3277107))) (node (node (lf 85837127663781805736280076) (lf 9298140877041540218896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328519692063694914) (lf 900815591039369262) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 122610311200828) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 108857020432426) (lf 3514795) (lf 3514795))) (node (node (lf 127005875298439) (lf 927847081589604376) (lf 127005875298439) (lf 127005875298439)) (node (lf 63228026183699) (lf 8265105217603160948794) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599019) (lf 127558315868264) (lf 16980599019) (lf 16980599019)) (node (lf 85766403489816) (lf 16375447612) (lf 85766403489816) (lf 85766403489816)))))) (node (node (node (node (node (lf 90117) (lf 100059182293016) (lf 972888583340376132) (lf 90117)) (node (lf 2751782921) (lf 105561169854488) (lf 2751782921) (lf 2751782921)) (node (lf 1089988771729391762) (lf 7600959383852160712768) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250203) (lf 16376332383) (lf 16846250203) (lf 16846250203))) (node (node (lf 900799099506311300) (lf 927848738507571264) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362526761) (lf 9297996768450533867548) (lf 4362526761) (lf 4362526761)) (node (lf 123709890977997) (lf 8265123242996786741326) (lf 123709890977997) (lf 123709890977997)) (node (lf 3219847) (lf 74774039101448) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 9297861653864642740240) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 112162400288808) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 1004410478975811604) (lf 7986798631) (lf 7986798631)) (node (lf 3522875) (lf 882786895388966932) (lf 3522875) (lf 3522875))) (node (node (lf 990879889489084564) (lf 783712100156669976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410416455883) (lf 981880384332185646) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385)) (node (lf 3260771) (lf 16375218218) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1597587) (lf 1008913529384468508) (lf 134153706799174) (lf 1597587)) (node (lf 1071961176664227982) (lf 1008919572671741976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 9298086860234290741312) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754468946140) (lf 134149545492488) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1206980094371930122) (lf 131955087138928) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11511056562061215858712) (lf 981896879422521372) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 778331) (lf 1008926171352268890) (lf 778331) (lf 778331)) (node (lf 3244301) (lf 1044916484389896204) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 783705508053106704) (lf 1237015) (lf 1237015)) (node (lf 98531217785703672605851654) (lf 900825483422728232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 860285396503117862) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211591) (lf 81371108868116) (lf 3211591) (lf 3211591))) (node (node (lf 1319063) (lf 109955994943512) (lf 1319063) (lf 1319063)) (node (lf 120960038027460) (lf 8265042163909842763828) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846332147) (lf 134153572483135) (lf 16846332147) (lf 16846332147)) (node (lf 3482023) (lf 8560181060790966075442) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 109955995164712) (lf 115455969345616) (lf 1006706695)) (node (lf 100617462112403) (lf 1135039055815114776) (lf 100617462112403) (lf 100617462112403)) (node (lf 123159866687688) (lf 8855365006862502707272) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105535) (lf 1044909887320309768) (lf 2105535) (lf 2105535))) (node (node (lf 13892706439) (lf 1080983770423492698) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311931) (lf 1008892086491807772) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942040) (lf 1004411577682149384) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473693) (lf 14496006156) (lf 3473693) (lf 3473693))) (node (node (lf 1677893641) (lf 7379562399781945344016) (lf 1677893641) (lf 1677893641)) (node (lf 57729259987013) (lf 1135017065582231592) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033566408) (lf 14967046186) (lf 131957033566408) (lf 131957033566408)) (node (lf 3244369) (lf 1098976176753754150) (lf 3244369) (lf 3244369))) (node (node (lf 4362346525) (lf 819754091852234776) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998051014) (lf 8855446060660679245876) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554908639412) (lf 118760812568650) (lf 138554908639412) (lf 138554908639412)) (node (lf 3506557) (lf 1099005864373452850) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13745036271623) (lf 878301994572759086) (lf 1099005866520936530) (lf 13745036271623)) (node (lf 134702322573461) (lf 783712105122873372) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191345281055680184474) (lf 1008923977966157910) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 134149545885704) (lf 8658034801) (lf 8658034801))) (node (node (lf 3422724115) (lf 927820693310210064) (lf 3422724115) (lf 3422724115)) (node (lf 1564859) (lf 1135002771930857512) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 107764957872140) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 16375218188) (lf 3244331) (lf 3244331))) (node (node (lf 14698373275) (lf 1080976070419546128) (lf 14698373275) (lf 14698373275)) (node (lf 119310502109321) (lf 1135026961187029032) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 134155385323570) (lf 1957999) (lf 1957999)) (node (lf 3440987) (lf 8560280133385698639910) (lf 3440987) (lf 3440987))) (node (node (lf 352291) (lf 100063611633688) (lf 352291) (lf 352291)) (node (lf 12396644407632502259728) (lf 1008906380142968886) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693423836756623464) (lf 16375341136) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 810727102260609040) (lf 127550328799292) (lf 810727102260609040) (lf 810727102260609040))))) (node (node (node (node (lf 155655) (lf 13691805720) (lf 134153572581444) (lf 155655)) (node (lf 1333122667058085896) (lf 1008916274136809496) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6241804309) (lf 9298059838636526469184) (lf 6241804309) (lf 6241804309)) (node (lf 2072701) (lf 134155183292479) (lf 2072701) (lf 2072701))) (node (node (lf 109960827576452) (lf 105561169854499) (lf 109960827576452) (lf 109960827576452)) (node (lf 8120623145) (lf 8265006121918684200988) (lf 8120623145) (lf 8120623145)) (node (lf 121510733389981) (lf 1008919574282502222) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293443) (lf 990910674404868104) (lf 3293443) (lf 3293443))) (node (node (lf 1677893637) (lf 837748699420753936) (lf 1677893637) (lf 1677893637)) (node (lf 112713432342661) (lf 1080963973643681832) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 122605479264276) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 1044916484390223892) (lf 3375425) (lf 3375425))) (node (node (lf 270363) (lf 900805692213133336) (lf 270363) (lf 270363)) (node (lf 120410282221707) (lf 6863008549512073887796) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722695761) (lf 107758515519556) (lf 62129722695761) (lf 62129722695761)) (node (lf 3211625) (lf 16376332330) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1409359877) (lf 98960543219752) (lf 1099005865715630150) (lf 1409359877)) (node (lf 1581201) (lf 981902372551442456) (lf 1581201) (lf 1581201)) (node (lf 135804116164807) (lf 981890279936835648) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056887) (lf 8117233999950018412552) (lf 1056887) (lf 1056887))) (node (node (lf 1140973575) (lf 981897981551394894) (lf 1140973575) (lf 1140973575)) (node (lf 32439015923739) (lf 1135019266753396764) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827035) (lf 9298240000213807661152) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 134151558971404) (lf 3457297) (lf 3457297))) (node (node (lf 5838675991) (lf 918833289694183440) (lf 5838675991) (lf 5838675991)) (node (lf 113812943986823) (lf 981890277923356712) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129453998121) (lf 1004423674323501094) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195211) (lf 118757188796436) (lf 3195211) (lf 3195211))) (node (node (lf 1269911) (lf 119852807553048) (lf 1269911) (lf 1269911)) (node (lf 120960038027460) (lf 981896881033134132) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577880243) (lf 108858027147334) (lf 16577880243) (lf 16577880243)) (node (lf 3375481) (lf 945853783786258482) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4765048839) (lf 13691805736) (lf 14496399440) (lf 4765048839)) (node (lf 837769598330101906) (lf 819740897712603164) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 104576584825608357357961290) (lf 8855419050058031251528) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056383) (lf 7748434226463977652232) (lf 2056383) (lf 2056383))) (node (node (lf 9346855575561) (lf 1135030264486920288) (lf 9346855575561) (lf 9346855575561)) (node (lf 35738221977629) (lf 810743593928343592) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 122604673957896) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 134153572483084) (lf 3408159) (lf 3408159))) (node (node (lf 3959660571) (lf 864770301345923088) (lf 3959660571) (lf 3959660571)) (node (lf 57729259986953) (lf 13691191336) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 122607492366386) (lf 7315742763) (lf 7315742763)) (node (lf 3277139) (lf 1098986072358551590) (lf 3277139) (lf 3277139))) (node (node (lf 6509830169) (lf 963869282075574296) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092016033906830) (lf 1135006070466347060) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 122609103372362) (lf 8121147479) (lf 8121147479)) (node (lf 3408255) (lf 118760409694268) (lf 3408255) (lf 3408255)))) (node (node (node (lf 40133852274697) (lf 981891932828155950) (lf 134155989614696) (lf 40133852274697)) (node (lf 3691405351) (lf 8043591149838238384156) (lf 3691405351) (lf 3691405351)) (node (lf 1810525) (lf 1008926176989413466) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 8560172030501967134728) (lf 8657969217) (lf 8657969217))) (node (node (lf 3422773267) (lf 1080943082922508304) (lf 3422773267) (lf 3422773267)) (node (lf 4362575905) (lf 900818886352863272) (lf 4362575905) (lf 4362575905)) (node (lf 7315726437) (lf 14497079308) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 16376332300) (lf 3359023) (lf 3359023))) (node (node (lf 18143888187405) (lf 8265069165716397735952) (lf 18143888187405) (lf 18143888187405)) (node (lf 972888033719779464) (lf 131949449314344) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584210991) (lf 5369225276) (lf 7584210991) (lf 7584210991)) (node (lf 3277149) (lf 134152364376106) (lf 3277149) (lf 3277149))) (node (node (lf 15302295684) (lf 981886979388424216) (lf 15302295684) (lf 15302295684)) (node (lf 6107619411) (lf 918839889582620730) (lf 6107619411) (lf 6107619411)) (node (lf 8389615675) (lf 1004423677276291154) (lf 8389615675) (lf 8389615675)) (node (lf 878307490117713936) (lf 120960775323708) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1138821) (lf 13087211544) (lf 118760410021956) (lf 1138821)) (node (lf 10994736881380117200906) (lf 117661435084824) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1531274456344330260) (lf 1008918479602712640) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 14020102025499227553884) (lf 134155988697183) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 2885902347) (lf 927851487487967304) (lf 2885902347) (lf 2885902347)) (node (lf 8120705077) (lf 7600959364060951412764) (lf 8120705077) (lf 8120705077)) (node (lf 139103322218653) (lf 8265123247394833252438) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178761) (lf 8560280116893024223240) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626131) (lf 927820693310341136) (lf 99516339626131) (lf 99516339626131)) (node (lf 8412634141899923931268) (lf 900822184887795752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 122610043224084) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 1098986071150592020) (lf 3522881) (lf 3522881))) (node (node (lf 221207) (lf 1080949679992307736) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 7379535397975390371892) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194345) (lf 118760409915460) (lf 16175194345) (lf 16175194345)) (node (lf 3195245) (lf 134152364458034) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630683653) (lf 107214597963816) (lf 990902974870585418) (lf 4630683653)) (node (lf 131954281660560) (lf 1008926169741606936) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571222) (lf 927853686846767176) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007711) (lf 972868788104249352) (lf 1007711) (lf 1007711))) (node (node (lf 5301985295) (lf 1135020368882270286) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124557991190806554) (lf 927827293198991388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12987084341976450695248) (lf 12818571324) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293461) (lf 97861903990796) (lf 3293461) (lf 3293461))) (node (node (lf 14429642899) (lf 8264952072126085890064) (lf 14429642899) (lf 14429642899)) (node (lf 118211393151111) (lf 1135012667535654952) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751456828358694338600) (lf 134155385225254) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342667) (lf 134150351585300) (lf 3342667) (lf 3342667))) (node (node (lf 1237135) (lf 138546786926616) (lf 1237135) (lf 1237135)) (node (lf 61028197556295) (lf 1135019268364009524) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 1004423676470984774) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3473785) (lf 134152364621874) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13355786375) (lf 123151745310760) (lf 127550597431376) (lf 13355786375)) (node (lf 1089973376620322962) (lf 112160655343644) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 121510733439179) (lf 9298167929425630068808) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 882780298319200264) (lf 1958111) (lf 1958111))) (node (node (lf 10035389081661512728588) (lf 79167521751056) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11658630518499585720348) (lf 900815587817930792) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 106994141370981130044981282) (lf 1004423672310235144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 111056043720716) (lf 3162407) (lf 3162407))) (node (node (lf 10537361555) (lf 8043681215233716191248) (lf 10537361555) (lf 10537361555)) (node (lf 57729796874249) (lf 113257751363624) (lf 57729796874249) (lf 57729796874249)) (node (lf 137454927306954) (lf 122607492530226) (lf 137454927306954) (lf 137454927306954)) (node (lf 3424597) (lf 1044926379995037734) (lf 3424597) (lf 3424597))) (node (node (lf 10805813393) (lf 98964099989528) (lf 10805813393) (lf 10805813393)) (node (lf 62128917192783) (lf 8043645207327418089526) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880279) (lf 122609640030288) (lf 16577880279) (lf 16577880279)) (node (lf 3539327) (lf 118760543928380) (lf 3539327) (lf 3539327)))) (node (node (node (lf 79791760533807327459983364) (lf 112163273752630) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1107989974220161190) (lf 9297969746852769595420) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369947) (lf 1080987069562355808) (lf 8389369947) (lf 8389369947)) (node (lf 17249050817) (lf 8560181037701221892104) (lf 17249050817) (lf 17249050817))) (node (node (lf 12013707411) (lf 6641530507245635469328) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 981883680853491752) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 16376389644) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 134155988697100) (lf 3522863) (lf 3522863))) (node (node (lf 51131384569869) (lf 8265123208911926280208) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 6863008546213539004462) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 14497079356) (lf 16175194319) (lf 16175194319)) (node (lf 3440993) (lf 107757508788266) (lf 3440993) (lf 3440993))) (node (node (lf 100617059360903) (lf 1135009369000722456) (lf 100617059360903) (lf 100617059360903)) (node (lf 7718199315) (lf 918844287629197370) (lf 7718199315) (lf 7718199315)) (node (lf 8255266875) (lf 134155385585746) (lf 8255266875) (lf 8255266875)) (node (lf 963877532305375248) (lf 1044956066809086012) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 1204359) (lf 107212853018652) (lf 134153572810820) (lf 1204359)) (node (lf 11142328850567594852366) (lf 13691191320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 7896134310629814681664) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 74770817318920) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944059559947) (lf 117661435977814) (lf 15944059559947) (lf 15944059559947)) (node (lf 4362412057) (lf 900805695434719260) (lf 4362412057) (lf 4362412057)) (node (lf 1135030266232520860) (lf 1008923972329013334) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293449) (lf 134149546278920) (lf 3293449) (lf 3293449))) (node (node (lf 98966516703378) (lf 1080943082922639376) (lf 98966516703378) (lf 98966516703378)) (node (lf 56630687948871) (lf 1008908577555300392) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 134153237594132) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 1098989369685524500) (lf 3227973) (lf 3227973))) (node (node (lf 188431) (lf 98959536488472) (lf 188431) (lf 188431)) (node (lf 8634004080183119200394) (lf 7600923348458071916596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896947) (lf 1044942872669577284) (lf 7986896947) (lf 7986896947)) (node (lf 3342701) (lf 1098986073163857970) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1220741) (lf 105557411561507) (lf 1044953874362597450) (lf 1220741)) (node (lf 92487031319406406334308386) (lf 1080987063388209176) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123159866687688) (lf 112163608789064) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105595) (lf 74770817564680) (lf 2105595) (lf 2105595))) (node (node (lf 13892722831) (lf 1135024766928781398) (lf 13892722831) (lf 13892722831)) (node (lf 1126004372998078618) (lf 8855419025868775440412) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450596896) (lf 16376127583) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490073) (lf 134152364376076) (lf 3490073) (lf 3490073))) (node (node (lf 963870385950048390) (lf 7084369458605781860368) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8486466154191170060422) (lf 981894675969933352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033582820) (lf 14965932074) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490127) (lf 801731998506172454) (lf 3490127) (lf 3490127))) (node (node (lf 1826959) (lf 112161863352344) (lf 1826959) (lf 1826959)) (node (lf 131405532717255) (lf 963869284357554228) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135041812513980596) (lf 134155385487430) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3375485) (lf 134154915561522) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355901063) (lf 13087211560) (lf 118761349546066) (lf 13355901063)) (node (lf 33538661834773) (lf 1008892084880736284) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733373595) (lf 1080977173957705806) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067577) (lf 118756383096840) (lf 8658067577) (lf 8658067577))) (node (node (lf 10805715081) (lf 837748699420622864) (lf 10805715081) (lf 10805715081)) (node (lf 516155) (lf 981880382318559272) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 134149546172424) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 14496169996) (lf 3326247) (lf 3326247))) (node (node (lf 12550627475) (lf 9298059812248247402512) (lf 12550627475) (lf 12550627475)) (node (lf 128107668906183) (lf 117655797940264) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639371844329750628) (lf 1044932977064927282) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424599) (lf 990910676418134054) (lf 3424599) (lf 3424599))) (node (node (lf 15100813457) (lf 963870381587218456) (lf 15100813457) (lf 15100813457)) (node (lf 53331750363153) (lf 8043681236124437119030) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 122610311200848) (lf 16577650871) (lf 16577650871)) (node (lf 79169333690384) (lf 1044946171204288572) (lf 79169333690384) (lf 79169333690384)))) (node (node (node (lf 79791760605869320014209028) (lf 1080971125167358006) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 4362526773) (lf 9297978754052024352796) (lf 4362526773) (lf 4362526773)) (node (lf 6510321693) (lf 138552156323960) (lf 6510321693) (lf 6510321693)) (node (lf 1157563658807279808) (lf 945830694042075144) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12013756563) (lf 7600761199080276983824) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 1135006070465789992) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 1004400583371014164) (lf 1876165) (lf 1876165)) (node (lf 3326259) (lf 81367887331348) (lf 3326259) (lf 3326259))) (node (node (lf 121506572230805) (lf 8855446040869469945872) (lf 121506572230805) (lf 121506572230805)) (node (lf 12175256455500754599946) (lf 9298059828740921819182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 127550328660028) (lf 16040911055) (lf 16040911055)) (node (lf 3539297) (lf 115454224498730) (lf 3539297) (lf 3539297))) (node (node (lf 100067236438150) (lf 963875879145439256) (lf 100067236438150) (lf 100067236438150)) (node (lf 102158438020456222074355730) (lf 1008908579166224442) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599003) (lf 14497079404) (lf 16980599003) (lf 16980599003)) (node (lf 107212852920344) (lf 891820483728162884) (lf 107212852920344) (lf 107212852920344)))))) (node (node (node (node (node (lf 155653) (lf 100060054863896) (lf 118760409792580) (lf 155653)) (node (lf 7046766631) (lf 1135012667535654936) (lf 7046766631) (lf 7046766631)) (node (lf 1089990970752647314) (lf 8043681241621995257920) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250171) (lf 16376389848) (lf 16846250171) (lf 16846250171))) (node (node (lf 900799099506311300) (lf 981891934036115520) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362526745) (lf 7379562406379015110684) (lf 4362526745) (lf 4362526745)) (node (lf 139103322218715) (lf 8855419053356566134862) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227907) (lf 134149546049544) (lf 3227907) (lf 3227907))) (node (node (lf 1677893651) (lf 783705503087001616) (lf 1677893651) (lf 1677893651)) (node (lf 1613893) (lf 927841584031383592) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 1004411578487455764) (lf 6912794663) (lf 6912794663)) (node (lf 3178813) (lf 891794094777925652) (lf 3178813) (lf 3178813))) (node (node (lf 120957017759898) (lf 819740897712504856) (lf 120957017759898) (lf 120957017759898)) (node (lf 129206509478091) (lf 1008901982096457774) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856946281) (lf 1004411581708681284) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309923) (lf 120960775323690) (lf 3309923) (lf 3309923)))) (node (node (node (lf 873778601320824964) (lf 1080971123422527516) (lf 1044953874094161990) (lf 873778601320824964)) (node (lf 1581231) (lf 1080977167783411736) (lf 1581231) (lf 1581231)) (node (lf 135804250415315) (lf 8043744292016778559552) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105000128732) (lf 666607515668217864) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1206980094170578948) (lf 13691805816) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1531963) (lf 1008918477186793500) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 9298167939321234718810) (lf 778327) (lf 778327)) (node (lf 3293453) (lf 134150350864396) (lf 3293453) (lf 3293453))) (node (node (lf 1677910035) (lf 6715425569931664982032) (lf 1677910035) (lf 1677910035)) (node (lf 98531217821732469624815622) (lf 112163071459368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 105014501015590) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227975) (lf 134150351355924) (lf 3227975) (lf 3227975))) (node (node (lf 1319055) (lf 13690535960) (lf 1319055) (lf 1319055)) (node (lf 120960038027460) (lf 8855337974269622157364) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662547) (lf 134153573490756) (lf 16443662547) (lf 16443662547)) (node (lf 3506545) (lf 891810590002561074) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1543577607) (lf 109964249595944) (lf 134154512121936) (lf 1543577607)) (node (lf 133602945179827) (lf 138546787581976) (lf 133602945179827) (lf 133602945179827)) (node (lf 15034163400) (lf 8043744296414825070664) (lf 15034163400) (lf 15034163400)) (node (lf 2056439) (lf 801715504489578504) (lf 2056439) (lf 2056439))) (node (node (lf 13892968591) (lf 1135026965952036954) (lf 13892968591) (lf 13892968591)) (node (lf 33539064504349) (lf 9298167905236374257692) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013431976714764448) (lf 909801897895477256) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490077) (lf 127550328635404) (lf 3490077) (lf 3490077))) (node (node (lf 10330320810210796666888) (lf 918839886764048400) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 40136939708425) (lf 113263388508200) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 122610311200810) (lf 1925227) (lf 1925227)) (node (lf 3260753) (lf 91264834306086) (lf 3260753) (lf 3260753))) (node (node (lf 6509830173) (lf 864790088797028376) (lf 6509830173) (lf 6509830173)) (node (lf 999912930287337614) (lf 1008905280631341108) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 122610043666506) (lf 2023543) (lf 2023543)) (node (lf 3539325) (lf 134152364851250) (lf 3539325) (lf 3539325)))) (node (node (node (lf 22541129293831) (lf 112163273687086) (lf 120960775454812) (lf 22541129293831)) (node (lf 16443154581) (lf 6862999529118679597084) (lf 16443154581) (lf 16443154581)) (node (lf 9224371956933029675162) (lf 1080981572004216918) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 7305793433487435923464) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570207763) (lf 963849490866044944) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 819754091852234792) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 122608700391436) (lf 1990851) (lf 1990851)) (node (lf 3260715) (lf 118761349333004) (lf 3260715) (lf 3260715))) (node (node (lf 8043618171440365453450) (lf 112159850692624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595131529) (lf 1080987063388209192) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 107764957872188) (lf 7584211051) (lf 7584211051)) (node (lf 3473755) (lf 1044926380263669798) (lf 3473755) (lf 3473755))) (node (node (lf 417827) (lf 1135007169977434136) (lf 417827) (lf 417827)) (node (lf 12396716465226540187664) (lf 1080963974181027894) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056315) (lf 16376389712) (lf 2056315) (lf 2056315)) (node (lf 878301992559493136) (lf 7248412732) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 155659) (lf 119859854393368) (lf 972892981386952772) (lf 155659)) (node (lf 58827831894059) (lf 1080973869248479256) (lf 58827831894059) (lf 58827831894059)) (node (lf 5570600981) (lf 927853686309896256) (lf 5570600981) (lf 5570600981)) (node (lf 68727732019261) (lf 134155183317084) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1138699) (lf 105561169879104) (lf 1138699) (lf 1138699)) (node (lf 8120623129) (lf 864776898415689756) (lf 8120623129) (lf 8120623129)) (node (lf 139103053766813) (lf 1080977168320561230) (lf 139103053766813) (lf 139103053766813)) (node (lf 3318163) (lf 1044953869933412360) (lf 3318163) (lf 3318163))) (node (node (lf 3556974613) (lf 864770297587630096) (lf 3556974613) (lf 3556974613)) (node (lf 125907571875973) (lf 100063611633704) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257831) (lf 1004418175557320724) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 81371108704276) (lf 3408193) (lf 3408193))) (node (node (lf 270359) (lf 112160655245336) (lf 270359) (lf 270359)) (node (lf 129206375243915) (lf 8264961099116549947444) (lf 129206375243915) (lf 129206375243915)) (node (lf 13577380161132323242088) (lf 122608700489796) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3228009) (lf 134155988697130) (lf 3228009) (lf 3228009)))) (node (node (node (lf 4630585349) (lf 107214463729704) (lf 134153707028550) (lf 4630585349)) (node (lf 1974465) (lf 1008923970718318616) (lf 1974465) (lf 1974465)) (node (lf 135804116066455) (lf 1008911877701107776) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056863) (lf 1098959682065825800) (lf 1056863) (lf 1056863))) (node (node (lf 3154255887) (lf 1008919579315667022) (lf 3154255887) (lf 3154255887)) (node (lf 67623924949035) (lf 8043708243428550230044) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827031) (lf 1135030259722158176) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 5369053196) (lf 3490065) (lf 3490065))) (node (node (lf 3691175955) (lf 7600869285471334072336) (lf 3691175955) (lf 3691175955)) (node (lf 127008023060679) (lf 1008911876090232872) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500509225) (lf 122606687453222) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244363) (lf 134154915315732) (lf 3244363) (lf 3244363))) (node (node (lf 1269903) (lf 123151745089560) (lf 1269903) (lf 1269903)) (node (lf 14765629636) (lf 1008918478797406260) (lf 14765629636) (lf 14765629636)) (node (lf 16846315731) (lf 122608834707526) (lf 16846315731) (lf 16846315731)) (node (lf 3408249) (lf 118759201833010) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9597689991) (lf 117660831105064) (lf 16376332368) (lf 9597689991)) (node (lf 1089973376620331187) (lf 837755296490520604) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 104575551798932480008470554) (lf 981894677983346760) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023663) (lf 8117369107938839773192) (lf 2023663) (lf 2023663))) (node (node (lf 44531361882121) (lf 131954482544752) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723839311925) (lf 819750793317302312) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 1004418174752014344) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 108857020432396) (lf 3473695) (lf 3473695))) (node (node (lf 6107144219) (lf 9298023783451228373008) (lf 6107144219) (lf 6107144219)) (node (lf 57729796874309) (lf 981897974504865832) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 972886382303821862) (lf 3342675) (lf 3342675))) (node (node (lf 4362346513) (lf 981883680853491736) (lf 4362346513) (lf 4362346513)) (node (lf 53331750412361) (lf 7084387493895012302902) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 134153975357514) (lf 8121147447) (lf 8121147447)) (node (lf 3441023) (lf 1044942872669356092) (lf 3441023) (lf 3441023)))) (node (node (node (lf 40134926016521) (lf 1008913530592428078) (lf 16376332396) (lf 40134926016521)) (node (lf 65424633258023) (lf 8264952078723155656732) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321755) (lf 1080983771027472474) (lf 6510321755) (lf 6510321755)) (node (lf 8657838145) (lf 1098986070345285640) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570453523) (lf 79172890460176) (lf 5570453523) (lf 5570453523)) (node (lf 8657575997) (lf 112162266054696) (lf 8657575997) (lf 8657575997)) (node (lf 7047258181) (lf 14967046156) (lf 7047258181) (lf 7047258181)) (node (lf 3440943) (lf 1044956066809085964) (lf 3440943) (lf 3440943))) (node (node (lf 33537050976269) (lf 8855364976076177129488) (lf 33537050976269) (lf 33537050976269)) (node (lf 1044945627757707400) (lf 1135039055815114792) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449731119) (lf 6375997500) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 5369200682) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 1008908577555300376) (lf 1368103) (lf 1368103)) (node (lf 7718232147) (lf 7600923351756606799930) (lf 7718232147) (lf 7718232147)) (node (lf 8255332443) (lf 1044950569250971730) (lf 8255332443) (lf 8255332443)) (node (lf 900827137522073616) (lf 127557845188668) (lf 900827137522073616) (lf 900827137522073616))))) (node (node (node (node (lf 1204357) (lf 138551552344088) (lf 134154915708996) (lf 1204357)) (node (lf 1433647) (lf 119860458373144) (lf 1433647) (lf 1433647)) (node (lf 186923151409172) (lf 1080976073640771648) (lf 186923151409172) (lf 186923151409172)) (node (lf 14020102025499227553852) (lf 16375447647) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5033517067) (lf 1080973874818842696) (lf 5033517067) (lf 5033517067)) (node (lf 3557105689) (lf 8043681221830785957916) (lf 3557105689) (lf 3557105689)) (node (lf 139103053652125) (lf 8855419057754612645974) (lf 139103053652125) (lf 139103053652125)) (node (lf 3211529) (lf 1098999264485015560) (lf 3211529) (lf 3211529))) (node (node (lf 99516339626117) (lf 963849490866176016) (lf 99516339626117) (lf 99516339626117)) (node (lf 1026930679425286276) (lf 927843783054671912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 1004423673115541524) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 1098987170662236180) (lf 3547567) (lf 3547567))) (node (node (lf 221199) (lf 85769960259608) (lf 221199) (lf 221199)) (node (lf 129207314768011) (lf 8264979113515059462196) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952553) (lf 122610043617348) (lf 17248952553) (lf 17248952553)) (node (lf 3244397) (lf 882803388868755506) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10000343173) (lf 102258474024995) (lf 111057922818122) (lf 10000343173)) (node (lf 1466419) (lf 1080983764853276696) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 981896882375311432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974959) (lf 8117315064743311228936) (lf 974959) (lf 974959))) (node (node (lf 9731956875) (lf 981902379597906006) (lf 9731956875) (lf 9731956875)) (node (lf 138001260109979) (lf 8043744272225569259548) (lf 138001260109979) (lf 138001260109979)) (node (lf 12986944728738600452128) (lf 107764958093380) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326229) (lf 945853783786012684) (lf 3326229) (lf 3326229))) (node (node (lf 12282159239) (lf 8855247882485865283600) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489772093634) (lf 112163608395816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789404873) (lf 107764957872170) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359055) (lf 91264834158630) (lf 3359055) (lf 3359055))) (node (node (lf 1564823) (lf 810743593928343576) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465358) (lf 8265069185507607035956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576181) (lf 1044943972181205062) (lf 139104664576181) (lf 139104664576181)) (node (lf 3506553) (lf 8117513246216660074546) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11208351879) (lf 123158389325864) (lf 134155988697168) (lf 11208351879)) (node (lf 1482805) (lf 927827290380107804) (lf 1482805) (lf 1482805)) (node (lf 138003542139091) (lf 1080973869785677896) (lf 138003542139091) (lf 138003542139091)) (node (lf 1958079) (lf 891787497708158984) (lf 1958079) (lf 1958079))) (node (node (lf 10035389081661512728584) (lf 783705503086870544) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11658900734477227950108) (lf 112161863352360) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892581) (lf 1044909887320743944) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 1044946171204288524) (lf 3211559) (lf 3211559))) (node (node (lf 10537361547) (lf 8265042144118633463824) (lf 10537361547) (lf 10537361547)) (node (lf 119310502125765) (lf 1135020364117164072) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930667) (lf 118760075051058) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490133) (lf 91266713518118) (lf 3490133) (lf 3490133))) (node (node (lf 12953329821) (lf 837769590141796376) (lf 12953329821) (lf 12953329821)) (node (lf 53331750412305) (lf 864791192066850870) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880247) (lf 14496292944) (lf 16577880247) (lf 16577880247)) (node (lf 117660831105059) (lf 1044943972181000252) (lf 117660831105059) (lf 117660831105059)))) (node (node (node (lf 79791760605864921497911300) (lf 927848737836482614) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1107989974220161174) (lf 6863008536317934354460) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241869853) (lf 123158993502304) (lf 6241869853) (lf 6241869853)) (node (lf 17248952545) (lf 1098987169856929800) (lf 17248952545) (lf 17248952545))) (node (node (lf 14161191059) (lf 6862891436130552741904) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 1008905279020367912) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 860278798225293332) (lf 1908965) (lf 1908965)) (node (lf 3162419) (lf 16375447564) (lf 3162419) (lf 3162419))) (node (node (lf 85837127537679366701088780) (lf 8855419019271705673744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 58829979639883) (lf 7084387489496965791790) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 14967046204) (lf 16175194287) (lf 16175194287)) (node (lf 3473761) (lf 118760409694250) (lf 3473761) (lf 3473761))) (node (node (lf 127005875364007) (lf 900825483422728216) (lf 127005875364007) (lf 127005875364007)) (node (lf 63228026216531) (lf 9298059835337991585850) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255135803) (lf 122610312216668) (lf 8255135803) (lf 8255135803)) (node (lf 981891930814890000) (lf 127550597431356) (lf 981891930814890000) (lf 981891930814890000))))) (node (node (node (node (lf 1597575) (lf 112163273539612) (lf 118760544010310) (lf 1597575)) (node (lf 11142328850567594819598) (lf 138552156323864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672326) (lf 8043708263219759530048) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304224719069) (lf 74772159496200) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944059559941) (lf 119860458373155) (lf 15944059559941) (lf 15944059559941)) (node (lf 8120705065) (lf 9298059818845317169180) (lf 8120705065) (lf 8120705065)) (node (lf 1135030266232406172) (lf 9298167937122211463254) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3326217) (lf 81367887151116) (lf 3326217) (lf 3326217))) (node (node (lf 98966046916740) (lf 79172890591248) (lf 98966046916740) (lf 98966046916740)) (node (lf 47834057990151) (lf 1080966172666970152) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 134150351478804) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293509) (lf 118757188567060) (lf 3293509) (lf 3293509))) (node (node (lf 778263) (lf 100059182333976) (lf 778263) (lf 778263)) (node (lf 8634058123378647646346) (lf 864790092555223092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255332403) (lf 107764958199876) (lf 8255332403) (lf 8255332403)) (node (lf 3285391) (lf 7453376416366379712562) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 105557613084712) (lf 118760812675146) (lf 13221666949)) (node (lf 92487031301390908245950482) (lf 123153356161048) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123159866687688) (lf 1135019269706186824) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105591) (lf 882780298319052808) (lf 2105591) (lf 2105591))) (node (node (lf 11745222795) (lf 1008926176385433690) (lf 11745222795) (lf 11745222795)) (node (lf 137451705688218) (lf 981870488727535644) (lf 137451705688218) (lf 137451705688218)) (node (lf 141302345474265) (lf 1004384089891045384) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522841) (lf 107756703416332) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 819734305072136208) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466157489704943750) (lf 1008916274136809512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461640) (lf 122609640030250) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3539279) (lf 8117369124431514189862) (lf 3539279) (lf 3539279))) (node (node (lf 8191210140627507527822) (lf 1008901980485435416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813078204559) (lf 8265123228703135580212) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554908754100) (lf 111057050402890) (lf 138554908754100) (lf 138554908754100)) (node (lf 3391869) (lf 8560280139982768406578) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13356032135) (lf 138546786926627) (lf 134154915823698) (lf 13356032135)) (node (lf 4094074901) (lf 1080949679992406044) (lf 4094074901) (lf 4094074901)) (node (lf 138003407855819) (lf 113263388852302) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067569) (lf 990866690986704904) (lf 8658067569) (lf 8658067569))) (node (node (lf 87970662170760) (lf 864770297587499024) (lf 87970662170760) (lf 87970662170760)) (node (lf 516151) (lf 1008901980485435432) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 134155384979464) (lf 1925351) (lf 1925351)) (node (lf 3424553) (lf 120952453726220) (lf 3424553) (lf 3424553))) (node (node (lf 14698111123) (lf 927853683088670736) (lf 14698111123) (lf 14698111123)) (node (lf 119310502125705) (lf 1008926169741606952) (lf 119310502125705) (lf 119310502125705)) (node (lf 1639378441600868458) (lf 122607492759602) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3490135) (lf 1044953871946678310) (lf 3490135) (lf 3490135))) (node (node (lf 15101075617) (lf 981884780365135896) (lf 15101075617) (lf 15101075617)) (node (lf 62127843385361) (lf 1008918478931623990) (lf 62127843385361) (lf 62127843385361)) (node (lf 1112522164304265398) (lf 127550328922192) (lf 1112522164304265398) (lf 1112522164304265398)) (node (lf 107212047581200) (lf 115454224498748) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 110510650499207) (lf 1135014320695902262) (lf 110510650499207) (lf 110510650499207)) (node (lf 3691421737) (lf 7084387479601361141788) (lf 3691421737) (lf 3691421737)) (node (lf 68725987057693) (lf 8043744299713359953998) (lf 68725987057693) (lf 68725987057693)) (node (lf 3162371) (lf 118756383260680) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 8264843985735028801552) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 837769590141796392) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 81370236289044) (lf 1892455) (lf 1892455)) (node (lf 3326265) (lf 81369229508628) (lf 3326265) (lf 3326265))) (node (node (lf 121506840682645) (lf 1008885489422041104) (lf 121506840682645) (lf 121506840682645)) (node (lf 12175328513094792527882) (lf 112161863958574) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 127550328922172) (lf 16040911023) (lf 16040911023)) (node (lf 3162467) (lf 14496170026) (lf 3162467) (lf 3162467))) (node (node (lf 126456052433063) (lf 981890277923356696) (lf 126456052433063) (lf 126456052433063)) (node (lf 133605092909203) (lf 1080966173204283450) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598971) (lf 14496399455) (lf 16980598971) (lf 16980598971)) (node (lf 2684641304) (lf 972886384317087812) (lf 2684641304) (lf 2684641304)))))) (node (node (node (node (node (lf 548869) (lf 107215269134360) (lf 1044942872669454404) (lf 548869)) (node (lf 57727112241161) (lf 112163608395800) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056095482002) (lf 8855337980866691924032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 1044956066809110620) (lf 16846119099) (lf 16846119099))) (node (node (lf 109960357789828) (lf 1008913531800387648) (lf 109960357789828) (lf 109960357789828)) (node (lf 8120705079) (lf 918839887569354780) (lf 8120705079) (lf 8120705079)) (node (lf 123709890977949) (lf 981897976518230094) (lf 123709890977949) (lf 123709890977949)) (node (lf 3260675) (lf 8117513223126915891208) (lf 3260675) (lf 3260675))) (node (node (lf 29139004497941) (lf 810727101253877776) (lf 29139004497941) (lf 29139004497941)) (node (lf 11953940559313576148996) (lf 981884780365135912) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 1004413777510744084) (lf 16040927463) (lf 16040927463)) (node (lf 3277117) (lf 81369229656084) (lf 3277117) (lf 3277117))) (node (node (lf 120956816408724) (lf 837755296490422296) (lf 120956816408724) (lf 120956816408724)) (node (lf 113813212455051) (lf 1080959576134516782) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856946257) (lf 909834883244310596) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342691) (lf 127557845188650) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1089541) (lf 1135014318951071772) (lf 118760544239686) (lf 1089541)) (node (lf 1433745) (lf 113257751363608) (lf 1433745) (lf 1433745)) (node (lf 135804250415303) (lf 963875881427320896) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754468896988) (lf 666607517010395144) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1206980094371930116) (lf 138552156905596) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 33539064487979) (lf 1080976071224852508) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1080983765390327898) (lf 778319) (lf 778319)) (node (lf 3326221) (lf 91264834125836) (lf 3326221) (lf 3326221))) (node (node (lf 1677910023) (lf 7084360451406527102992) (lf 1677910023) (lf 1677910023)) (node (lf 118211393167559) (lf 927847081589604392) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 1004410480183771174) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260743) (lf 1098993767732101140) (lf 3260743) (lf 3260743))) (node (node (lf 1564833) (lf 113254932480024) (lf 1564833) (lf 1564833)) (node (lf 13758972100) (lf 900818889574252596) (lf 13758972100) (lf 13758972100)) (node (lf 16443662515) (lf 134153572704324) (lf 16443662515) (lf 16443662515)) (node (lf 3539313) (lf 1098987172675502130) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2617319431) (lf 13690535971) (lf 120960775323728) (lf 2617319431)) (node (lf 102816485367955) (lf 783712100156768284) (lf 102816485367955) (lf 102816485367955)) (node (lf 1794139) (lf 8265105225299742343240) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 7231925392399170682888) (lf 2056431) (lf 2056431))) (node (node (lf 7600842263877932630150) (lf 1080987068958376032) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860085) (lf 1080949680529866780) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564941984) (lf 1004413776705437704) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 107757508788236) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 7896071233846752313360) (lf 1269787) (lf 1269787)) (node (lf 57729796874311) (lf 123158993305640) (lf 57729796874311) (lf 57729796874311)) (node (lf 8255283307) (lf 16375341098) (lf 8255283307) (lf 8255283307)) (node (lf 3342673) (lf 1044926379994873894) (lf 3342673) (lf 3342673))) (node (node (lf 2214797329) (lf 900818886352863256) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998050958) (lf 9298167918430513791028) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147507) (lf 1004423676739420234) (lf 8121147507) (lf 8121147507)) (node (lf 3359103) (lf 891820483057057852) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13745036271621) (lf 927848737299611694) (lf 134155184308316) (lf 13745036271621)) (node (lf 134152566751380) (lf 7084360458003596869660) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956933029609626) (lf 117661435363414) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 882780299124572168) (lf 8658034753) (lf 8658034753))) (node (node (lf 3422740499) (lf 981863889643962384) (lf 3422740499) (lf 3422740499)) (node (lf 1564847) (lf 837768490630152232) (lf 1564847) (lf 1564847)) (node (lf 1089999768121016514) (lf 6375997452) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3309867) (lf 134154512121868) (lf 3309867) (lf 3309867))) (node (node (lf 1286173) (lf 7896134284241535614992) (lf 1286173) (lf 1286173)) (node (lf 128107668906121) (lf 123153356161064) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211047) (lf 107758515421244) (lf 7584211047) (lf 7584211047)) (node (lf 3490139) (lf 1099005863568146470) (lf 3490139) (lf 3490139))) (node (node (lf 1482885) (lf 864793387331960856) (lf 1482885) (lf 1482885)) (node (lf 12396716473473078771728) (lf 1135007169977974838) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389615731) (lf 118761349439570) (lf 8389615731) (lf 8389615731)) (node (lf 864770297587589136) (lf 16375218236) (lf 864770297587589136) (lf 864770297587589136))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325848) (lf 1098993770953326660) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 109959216431128) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241689621) (lf 963882483328925760) (lf 6241689621) (lf 6241689621)) (node (lf 70926889492541) (lf 134155385667676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2885787659) (lf 107215269593152) (lf 2885787659) (lf 2885787659)) (node (lf 4362510377) (lf 9298023790048298139676) (lf 4362510377) (lf 4362510377)) (node (lf 139103322218701) (lf 9298239990318203011150) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326211) (lf 118756383490056) (lf 3326211) (lf 3326211))) (node (node (lf 3557007381) (lf 900799095143464976) (lf 3557007381) (lf 3557007381)) (node (lf 1026932878649893058) (lf 1135007169977434152) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911047) (lf 118760074805268) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 134150351192084) (lf 3440961) (lf 3440961))) (node (node (lf 270351) (lf 927827290380009496) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 8855256909476329340980) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242064) (lf 945863680263340100) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3309929) (lf 16375447594) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 100059182333987) (lf 945866977925791818) (lf 1409392645)) (node (lf 1974417) (lf 1080981565829988376) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061571270) (lf 1080969471739166784) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007735) (lf 747672308961034248) (lf 1007735) (lf 1007735))) (node (node (lf 5301739535) (lf 1080977167783411747) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550665754) (lf 8265069172313467502620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 1135039055815180400) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 14495858700) (lf 3522833) (lf 3522833))) (node (node (lf 5838921751) (lf 7896017190651223769104) (lf 5838921751) (lf 5838921751)) (node (lf 118210990497927) (lf 1080969471201902632) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487820872) (lf 134153237741606) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260747) (lf 1098999265290321940) (lf 3260747) (lf 3260747))) (node (node (lf 1564827) (lf 131948911853592) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 1080976072835465268) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699)) (node (lf 3424633) (lf 1044932977064804402) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10134560903) (lf 119859854393384) (lf 120953527566416) (lf 10134560903)) (node (lf 1089971177462849682) (lf 864776894657396764) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 104576584825608357357961242) (lf 8855446071655795523656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 8560090965708674318344) (lf 2023647) (lf 2023647))) (node (node (lf 10035172900632860393480) (lf 1135039060579942512) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311901) (lf 837765192095219752) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 118756383383560) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 1044943972181000204) (lf 3490079) (lf 3490079))) (node (node (lf 3959644179) (lf 918844284810625040) (lf 3959644179) (lf 3959644179)) (node (lf 44535120437257) (lf 1008919572671741992) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1004410480989077554) (lf 16040943819) (lf 16040943819)) (node (lf 3375445) (lf 118758396526630) (lf 3375445) (lf 3375445))) (node (node (lf 6509830161) (lf 1008905279020367896) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434569) (lf 918839889314185270) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986896951) (lf 134155385520202) (lf 7986896951) (lf 7986896951)) (node (lf 3473791) (lf 134153572483132) (lf 3473791) (lf 3473791)))) (node (node (node (lf 40134926082057) (lf 1080971124630487086) (lf 1099005867192025180) (lf 40134926082057)) (node (lf 135801968418983) (lf 8855247889082935050268) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 119860458618970) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 891787498379329544) (lf 17249050865) (lf 17249050865))) (node (node (lf 10134659219) (lf 1134986279256260624) (lf 10134659219) (lf 10134659219)) (node (lf 11806492703664705601568) (lf 927840484519739432) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 122610311200780) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 134155183292428) (lf 3457327) (lf 3457327))) (node (node (lf 51129237020685) (lf 927820696129224720) (lf 51129237020685) (lf 51129237020685)) (node (lf 1044953874296258696) (lf 138546787581992) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194347) (lf 14965932092) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 14496006186) (lf 3375457) (lf 3375457))) (node (node (lf 30239724216359) (lf 1080966172666970136) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839151123) (lf 864793391090106426) (lf 5839151123) (lf 5839151123)) (node (lf 8255332411) (lf 122609640243282) (lf 8255332411) (lf 8255332411)) (node (lf 112163273441296) (lf 14496399420) (lf 112163273441296) (lf 112163273441296))))) (node (node (node (node (lf 1597573) (lf 85764591607836) (lf 1098999268511547460) (lf 1597573)) (node (lf 25841409253391) (lf 123158993305624) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531274456344330260) (lf 112163071918144) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 14020102025499227422780) (lf 16376389740) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13624369291) (lf 109964249989192) (lf 13624369291) (lf 13624369291)) (node (lf 8120606761) (lf 8265042150715703230492) (lf 8120606761) (lf 8120606761)) (node (lf 1135030266232520908) (lf 981902374564741206) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227913) (lf 1044909887589253128) (lf 3227913) (lf 3227913))) (node (node (lf 810733704834072708) (lf 981863889644093456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1026932878448541828) (lf 963872580610506792) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 1044916484390510612) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 909808493958610964) (lf 3178821) (lf 3178821))) (node (node (lf 516123) (lf 1134992876326060056) (lf 516123) (lf 516123)) (node (lf 8634058124478226456770) (lf 9297996781644673400884) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 140753663541480) (lf 990899676537126980) (lf 140753663541480) (lf 140753663541480)) (node (lf 3260781) (lf 972885283597484082) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1122437) (lf 102259078152232) (lf 134153975234634) (lf 1122437)) (node (lf 63225878437907) (lf 119854821228568) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798001593970114710) (lf 1008918480139583560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974943) (lf 747672312182259720) (lf 974943) (lf 974943))) (node (node (lf 9731956871) (lf 1008923977362178134) (lf 9731956871) (lf 9731956871)) (node (lf 104466155454618) (lf 8265105201110486532124) (lf 104466155454618) (lf 104466155454618)) (node (lf 12987084341976450695200) (lf 115461539487826) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408153) (lf 118759201587212) (lf 3408153) (lf 3408153))) (node (node (lf 14429642887) (lf 810727105817378832) (lf 14429642887) (lf 14429642887)) (node (lf 7896134315035445444742) (lf 927851479636181032) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 122608700391466) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408207) (lf 134151559004198) (lf 3408207) (lf 3408207))) (node (node (lf 1826967) (lf 819750793317302296) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929432590) (lf 8855364995867386429492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664461493) (lf 122608834936902) (lf 139104664461493) (lf 139104664461493)) (node (lf 3187075) (lf 945853785531105330) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 8053391395) (lf 16375447632) (lf 13355835527)) (node (lf 4094074931) (lf 963856087935942684) (lf 4094074931) (lf 4094074931)) (node (lf 121510733439131) (lf 1135017065582624840) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445859000902036996286) (lf 909801896486076424) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10035389081661512712200) (lf 810727101253746704) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1564735) (lf 927837185984806952) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 74774039224328) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 134153975185420) (lf 3227943) (lf 3227943))) (node (node (lf 12550643867) (lf 8855337954478412857360) (lf 12550643867) (lf 12550643867)) (node (lf 128106595147973) (lf 1008923970718318632) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930661) (lf 118759201955890) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359063) (lf 134151559315494) (lf 3359063) (lf 3359063))) (node (node (lf 15100813469) (lf 864791188308672536) (lf 15100813469) (lf 15100813469)) (node (lf 62127843434513) (lf 9298023804341949300790) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781975) (lf 14967046224) (lf 16577781975) (lf 16577781975)) (node (lf 119859854393379) (lf 111056043720764) (lf 119859854393379) (lf 119859854393379)))) (node (node (node (lf 79791760605869319544422404) (lf 981891933365026870) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1107989974220062870) (lf 7084369465202851627036) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605853) (lf 1135030265090900064) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248952513) (lf 972888579313844232) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013723795) (lf 7084252365015470014480) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 1080962874132037672) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1004393986301149204) (lf 16443547845) (lf 16443547845)) (node (lf 3227955) (lf 747678907372978196) (lf 3227955) (lf 3227955))) (node (node (lf 85837127663781805736280084) (lf 981863891657768976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081278475) (lf 864786794020339758) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 120952655151164) (lf 16040943823) (lf 16040943823)) (node (lf 3490145) (lf 1044942872669356074) (lf 3490145) (lf 3490145))) (node (node (lf 127005338427527) (lf 112163071459352) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033618214931) (lf 112162669264954) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599027) (lf 127557845188703) (lf 16980599027) (lf 16980599027)) (node (lf 85764256006168) (lf 134155988697148) (lf 85764256006168) (lf 85764256006168))))) (node (node (node (node (lf 1204363) (lf 927848736091652124) (lf 1044943972181082182) (lf 1204363)) (node (lf 11745419407) (lf 963883575726948376) (lf 11745419407) (lf 11745419407)) (node (lf 12618104422856248672278) (lf 8855365002464456196160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609606975708) (lf 118756382703624) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9887580933094851559428) (lf 119860459233370) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8120705049) (lf 927853683893977116) (lf 8120705049) (lf 8120705049)) (node (lf 1826911) (lf 1080981566367072342) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 81369229328396) (lf 3178765) (lf 3178765))) (node (node (lf 810733704834072708) (lf 1134986279256391696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 98531217821735768226848834) (lf 102262634922024) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129454243913) (lf 134155385077780) (lf 62129454243913) (lf 62129454243913)) (node (lf 3342661) (lf 990873288056635412) (lf 3342661) (lf 3342661))) (node (node (lf 86441664369572614215221262) (lf 102258474024984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 9298023803242437673012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 107759388057668) (lf 7718199347) (lf 7718199347)) (node (lf 3375473) (lf 891810588123512882) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1613957) (lf 107215269134376) (lf 134154915758154) (lf 1613957)) (node (lf 92487031319405306755432466) (lf 1135030259721961496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 15034163414) (lf 8043708267617806041160) (lf 15034163414) (lf 15034163414)) (node (lf 2105583) (lf 74772159741960) (lf 2105583) (lf 2105583))) (node (node (lf 13892706443) (lf 1080983764853276707) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026805) (lf 9298140883638609985564) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890961569) (lf 882780300131205128) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375389) (lf 5369200652) (lf 3375389) (lf 3375389))) (node (node (lf 1677910037) (lf 7084387473004291375120) (lf 1677910037) (lf 1677910037)) (node (lf 1646665) (lf 1080973869248479272) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 14497079338) (lf 128108541542600) (lf 128108541542600)) (node (lf 3178833) (lf 8560090982201348735014) (lf 3178833) (lf 3178833))) (node (node (lf 2214830105) (lf 1080959575597105176) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717199) (lf 981883682867068980) (lf 131405532717199) (lf 131405532717199)) (node (lf 134706416615604) (lf 122609103142986) (lf 134706416615604) (lf 134706416615604)) (node (lf 3416479) (lf 990889781804892210) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 138546787147816) (lf 1098999269451071570) (lf 7305658333200028598407)) (node (lf 12148170901) (lf 85769960357916) (lf 12148170901) (lf 12148170901)) (node (lf 138003407855771) (lf 1135020369486250062) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067553) (lf 1044909887320457224) (lf 8658067553) (lf 8658067553))) (node (node (lf 1204243) (lf 900799095143333904) (lf 1204243) (lf 1204243)) (node (lf 516143) (lf 1080959575597105192) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 122605478772748) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 127550328799244) (lf 3162411) (lf 3162411))) (node (node (lf 12550627467) (lf 981896878617214992) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147913) (lf 1080983764853276712) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639378441399517284) (lf 134153237839922) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359067) (lf 118758396756006) (lf 3359067) (lf 3359067))) (node (node (lf 1008911880453062800) (lf 1008906378532012056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62128917192721) (lf 112162400829494) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147497) (lf 7248535632) (lf 8121147497) (lf 8121147497)) (node (lf 878297594512916496) (lf 14496170044) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 110510650499205) (lf 900827140743299136) (lf 110510650499205) (lf 110510650499205)) (node (lf 3691421721) (lf 7379535384781250838556) (lf 3691421721) (lf 3691421721)) (node (lf 8389369885) (lf 8855401038958056620110) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 990866690986868744) (lf 3187075) (lf 3187075))) (node (node (lf 14161436819) (lf 8855139796094808195088) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 864791188308672552) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 122605479100436) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 118757188255764) (lf 3359035) (lf 3359035))) (node (node (lf 87971467575444) (lf 1080943083460100112) (lf 87971467575444) (lf 87971467575444)) (node (lf 12175328519691862294538) (lf 927837188803641390) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 16375341116) (lf 16040714415) (lf 16040714415)) (node (lf 3195235) (lf 127550328799274) (lf 3195235) (lf 3195235))) (node (node (lf 126455515504774) (lf 1008911876090232856) (lf 126455515504774) (lf 126455515504774)) (node (lf 1089990970954113218) (lf 1135009369001230394) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315739) (lf 14967046252) (lf 16846315739) (lf 16846315739)) (node (lf 4496621592) (lf 8560181070686570725444) (lf 4496621592) (lf 4496621592)))))))
set_option maxRecDepth 524288 in
private def p27587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf219cc2ff06710cd617f8334866f0bfc19b439b86020e6a1cec301073910161818404885f12b42174431895a10c2234c4ab08d11196255846488c712ac23144678956119a83dc30120f5131625484c4898712a426144c78952131a8bac2ff22e944de1819136a1f713e487d50af895a42ba85ac2e5216945ee01e908ea2f31dcc35cc7b10d71115e22b81bc8d971b2c0cf46dd8f621b723aec7790eb945de0ab817ea2eb017428b833c817b030405e8024a2e7138400e81fea2e3128433684b6a2df19b423d810922ae43848b5516d858245b2201c303080545b623d914ea2d7070c1609169829605da8b3c161016a06f20c6c665094a45841f5875f0ec21f243df876f0eb212dc0c6841ea2cb199423d915722c707143bd81770d8f1c54363514f83a2453a8b0c1510bea0fac227515f8bfa0ae225dc4a109750c5601c8314a2bb12b4254843aa2b7143429f51598ae215bc27347af8f621eba8abc4a1038a11ec25b4e5d9cba455c4d082871339455e14f9155851a2bfa72ec2a105160a744eb48019c56200414f883e9c570a8414e88069c43206c41f885510720b048a74e199cba38840b881731c313886715816d1c41454e286853a9cbb389470d816f1cb9454601a8080a02f3cbc80b840d20bd45161608b1e880716c42014bd597aa45127f4c15502fd3f3e33786209eb312b42eb832d08693b0677c8f59081a3d2a447cf0f1fd210347e7440381fe100a42dca0f00d22562409c85b111e0a6c4094ebd9d823a742068ebca29f128433684b7219a0bba8a6c14d07d611328a5ca3d16ce01a44be42bb85c60aea8a4c03700a20202374c7090dd10c5e1d0831697ab2f5414d828516192f56598828917a9451e01f8316a28b278c4d882831405450e07a8404a283005c00e8080a27f00d408c913d8036020289dc4ad095210fa89cc051040144de25584ad07fd44d628a85110cad08f60f2823ca2670c0c07a8402a26317f415d512f982e2aa41608bf6a25b152c0f190bca18f19bc86342f18ce60bc2895c30308051a6e3b6869aa25300d404351279da23b5c1d88ee2a1433d2c0188eaa8dd714340fe4691a1421baa281c0ad043909b6281859b04da134c0f886910f0d0af617182bca24b0b8c2fe82bca247055c0c251218cb6185a88fd1172235447627685328afb15f42bc84e6a237078c0478212899319d426451198a96078c04791010426445e84d869ea22b00ec08b51138cba185a849c2f90a9a424c887511185c6168c2d382b8a21f078c04a82128e3b1db438e510d89f600fc0f545bb89f216ea359c76d0d65442e2ca85930cad1ad638486b4a213137426f86088b87145c2e146e3821e05da0fbc64b0c8e07dc11146d785c219e40ee82f08d5719e426345cf8ce6188a096c3df039e19a4250856b05be02b4152876f0eea1f243d186c90dd61f1c35587a1220e087406980d50b1e16442808047011e00a42a584eb04261b9c371876d0f521a2c3c086d7001e134c0f8812d0b9e067c31c81470bca0af2883c56b05be02b410d5105894219a41ef84b8a1f7099487d510385ea13bc1835101811e430a87fc2ff095e12b419e50f98cf243e287ec09504211bd63db86f4a1f700ec0f550f98952077426450f78176037287ad05709de402a879c02d060e01cc878c6950e3143be0168306a1db08840ff50eb82b205541cc50e987be0f4c4ae50e78f921baa872c1a703720372871c4a1097205d4870c7710d831efc36050df8b22428439a50dd8bf217dc27350db8a9e160286cc2e105e1435e278853aa1ab17ec2468622a1a7053422850d18ad61642867c56b03de08721e3c4af018a0f1a866c7110eef1de43bb50cb8bea054415750c985c61814863c56f0cad062625582e30c0e195a0c3c1870342062285ec4d3217a157a862c50500960c9234ac7b90d29430e01480cd0141430633f8716a17f134c85ec7910f6e1df285dc58b0a92156a85cc54b0ab542de183855f21671c6c3cac7a90f291b7e85986dea16b176c09c82748e531ca4859c7b70e2d42c600c8013010942be2ed8139086542b60e2819f096e1b243e4876e8d631e7435850ab8e521edc34f50a982de029a090c3670111046e2fd84648117048400a811a8113022c0088088a14f12a4264456180b208022aec56109961572852c6d3022d428e2a4855ea13b0bf41b08314a12f181415c46d381e203bc0de46278a66427436943c78afe0f1a188c2fd06211896312863b0c4d001e0038003212d1b6e25783c68d231a4436d5091a1221b7a850c7c90f3d427e3db87288e430bf418b467f8cfe1c8284ec7b70f11423e17e908ea1371edc36f474b8e461caa37ec6910df91a26344874a8f17001c00084ff06451a0e341878a8df31a2437c5099805200b476347238d061c8a84bc54906f9425617e8314a1270df434686e6a1231edc3c846d58f721b52847c4f7062d1cc6079811e8d1b1a34398508d8f6e1b4a37bc6f721171ea4371508981ea047a843c775210b1e8c3555083826604dc0125081826a04c4012507f8bf6056423245c380ba0802177c2d905dd16f62e184d90b7909ee13d907f05320a044eb507f84f62f5413f8a0284f70a4c13d829113c541f60d181ab030941ee0aa8159073941e6320863f05fe0c041e550778c8619040bd817d037941d60d281ad030941ce61b83df129d) (ReplayFast.packedGroup 6 0x29c4116822517922be45b886af179619cc4e991a51789274e49b81c10cd2483490491048d5f24dc1128b71015a2be41168bc914e2070432e9195241a2e9c9078bc50cf2077487c90d3098e10e44e98bb109062eec0348bbf233e1abc06a44938ce2124a91dc051004948e627a853e8d0f1be434352078296481a91bc15302aa0092903c2c9240d48d60ac8184a46707b413b52318ec21cda917c52b00da463a916c63d0c8a188a915c55f24531a9c3cd5227830e489687d8624a1e72f2449b8b71046619a40e781d521e62be4911d20d220948862e98656a43f15b41da45ab8b56195a90ec56d0435486e0ea9122a4331a3436752178062029290ac053010543ce235846f21e60612909c5fb090a188a8eac2cf23a9479e16491e6a4231934111520f88fa197c25c520d8eea1e84842876f21ce02b42b590d10a06081c06a520b891e188a904c46b08e2188c2fd8bbea40f17ac15852058cea131a901c4f72129480603580d4a3ff1a9c36851fd8bf647ee0ac91c6a35f07448d751f9a346163a8fbc6830f2547d61b983b4a3e719c424791a8a3e301ac06b91efa10e12ea8f6d0e70d5147ae8408276a3d3181c234412f8ba204bc21051e78bd611f432f91e58ee21e7430b51e387be46ba8d6c569235947862b591b90f4e163a363c6c70f89477e0bc86c301a547760a88450a3b714348ecc05103fd46960ee91a48aeb15d42cb51d78a1a07fa8eac66105dd1ade35b8144a3a7056423351d18ad20ed28e7c1ad01b947360a68477239717a42284b9d973a2be414d89d2a3931c243e151c78706119a870c1c521c147161c183c6a387075c8e0c491098d46fe19383c4a37b04240bb46bd828a1af43b451bb838a12e28dcc1c3236f19ac17751a1890e131a249c493234146d633682eea36700dc0f550e1a20a43840bc51b18eee1bc28d7c66d05de433425c51ad815e0ed28d5c4f10a7d1e9e38987a6a353076c26351a7806e458235bc6c10d6d4696263848f1761468e8cb84baa343075c263519f829a17a48cec3eb089d466e2b48590a33312e48cbc7770f491abe3578768a32b01b4112822d16e22f24056865d0a560f7486890ad01a9464e1158088a32315b410e51398a1a44e28c7c0d5215a1642361d0850d8546362f4844ea3171e743b85189a20a461e84380d4a307460c263518583ae429a8c1c49117611ba637486d0a2cf00ec8b0c4f503d545361d683a70706126a87ec7830edd43ce0ac8bbea1df1a3c3b750e3809a013c0de50d388d6131a863c68b0d9d42de0cf8786a15b1abc3d350a98ae60f22849c5730b2d3976193843497ab02bc06a48138cbe11f48be480181fe16c412847d38022006c08f412d85c604b23e8c4a121591f3e17a90b6831b172c0c6426d83c209b23e6c1c521c51f2617a90f28f7f128c8a644b78cca12da3dec02f21511ee625591668f6f128c8b047b18bf2431a3d4c09521251e8e4008812862f0c0418b450385be140a3bcce5d17a91aae25486aa8edb0bd487747678a9a43f238ac4a321a508e60f2823884370b7c10d420f83c6083a109c1e3042508460f1821087030be41c044b9894212e218fc2f7063d0c9617b832483e307840f8421d85be08721bec2f906f908fe0f2823e8477079411d430785ea0c1a190c2f706410c8e17b832287f70bec1fd444d89461132228c4a308a10ed625383b48897128c22546c98e2a1b22389c7150e251c0e38a87028de71c5437946bd8e2a1af2357c7150d5d067e3bc819e8eab1de43aa46c58ef21b1239dc7790e751c263bc87668d5b1de435646bb8ef21aea007c709001d1a9e38486a68d3b1c2434e46fb8e121bea345c76d0d151a963b686a48f431e8c3d047398f461ce2377c7a30ddd1d4e3d887528eb71ec43ad479d8f7e1ef23b0c7bf0ec11d463df87508e031efc38047838f921e0a347c7c90d1d1d7e3e4875e8eaf1f243ab47358f921cd237fc7c90dfd1dae3ce876a8e0f1e7438347438f521d0a396c7a90e591a8e3d486a28e831ee43a0477d8f6e1df233ec7b70cf918e63e786388f971f4c31c47c78f9618e23c3c7d10c711e163e686388f071f1c31c44d38f06134a3c0c78109a51dfe3bf84d28efb1df426946d18f0e134a367c78509a5067e367819e8d9b1b340cf46c98da2067a347c6c9033d003e347800e8d171a2c00746878d0e003a342c685001d1a06340800e8cfb19f400751818bd6185a8bfc03d0e410ace16d82b2855f0b6c15742b185b60ac2227c4a3089d1076252841c883f129420f4421894a10821dcc4a707710ede25383b686f70be41bd437f85f20dfa1bcc2f906f145f625084b68967128425944b5894212d28b8c1d122e1457e171915e862b0bf418a411b8956046a264c4a909910bc617082f0a28f0bf48a3513185c644c28a1c303228544160e79104a21f153488741f7818207da875c30121d5432e16d90caa18b0bdc862509d89e6427284bc2e3212d41fe246907e84470b9c11143cb895e0f2a189c2fd062511862558460861f0bf4187439f86020e7a1ccc30107310e5e1808396878b12bc1e243c3895e0f0a1e4c4af079109ce172827284ef0b9413b427985ca09e21ffc30307fd0ae617182b8856f0b8c15b44078606101a200c30308010cee17f833a886f12b421b4435895a10d2219c4ad086509c6172827084eb0b9413a433d85fe)) (q (ReplayFast.packedGroup 6 0x343468c84eb0a924b9484f879121464d4e3088cfea6a30a9c887534f8b4e03cc1318250a69b178c3d78784a697012c2828322a69312a42568363087943fe25684ab080244dc00d84df21fd4d1e396930692cf12b425584af12ce0fac4b4534581e600ec08e5343895a12bc0298359066d4d0606683b112d14cfe0b380a4a67b169c128533987424ce299dc60b09354ce625584af07320e5c00984d70e414cde1e98a189bf312a4256843f1bf14cd632486410c454cce0d481b103094876059921ca66309dc126532f86ba4c6a996c1c526574c9425c53298d461a5a993c66907be4414992d1970b214c8e3518684a64312b4255931ca22b03cc88a531f8b4a44da98ec0f508014c6e02983368c33197c30c53198c0e058c15e523d859e0b244f34531a47a14c28e7c1a1239d4b9604892e4a62f08fc37b911aa62b142c19c53138c9a165a85fd0bf1a5d4c462fd84608d0f1a1c11f530f8122028224bc49702b21272986c15908d14c1e0489306a617059c691530989fe0d2c0248322a60f15241be53058bfa1882935c50124d54c0e27f834b0a654c061a9858b0a614bfe2db8620a503176c94052fd82be0ada97dc45322854be69608786a5ef003411f52f58a96157a368c23f0df61b42979c4d709c616e2978c2e305ca169c130824ca5df137c26c853ea5db182c2dc52eb808e050c03852e98a96157c164910ea5cf08bc29e52e588920dfa971c343060d4b8627f858b068e14c296fc36f212900161538004800f0ec4003874b0f154b7696e8798a3ef13ac27f83470b1614c48fb855aa5bb1a9496452bd8e960df2950d2b521cb1b9c35292b684974af432a86430b2e092c95082e705c2439411952db8b4a44aa96cc2a71a691b7e36f8306a58f19fc96352d786a21db296ac0ed0cf91a4662086910a054b4e22983fea5a3012403b52cf80620c1c92192b6a59b0044965c01b02394b2604780a0a58f1c5c18352bda57a092a962c2e505c21de2961c54d06f94b0625380b3033d4afe46c828711b94af617282e70dd50c561ac8314a5732e9c0bb509d89fe0c7a697c58b0ab53496029833a9a4702440524d218b4a16e267ac4f3061d338607f85b104a50c4e1b28039062529ee01e909c800b000c00282130dee08fa53ac6f30f95092e95c8cf519c2069c0d78d2502fe34840b68a751a4a092c17182e114fa0a9c69182611a5d29d6692824b0c960b8c3218a750506293415382c31a464aec5304a759a4a092c32582e30c860b9453a82a70586348c53d92bb84c2188295cc24b04ca34ba5cbc2c1172d4ade04780a4a56b0a9c88dc54b223529965338a65058629ca959c34b09fe0124192511d868613fc88e52b188460d6c957c50b06754aae07a811ca55313dc5c5c3630629092e95582e305ca092c6918d2f25522e2c69282a71a414ab61b292aea5574aac17092aca55f13cc18a52ada55a0a0c14489c4a55b266c1428ae8a55734bc954c24b1a4643ec12c8cf4a54f00dc952c4f903d5092e17182e5049a092c26c92a3802a07aa950c2e505ce4a7e02881fa988315ac2c7495785b617ac3c14955834a06b40bf495192ae254462083d712a925461ef83d312a1255e4ab8c4307aa313a5d4ca6917520b245c945af87fa10da2d5c5af0b554a7633a91a8a53706ac234521f8166487a933c1cf015e499c25d529983a6061294bc51b06d94a560b1860708c9498632f9260a52702d405b8024979719c45e55291829617ac157528f891e4a3a355c1dd0d554a3e3388622a51b197c23784b8a517076c8534a71839e0f545385289839e0f6c25d52878256172c20f5285a10200941218274a50705c40b98ea0a33714a48cd5281827210da07cc0fd01f206f293fca1d08fa263293ec5e908e6444a93dc2e302ae06f2879c0c30ae643ca93cc157057949de23c914e92df25bc654897f07aa32324b7c96f07be0f5c645496f92fa0f4c4b752758afe03141e4527387be3142380c7010e1948fe91f8306a36b07448da51dd8bea47728fec48923f9150e4b28c7507be31e22a0c54109aa150a911c65d039e0f7c23c9222a4e307041ef866908f6488a937d08701a544960ab9124a4db073c8f780d4a1df128409590ef097549ae02381f0a4d300d40415267876a499639c8774a4c704e421a5261a3ca45f25bfc0af015a2dfa92fc3030602118a92ec1570305496e1c192568e7b1b2439e525982ba06f292bc63b0c7e49562339253835a1b6a361c0d50d8605da928c0470a02431a927c6c70c2d49360a6844ea49706b42335249876e0ed427f921906fd491e0a782aea48b0284921c6a70e3d490610980470d161b9a91fc533247b1a0c38c5209830e41d40c2920901b948160eb9204a41300d403e9236a38f181415e51a5806a438c012518ba1c602025ced18b22f91abe3578b9c979317ec8e34bc583864754388877708fa45c249bc32b07891abe11589370d5e08b45e446af8d5e0f7c36b8bc4a32b056424381848d5f1abc1158b9ca307135c27185bea1e70cac1e450d389e216fa5e5c48f098d2efe084817496e31d843b84af983ae124490246af973a08945b88af9045a2f243578937177e2f2c2498bc5039e19a4906910508d6489a5dfc22d044a1abc0ea90f3178a19e48c14bbb838e2ec603480d4974f1b143884a71815e034a357c6af1739274e3d484508d5f) (ReplayFast.packedGroup 6 0x25c689d8de88a3f147c4b8840d01ca36a46ca8c3f063212a4256851b06da10f261fc8af254e35a46a782550b3e34dc6728c7f1b41147e27d8d030a3e06dc32081a90c9e22bc61f451f9a062e2c67c93391b9e33cc28f8e1699f333e498f8e049a0725c418c851b007e425489d836e99f337d42058de899bf188424d4cd9887e3812661c01f073d32f627d803f25bd1b4627d803f0da1319619f9094954713fc2808971a2763192457c4f904c246ca361c0070d86337a39ed13b19d91b461aa90948d8743ec679444981e6097c12884d903d5045e076859f0da1001e0038df919b2045c3618cf909d64ce468180310e7a112418346c3822e347c6fc8cd9022e33e46898d150ca606ec32081a9263e34343618d032552165c6858cbd01ba162c06689708d87152c27580310e7a4d4c3e741179bf2001c66c8d05022e22bc55190fb0d863522551d3210c9206c46c8859f1b52353c15e934e915f4c8427588af1a6e349c6c881e30a960bec85f8d8c915f1b0c89d8d428d8700c427588af0893152c04780310d85045e68281171a8a34dc99084091a79045e6828cc31bf24c84551854b09d60bd401881170892166468384091be5341e27c8265266a1702551cdf90a0213fc87d8aa2889300c417a854b03c61e0485e86a308fe4ada08bc1e3007637e425584af0892383c27c8265266a17042cc84e30f020e7c351801f022d341687d9321221a095412f8d491be636046b1859f01da31fa66ec54b23ed336668c8ccda1f6385a39ec73d06863412665c71f0d4e4b2208bd2b702ce045a663c2550115326627d8b8a92e312b4255897098870ec49a54975a4860292361c4a9095632622acc1c10d85147e2758de5154642ec1f6c3b10f22009e84f9306800f147c87d897507da147c62185490122009c66180071bf213ac25484ab0ab2326638f871b0d4e1e54052855f02ce4cea63fc2a7262d25d687d8dce804f00ec0038c43264237e432981bb0c8212b40d484ab18fe165c06e8027193237046df858b019a25c64ba83eb12e1326627586490c8212a425580910a923264663855f0f321a940528167093644341328620998f13ec25484ab0c16126c0b38d6f1bca09942e085a71a764a846a94c99812213ac85d92292185009e27584a9095a331c6668ccb012215242c590bb0f221e6484f86a5260e0dfc98783d507d63262003c027006200a40038d8918fe331a003c0290062310c0038cc3a1f636a2003c0271bf213ec84a8c7f1996001c661835519a131fe27d82fd2642194c32481bb0c8212a40d8864f09564d0c87d81eb04be18842d980990aa6126c273811324761462621cc4318fe00c48868da098ff337466c8c7f1b96310c04882f91a0e1c5c38f86a7007634b499f811e9a5b037c079867d03ca3572683cc43007643ec0f5910d09d215646d04cdd9b9600d462192cb19b933de2cf826b047933766fc80350122020404380c901421a9c38f8cdd1b4213b44574cdd86c637fa63fc4ad095e01240238db722ea34b2621c1b70c8206a4327825f187f43644b4c2750ef1259e2e68782800f0d1c00348af860e22761a88343069a36b46658d331bad1566183889d1c09147e6fc8d070a3e156468184ed00620d0c1838717213e342c1d893071a31156617c8df912d2194c32084ad095612bc68583b1068e259c68c859709d615242c59307188622bc6428c7f213e1a3418487910d9e15642cc83f50c1644dc2dc8f2692cf342c2578c3312ce32f41b18d1292cf06ec0d484af00c2033406e895c8a3f341c6fc8d050a3e259c6818d19095e12b48ba8cf7268632f40238207005243fc68681e101220be44b484eb0a920fe43c493011a150fe633e83f90ef9259e683851f095e12b4682917519ee078417c8df912d213b4018873d060e1c7468c85490d9e166489b83f11a191cf625684af067e0d4419b80531979147e6fc8d131a0a02446998cbd00521cf4681835109da0c1c38b909f12ce0dfa1f6c3ed0a3e347a4b4c4ad095e140427f8cf722ea34124b3c5491a311cf60dd81a90956342c39e89671a0a4d0c65e80dd06a6371a4b3c4ab095e0d1c1d88c3e8e7b342c0dd81a9095612bc1aa83631a0a32f406e93408a3f0fb40dd84a9035212ac257851f0e7a4c846c28e0522ba0d541b180dd12ce374c6d78ccd076203344b5846d12d1259e1f6873d1b0a38148ae8de5037606a41aa83631b76037466e83b1019a259a6f5cccd268636ba6e3c0cd12a5361625484ad087e371239ec3ed264237cc28f83ed081236a21dac73d076934ce25684af265d34ae1ea80af24d9349e25684af0a0213fc69391751b09319625684af1a5245d46d84c61806a01440434aa3895a12bc69991751b75227625484ad067e110a28fc3a9264237ac6fc86530c8212b42558e091bb6165c2c58c6d07d63192224c4ad095e140427f8d2b22ea36ca1f6cdf921464b946e384491b320e940188df9263e37ac04886530c8212b470483ed07d6147c2cb8c648a3f162c6ed43ed8a9213b417c84ad09562274630837f07da427c34687170f221b3c183851f0ab511266e38091263e0e9422484ed006210246e9834d060e1c7c35380a5095212ac23a847b18d5112698f84a9035206c42558d91089231ac23d818515454d568cb858e9b8f4c7c6e08dc708123622972c3a922f5428e98f8d151a0e))) (q (q (ReplayFast.packedGroup 6 0x4f1472f8e53069a39629e2d3c506a60d447e453c59f9a0d3c7f153b389d613bc80850db8776436a07fc5b101fd48ae2a5808f24560282329d3b30ca54076323863f0c452a2e33493248cab305c4fb828d179d194e80e8a8a88af1954329813908ae4a029e1c0f908014f069608527264934160a684711a09224e1d88892a77f0a1c9dec29f13b14eee0e481449eef0d3c7bb51f98cd247e25dfc1bf177d43360e8866d097643348da53b987060f123d3c7a7236d4ede0d181b301b910762e5841ca76b0bfc17e836aa76740740e481c313214e462f4814d08ee113a5ffc4b9272231e2564cac905860b3c5404ac995920b045ff494d91ea2532930c47924c14ec624783ac83e3012c0f851ff8b8e17248ff51bd88fe46f247ac8f511ee0b2449f4f599eb2139a9d7c327086d2a3e16282c7151d474e24391d291eb0b0c16788f4a75b07240df88f6a757074425d53a98f3a184a907c6472712483c8ac40ff81fe10129d3d3a72752252c14c88dca7530a4414988eca74f1abc493829f11ad4df6120937d0575496692c90a6a417191c31f920aa57f4e9c95f829f051a24ea9d3c94b11da0a1449e53a58342131a9d1c33300bd4e86323863f0c414e7e1638a7ea71b4e3473e539d822605fa5f4c2c517d14e6e12092fca73303d408c539788460db29cac327087d4e4e05d83c4a7230f4c62e501d83a207140e5898892d725ac73e9005068a40729c7ce7d200a0d44824538d82863c729c5c4f126d54e262da8fcea6bb4d949ae4a83857e0b2c1668a829e9b14047a64a8b93fe06fc5455387982a304c1e98c0ca70b13bc87853838a9e0e6a2ddc5a70b752e765ce8910a32f465c94853818b964dca9bfc991021e273a9bec1ab04e9357600f8118814712840518d5ca2cb04248b2537b85221aba9bcc14b200d4dde13a8273026a07fa97cc1290b9a4be2363c47f0d8d045e0f281168dc7052c16286e2a6eb090415d537392ae17ac16487bb0c2d4dc62528ffb0bd24dbe3b087c6a6db141c29d536b8a0e14e269bc57b1a6d4da612482baa2f311ec08484b522f205128d4c49123514d9e32a86530da604629b2c30305fe10ba9b1c305074d4d861228274a6bf17d40a8844ea6bb420c21a535b818e06f29acc48908cd4d5e824900506864072363c6170d8e05da9a9c1390f714d3e24691d2a6474c8c05253418cca12ea99fc24121694cee7bf83511ee54ce609c82789b7707745e54b9d896236ea30ccb9d0c314cbe084810d14dd458e8b184b8a62f072c0e38918a62b19945b553019c3a3b7c1a88ec6a5ff197c23c917ca5d7068423252e587d6107a970c24122614b7e34a8680a5af119c230815d22554b2e2e584208f5b1e743d652c18cd212ea948c66909654a3e2428466a4db058c0ad8404a4d704e413b52678f5e178a931c01b010549660d18434a4871d84386523b87d64172907c6470c7e4bfa904c3e908292ede5db893507aa2f0a8fdca0718020a7c61d51f1a3e247ec46b828111b147ee1468299124947c649e86af04fe23b25c7d1f10d5e2e3c14689d0a3e347c414c828113c147c65f2827f1481244e48d891323c70f4c48c51e1854228028eac9af165e0a1458551a1809e10da30fc4890c3d467e02e81fea32b39d474c83431cd945c60098019010d45762e68129216d44de33281cb097543f684d8766814f052c3e840a38bea43f2001c0a70006028a878c02d21e144a61af8053262943c603a90f10ed943fe0e9817ea1df14c4183411785f6045a867c1cb21dd430e0e391f08f9f13bc3e74daf8ba636ba683c46d1a0d42fe10192ea9a5f13ac69750bb87aa499a348c56b0d21428e33591e09abb07146ae4d2d839e34b20bcc47102f141fe27592e0a03f13ac85d500785be4b027ffc1cf23c53fee23a919e8f7f11d43df44b7894212da739c2df219d39be103926a8b5f174c2d74e6b85924a42732c5fd251d383e0eb91a09be7070c8ea4de583ae46526e7c1c5241d2f262448bc89b97122c8fd476783c61d9a6e3c4ab20fd36fe27692d69b772d141ea8b469b6f023c2a582109b5f13948418025065e10d26d6c46d22e136a60e992089b430e1c05f83c49b2b00d427b835921293646029835d225136362ed926292a3141c2848656862713cc18943b7897249941db43cd879a2542644c15908c925ee0eb84c4866f016c19b496b92d60d3c1a48ffc92d739c41a08e68879b0f344b583d107ba32224b5c3cd12d60f3c4bd496d8a9e0e7a1e6c3db07b20f344b64d89891610126c2c057037935be6b783db07b2258a6b7c96107ba31ca6b4c0b30ada0ee26b1cd851ac635bc1a58d689ac736146b18e67068e39aa6c2cd891ade36146b44d899ac639926c2cd6f06a63fea6b4cd69200d35be1a78351068a407a6b4c35306923ffa6b1cd631d020d0c7374d63869a0d047394d5d88e245f26a9c1c3039a07244684d4f839228f26a1c4a1094a326a533ca67021e04244e24a67931204345334d3b970a02b44be4d378aee139a699c4830706496c26381a1034a119c32386da9a5b02b41ef926f2209349e05783d70ad20eda68ac4ab24b134360e990f69a17075486c4179829a05e2683c7b716e212d2682c1c502ed05e60e281789a0713ec8a34cf980a2339601b80868a3f146c361851f19b312a42568cd898ff12a4256843f1b29147e28f8c3fa63e) (ReplayFast.packedGroup 6 0x380a1f0c03701010c7e0788d1d0066009ca0f831f004e129c25284a10e2e1c6433f874107c20f9c709835b06ce508a27ec0cd19e10c7e0788d1d0066009c25384a11c060c7c27483070e321d041f0858309fa150470944fd804e128425380f11a3a00cc701831f09d20c1c38c874109a30f841f3c58b1c290c7e0788d1d063e103c706431f81e23474013840d1be232ec25384a3094a12841f387170e3219fc3a083e10b0638542c58e1309a20c7c6dc8423188e120c622431f894e129418f84fd0a791346251849f094230d461b8455097a50021bdc09106f50f9e0788d1d004e00cca0f4027867e009c6d3834f0682336c6dc808580a63392013c33f01e23474253802719b60d4c1a4802b1c2636e470184f30a164254008833b19e2108c0668df1081633d470683a11c2a42ac6e6402799e203c468e833f0072385425384a3094a4ab484a83111c2613541a3858b1b72380c0298d25084637c407280850d120fec20584d11c1a34bc1d08791004e3732042c4a709421d141f380c9010903c670a8d471b4e31f470984f301e2373401e84a7094612942a483790e561c8c63292ad284a4252642c357284131966a38da718fa384c279803d18c931f60788dcd094e128c70a854906f2427c3c8901e81e3351c6d380f1183f0e8468140f19a8e369c01e84a70942385407893ef0e420cfc2798e130b160f8439f867f1c0612941b1835519b64acc6dc414f81ea0092078c14f070603c460f8e0298970bf41848f58983f38546a38da7094e12942508a7b1c26162c222833f06c60d541f08cdb1b721cfc33f92b281e338547068d471b4e00f46258a7b1c26162c35584a701e2481460f8a25053e3232078d399023203c4232811b0c76191c2cb8ab108fe323a625c4c312f6131431d939925d5053e7018d7f1a8e369c70a803d094e128c2528a7b1c26162c0a78c7d190a10e457c8d5d27fd053e70a8d471b4e29ec709858b1afe128c2528387029e509c64a414f9c2a351c6d38a7b1c26162c678803d05fa32ec24f8439029e336c62583bd0666009404180db0da5312e2518db9282a0d1c6254d7f9c2a38346a38da7094e128c2508c831c0629ec709858b194215cc2cb866f194a18446bf49538cea130a0a7c4a30942053c0668c4918964a744a95429987230cc61b94278cea424aa12c3572847336ca10cdb9064301241904041894e12940208053064236e26b0c59f07f5351e678942119b6351c1a08e031b2236e26a3d42119b600c425384a11c2a440c38b871921361d041f0858b1c26469c12f8d7f1a8e4ad46b054218062129c250814f019a0f8c3a08719283f440c70a414f86a60d3c7098da714f6380a049d09b0126084c0a7867c847b167c11e437f8a920dfa03ac02900e950762b4847b07a64cb2a0dc669097150668d984d523b12ed61ef83d717691ba60f186e8a82f1214355541380ba504aa0ac6750ae6131c0d283c8a827145c19c54118bae10d2a07c4dd09ae14fa2d4c5ad0b52195aa06ca07129e01a459a540b8b46168432b54098bd211cc30951e58cbe11e42f591e5096546460599190a61f15a41eb858e9cbb0c9c72e81b3079142ae98790ab260d4b2e09592ca80f319a403c4635864e49d203dc66307be01e43b987750f5e1e842f186350b2101e60e783df0975000603d800100f1501e2799094a80b04540c354038a26195aa00c9510a714ffe1d4839f09ae42541d653fd89f64252831c40920c54fee2938af6a423484413c53f9892225ea9fbc1cd05dd417e23983eb20bd29d625382df0ada29d410e53f58676015c36d53f38a4e14ac5b053f1834a06b487f939d022a4a4a9f7c03d06214f06323863b0b2d1a3629a853721b9147e33183d927810fce28f8df8801f0bec1be87330d1a003c1f986cea65b19a499653ed858629329f4c2ff27d14eb65448bed0592308a9c4ca4f16660b2458850bf805642fa0c6c46d03194d860e393ac8b7709842dd511584be4452947c5fb251d17de2fb9388a69f17549b0526b8bf64d3a917c5db24d5467e28b919e8b5f04cc2d743f985f60fe21dac4a70769489e1ee922ea34312549134e9780a646825e7ce9727da2f3c60b53ed85060a745ef4bcf85162f3a545ca8b25814fae11793d6a7d3143c27353e79c424fa49f38c16a7d30a7415089f69997332c18353e78536286a283c5070b014f961938d8ca7c700d49b353e186820d347ea53df80a24f2204fc00d013d4f2e23d847516b94d5614e8a3ca1ef076c87b52bb829a052c58c47678cd24d5494845118a2207f2374c54d0dd21d9a8ccc6692332163a3d1c1e90456191c31f864d0c424aec2da87790f464f2c13953dd95fa0b0452553db96462d0414f89a2a7b309048af53d5a50210fa7b2d3d516913a5e5a58b25050e2c0a71bcf651d2e081471b4f658412080c7b253d789ea4db295dc6470c7e4aea9eacb4707a62d129e9d101222e36da9e8c66522ad02e605c80dca79f2dac597829f135d40ae1a8834520554f36296852b14814b0e04a92c29d13102474441d983b20bc2710c9a516960a7c59248559c4221540e8883ea7971934288857d26ee07f29e4c51103fd43b628890eca78f38b4736840d1d114cee21b843ea65709dc3bc4f778cd24caa7a9c20904063d4a721c52d0a5631e271ecf771c7a390c1a68e3e9eef4cec1a98f76a78b)) (q (ReplayFast.packedGroup 6 0x3062301c52505921b5c5f5452588fe14922d0cc3d1522281c5f9847f0592149692791bc88af009c69982b507761494503829f18020a3435581dd08ae2f62199c027010634cc1c08439056a1214a0b8603098e068408d8423079214948fd430f804e020c699838108720ad4707830f0666121426381a10236108c2d043338702020c707830f004e34cc21c82b506661adc2d0c5a107911ade21383bb03110cce1c080831c1e0c3c69984390d6e0ccc1fdc027093e502c1fd46b7804e0ad42d0c52518750cce170912f19650c3e0138d3308720ad41e286030846369c6b3846b04f50ad627b830e84f7286c61d8aa918f61adc5fb40838b420e0401384a304f60ad436d83c50aee15cc17f8423064e0ccc3a4860901060e9c637460989ee139a041c0272716020c0cec4a30c11020e251819d069a0d4c2938d8f197e28d4636808323864f8c55d81091a01067631b84a3032206743168d9b0bc637b41a787b5081a102466a86bb1a2e381c0a28035097e28548e193668e9315dc01384a309424fa427b83a718d514862938d7c856b0e0425184a1056a10e42908ca3063f28cc07f8c8e856b0c0413d85a10702009c25184a11bee0ad421183c91a6e13c427e874918910ad6013827b0b4237dc251831f056a1d2662686098c12282237dc4f10b71182614f8d5d180916862bd833107910ad629283c906620ad2292c0270ae60eec9c584fd9a3a0d341a38d82856b0e0418f8027093e0f2415a82e509fa46ac6cd8ded069e149227ec3810792109c24f82e50cae0ccc18f827b004e0d341a98d8f197e020c263861b07f713e42dc42b587920ccc1c0831f09fa0d341a98d8f197e0ad4041c4bf03b6365c041840b006a340215ac3810792109c24f834d196a195c2a8851b04f6009c25184c7191a186c2cb8d9f0c12162c15a83fb194d13f601384fd2356366a27ec38107920c7c013849f069e13f48d58ded0a4b335420684091a2e381c01a84bf191a1b4c0bd811889fb46ac65c431f888a0e0213dc381004e128c25085a5063e1484251802709fa127c29285a104f6502a2d0c4a30942328c01385a50ae60eec64a938b194e068c2638c6f07424fcc68e45258946009c2d285a7093e09eca0583bb25020fee29282a1051a2c1a13dc5a50b4e166425184a505c20b941258cb7196203b41fd874d0df609ec67b4525a16a277414589aa8a4310e41938a3319464a041468be089fb169c27e431f804e169c1c084a30db60f142b98327063e13f65048c4d051a42d45ed431f804e13649b5831f0b32128c2d088bf1182329c1a683530a4a148427e8c650e92361a632c599255233143a4c54924320de227ec02709b24dac27e831f804e16942d38599063d168601385a50b4e166418f858b09fb0d341a98d9f2552335a18fc4a3094a37246ad8ded01da0fec3a4872d063d0e0601384a3094a13f42d085990b4e169470883bb1b86379c6ab80ed07f61d2439683811a8116863269365004e13e469b44fd89fa009c251849f09421b6c1e485a1064e0cc46fb8c6509e238346fe8c489c1b4a3c6c94dfda1f2128c5048c05053e3132632c3010946139c1c28c652516384c4af4df7860213dc706830e89fb427436d83c907060c9c27e8df68b43502c2d285a09bef0f2419886db071e0c04013849f1bee139c7ac85a18b4206d42194df78602169427344fd804e13dc6c980271bfa13c494784fd0b1637da84ed29b004e42742d2864d26ca34da94dc4f9004d4a3e1a68df6a13b193484e8e109eb317fc32b86db0ba63d6272ec63f0c7a39728f4c4df066247a2929cd3318cd2a860cc8191094a303c5508a13059e37cc5d391bca497057401251e99a6e0f0c1e4838f0366504427350ab8706318a84ec64707764a6c2194f59871e139a70ac1ad077a11a2709c53f0b2d3846218842f036619341e44c35865215ec1e4495f986a257c1ee8c6c9c1b0e142734e0387860f143268df1836610da6e6c5fb08d136e62448c629b6b0f0c1e286472495369e23084630c8e494a35bc1090d6d359e0b191e88d6f06640c8819d059205dc6b386b69aff128425182a116b9359e1a78d669abb077486c46038ce212149d2928e8bff17fc30184e69a8f0a845a74d3185362d8268ecdb50682366a678c0bb0791339601e909499b7129465dc4a118c5325632683bb086d323e14690b517c1323621483bd037932160098d5c98fb14242e984e698cb128c2508c6a988f089c8cf4c4580620dec39483068703129c25180950a9a0e023a3c4a7094612942508c93064e320a3a0c67109850c4601f83108e571d04395474380a6311239fc01b023113f625384a12851134625184a10916124462443e7802602021f1c43921f10dee25384a306f50c7e1bc8e1081e30cfc6724041819a01d2013c31f1b4e03c468e84a70946010466d80270e7e1d1c84f86a719e2033468183e306f637321f1c3a10f7a38321bcc4a7094615241bc4027804e0f9c70940278082336c01384a709421344392874309fa0f8a268c04119b60c7c6d38027094e1294642831f1b4e13cc01384a522b614fc698850b218a36e2020c31f1b4e01049568e128083009c268873f0cfe010418f8da700721d146dc8c4586b2021a3a2c4a7094a4272268c31f1b4e009c25384a107c603241f38e1306ca02221f3c0270942129c268431f863e) (ReplayFast.packedGroup 6 0x115c273838f0db602ec1df445781060fec22b80268983020c0c483fb0a42009a215c18907f6020c013842b0982148692d861d0b711306252830f1975115e33785b888570c3c25284a1004e13dc31b818886670c3c0c480830c7e18ec19983830786257c211843e866712841878456863f111421f83270f590c3e0c48083063e12f469986790ce219d41fd80270c6606640c8862d0b7213dc2788333087210ac18784fd08464a5429084c1182a0a7c50c452198f6286c60b8ac90a4a2aa2260c5271b36381c2048dec88570c7c01380830c860fec0c486710cf212f42609257066610e42dc84f109ee34cc24f8159191a13f48fd43339a66129463384a50d6d0c7e0c48d33010619e4252831f0666303c252860286670c7c0c48d33094a319a18fc02707f6020c33881890b721d246998e5d0cf218cc0cc81910c5a0c7c4bd830e863f1d243198199032218b4243830f9522300461e819d140d0626041831f0cf219c433a818907f6009c25185b90b7a13dc278830f097a10ac21c88c1267e0ccc29083ad18211486251829f117e28e451a82c30a410c3e041831f0cf2062425184a50e920c3c33c8e5d0667282414f8c04863f12842518189063e30a414e8b5c863f1284251808303120c7c1998c48863f128c25084a5192618fc31e8327063e1eb2199c0830946128433b8ca107ba08ac4b9418983120ccc1fd8083004e128c33886551cba31343a485b88cab020c251867107f6009c25e85b909ee0eb463743fb8106128c1fd86550cf21d3451b8d3118551d3632a80270106169c1fd86790e9a128c85a88c191820a7c14389dc918327f41468bd2917f128c14f89ea8e9b1294251842b192d19561fd80270b4a139426c80830c8618fc31e84a3094a128464987ad064e312432a874d086606ac0d181b3026628cc36d8387117e127c6f38ccf062a469446048bf89461284030806b276e25ca3a6c4a107f6128c041863d0c7e009c2d284a519261d343d6465589420fec2518c6a87f71954041863b0c7e009c2d2895f07060fec23281ab035a0f2431e84a50942318c3a684328cab020c31d863f004e16944af838307f6322433886790caa2634543829f1551195601388bf0b4e42d432a88f9143a0a7c63d48f98c6606640c8862d059e23e41438525143523e69de8bde87f7020c013863b0c7e16944af838307f623e466d495f8786385436d48f99a66020c013861d0cf20fec24388bf894a2a8463443fb8106009c2d284e509b2137c31f863b0c7a1eb41938e150db60e441c188bf215e10cc84188f90cea14e401382b51c1a0fea47cc027056a187424e85a50b7a04546f388c19b26103468848bf897a1d323d6cdf107911d3619384448e93009c27b84f11c1910ae25184a5061f1d24612408388561d34699830f0106129436b86b68e9b0c3c2158083094612943a486d718491d2614f8a2a8d6f303c301c29f142510ae04180270856180c35b45a38b46169464446b7894a12842518c9318c60e0c6d385a50b7213dc1d246038106129425084a31926009c30184f70c6f318c304c383074d180e013842b010612942508c9d0946324c3198199032218b42dc85a518c60e0c2458d67156e2fe41648525145910ae25184a1094a020c64980271b7210aa2d0c5a1156d10ae25184a1094a324c2fd842a8b430424516442ba1564b5c2d28da68783058c30382ba877b1f141c0c71305dd0c3e0418d430106128c2529253192d06e62fd84850cae069c263419d859e14920c4c4a3094a325a041c0270946127c04181a5037202ec0c4819d0666429c21c84c7189a25dc63783dd091e329c2b9940b061e16e2199c4a30942328a13dd28101fe42d20cec189033a09ea187c4f10b2d09ee25184a11afe28ca0cec083034a009c8538439098e09ec0ce84f7056a0e842478d211c05067613d8083034a429c21c8189017606741878333068202246604333811232fa187c34f0692360a13dc083034a429c2638439031202ec0dc80270946127c1e083bd084e502c32b861b0b7213dc2788597074e257a0c4c083017606e40d280270c6e18cc24f8199032218b4187940b06660e048538e0f0872131c24282b508d616e4278859708560f0c213818904f6168435b860311f20f74553442b804e0ad41de845309fa4a041fdcbd9140e0a3461d4381861e020c199838107f60f0c1c783010bae176c0dc849f004e502c05d84e7004e128427885970a862f741468a1687f719142158e14870302ec0dc81b3093e195c1c082ff06620c9c01384a10bfe13c42cb83bf9ade30da1c0c43708ba0f0a199c30f010606b45e481b907f50c3e326808303660f0421b80270b4a0efc0d6830f179216e427b83a6861f193404181b3078210dc01385a5060610d42b985770af602ec0d2830f08724e2c30484fd140e30ec14f90d918010c3e2b984a10a860e0450b40838942020c1878333064e0f141c18457942e31d41c0c2a1168d0cce1c08445061f0e04199830f0872020c7078d330c6e18cc0cc81910c5a115c36d83c50ae6108c6d38d6708d6168435b86030d770a8452946b7943a27a44c68a190592149c88987ad0bc5115e1c08333061e020c69984391c1e127c22b83c9084e1adc35d874913ee4efc17283fa8e9318cc0cc81910c5a180c14f8a868d770b8435584590cad180e14f86031aba)))) (q (q (q (ReplayFast.packedGroup 6 0x232433488cc910f198c33288c6910b075417846b7844a1ada441c30106064c4243fc56923f120fe8e892310e291ade11486b6900f0bf418083a28d8f043c36346b78d6e20fa3f5c48718091ade1e58883111215a43f583d7015e0bf417f91410d6e224432e8c0f100e035491386ad10fe1e9494b85908d6f45043f58c0f11120f2c44183d7015e221435b8886900f071c40346b78046007401080170d6e123c17e83031cce39ec2048e7e910b305444281cf01aa42143ba846d2209305618083030bf6118424488809823122c60243cb8afe0bfc18080c50795303e3f5880700d220fa602c15924bd300e2b983c28307054c0898182972f0b3c0d34a83834e2a0c5cb4aa588fe2a92600c2a1053a281222ec65708ba28a25fcc1c508e2458a5f8cf25081a41125f5c097073d2f8614c8ae897bb2cc45edcb1f05862dba5ecd32f1326043c4e84b5196a20f545b24bd38b4a10121c9c0bf07252e6e5b5829915ed2dd61688bf096e719cc9824b7189f209942e04b4f80620c1a5a6c16d00052c1e019830695db0bfc196813308660ff42734abb8ce2123c2614ab39fe209947844aa7842a467a550c2a725ee084a1c9c3930db5132e018808f01421a7c353909b0e3e08442658306953f0f545124a11829a2842548c1c508e212e2543c495075929f60e7934094cb176c99c4a5388a603fa51cd0e522351c8e1938cf08d9f098485a43ef809213fc17d802909d6078c047854b0efe1b3c391868b07de4aca514c5a90809287e2d28a1588a61012509c2c1237128460e2847128362dc422741a794ca2a0c5478a7c81cf069c508910d01cd069e7008a13034e099470041a79a1e35cc675816d034e06bc0bf824b05c60b94170826b130a29dc14d93dc942337ec7008a1114274bc46aa4a1199d600c469f8e01142235cc0b690fb1a1d28469508d72941313d412a81ea940f1c4439d83d70ad202bc8fa83a893d712b4910442d8b56094a0c7c21f03fd053e216833c81af00d40a740d181a2063c06b49dd85ba04a43644977942e4cdc508497383560aea4afd17d08321d463a8877091f3175413b48c189722dc422848bf8c024da244ec3272725202e2b5866900f20f7c992445588aa0ffa3a6c74d0d5e0a84576474d852a0a645a5474981fe4a0235bc881004919564058024847b03b411e46439f9a3f241a38fc68c6f13bc27690708c67390c5a58527169118b601891028c330a748f0459d94820a6c617453985362912176c4dd09ae14ea175cfd31fbe0ec47ec42e789ba135c29c42d79b1a08ee8cf922e8433090c138421789e6142c1ab853e81d748dc0bf40e78c3235341738cb504960b8c16b82e505c209ac671862d1aca367469a8bcd04ae4ad417582ed0432085c37286f9047208ec07580e70b3a166c85b42e785ce18646a6862da5b23592173c2e305ca0b9c1708b7316ea0a0c567462b805e05b40524619a5e23692301cf2b2026103482d44c58392073447443fb87f61b0c6fc8ddb1c1235e46a28cef02da152c0178d2f098348a495b43fb9c1233bc3018d9907f600c4881871f0d4e13043018d9907f600c4881871b0f2a13bc2628d448c0737d41b084fc87f70cfc1fd84fd1b3114860f1808f0cf913f601f93fc87cf00641f344c58192376c25484af1c120eb485c90e907ae3162260d2c91a89127e1ef8b4e88af49143b643fb895e376c44e8341069e37e46d9912919a50efe1b0915a8667197c30c430fa33e0314a0941b988da36b45b887b6833b05640eb84870305066623987b6832311d492641898c5618a41f5841f089e020e3b08758804f129c01380830946321c51082a11699009e19981890106129c25283bf09061aac01384391836320414f8a1e804f06241df84830d56020c01384a7093e115c0c889f918420664544810905320a345cd8bd10bb642d499f826319fa4eb433881b88333129c0418189077e120c355819118060ccc22b80270926383c0ac85a30c7611942dc842309ee13c427e419183120efc24180270322124c2d185b909ee0eb20c8c189077e120c35580830c66129c0cc81910c5a0c3c1fd8ab3033a289a1fdc189077e120c04184a707f60a7c4c743fb83121aac0418633094e06640c8862d033a28a4167847f1aed06760ce83fa861f06241998457093e19c41df8bcb03420c3c21281b9a41606e222bc441066510ae2858334877f0efc0c486ab0106129c5088c0d053e31721dfc189094e020c24383bf131e2acc1508a54877f062424283bf0a410fee648829f18450efe36b81888667062401383bf09820ccc241842a86670fec27b84c503423484199442b8312130422b83fb21f2020c31984a703320644316842a877f0efc260c4a70106128c0c490f9183a288414f8c86877f062487c80830c66129c0cc81910c5a0fec2608521075a0efa290c189010618cc2538199032218b424183be8983062422b8083094e13042418a9e8983020c253818908ae0eb454f4457890e25ea215c3bf153d0fee338848509850efe6068c5f033a2842199c4650c76130a187c48502350626041818882c3058492541898942129c6458d471445020e19983bf0e92020c2158e5d061e062425083fb070630da1fdc333077e1d24187808308563974250802709ee0e9c61b43bf8666020c31e842b26ca3974187818907f618fc25091e90982) (ReplayFast.packedGroup 6 0x8c17e801706060464447438181460e042f588a68703028c1c0847f114d0e0605188a505fe0c0c453865b0592185c3dd87c521ce1c4c6f986b711022194115822d0fde228c4258823190239cc46480a3114a229c44d865b094a4e02051c8a50702028c1158e2a81470e04051888308d60c0c6e38485054a08ac42a438181460c0c6e38c6507022072227d2df00ed0e0601080a318ca005c62681ad028e121416d88a50046007445087ef0cca07148ab88230ef60e0432a84a105fe0c0c86788cc87030bfc18083d5078a2262179c5cb03234dbc3db40a38146064417986ab11022294011801d0042005c14f865485e7028c249819105e62294235844f114620746118899045221942b680b3112605442fa84a305b6008c00e8021002e0bfc181866703860b041c0889b250221cc8ae86548703199c3db83810ed1113e05181910926207405182f3114a113c35b866308d606440a885f509460b6c011801d0042005c17f83010606320443285f30e121edc44d92811c0619544398899037e4be22f9c66305fe0c0c64087870b961734464889a889f0b0423580a30322008c00e8021002e46e438886c522d6042432a42f38146227c0c8c2fd0602123c1d140a3814606444528893053a213a0c8c191014630f444988a505fe0c0c0c6889b25020a1c4394191987a2282051c8a5110e259c0c888c71186063445c80a305fe0c041818e03116215b44378c190d6e20448b7882481470bfc181818d11724a0443d85cd05b6028c60c88248323259c443860b05b6229417981910fae22f464b84a1089e22ac1e58c5f10d61fd42b581cf07be01e4405876f23f2147429187830bde17cc85e444f8942325c16d82ff060615a41e9844f0f0617942f785f30faa20840e2814b22ae1dec8b686b710d602cc40690cf13ba21da3eac3d30ad21f5c30587d527561dd43d081d105e647e42c8851d19291f5624a85cf1101113e3b79157183220820c8c88705b6229417f8303094617d42278c0f10da1e1c38487d510f24a0445b83eb03211f56452828d101d06460c887ed100d113e44388a5089e1f5462f87dd0ad215ac433818d0d6e0a1c43a47dd910e113c3ea87dd07a617d425182db114a063423684b30ede1e0c2e688890a5221323eecc5f05b622940c688750b9a028c60c881e8fab17d425182db114a0bfc1808303031a1fcc3f285cd0faa1e0c3b787dd07a6380c3f847d58ad215ac3f883cb0fbd113e0a885f505b6073c1ef8d07114a01e43b7875f07be073c251860b08da230422783f110c61f5465085cd0f0615a42b588a9079621a2650c0790eea1e843b783df05e632843c1858f264e17242a48c958a4642f2431c0790ef61dbc0e782ff0606325465087830b8a10dc09186c9015a02bc4314ca18ad215ac431c8750796218a64ac0790ede17343c185690ad6325464ec2870d6d325617f83010606380c4334967910e0b6c45282ff0606325445088a31902227c3f7818d094211b42fa910512ce226a64acc5f192a226264bc2ff0606172c2e68876992b129c44382db114a0bfc18188a11146320444f818d08da0f4c2fa889b2522259e940876f12ce21ca452cc3d11490fde18d83f7218d21fe1e9887e98cf0bfc18185cb18cd0a5614a8c9185421aba647c1cf230d147e2b5851e991b14ac1ec90d0991719dc6854c0f85fe0c0c2e585cd181d22d625284a311693226164916890eb0bfc1818875250222a23f2c2ff06061f92633c5cd18cd218e17f830310c64a044344c6f83420af2426c2ff060621349408832972f18ec86c4877916a4a0443b48ada7521dc2076c59f01d9225e335859090db15a42b588ad079621b2411c0af015a31ba3f6c823092a228237bd2b927ed05de0e1814d02ed180e2f486610c2d08c6118935a89c31c04735423f8362195a078d08d03e1028618182fd01424034180900309b6005c0f5825501e209847e58f970b3e03b47ba40f185fa4054050c301014240fc87d87ec81db03b4153823f0dee443a050c2fd06060284277906d21f6180a050c89709c20074078809100620c1c38f86a7014203248a04a8386820ec45a78729260d25ce0ab82b6912f0c0c44b8ee51dd643ec2068ea0912f0bf47644895a6ae0d041a69024912708b44404845972e2a0a404c12d07be48323f6c301060640e42068f1889c30bf417f896b09c11b7e120827304e219144b944e1a76a21143f6880909c23a3427682051c6645cc10a8e1f1d1e390401886df1b6d13861808e7705fe39c49da84db09c214f461188931cf920269da87ed108a322417e83010412080c7c3903b20d23d749d9876d22e61c5c10a90fc8fdb4ed417e8e69108a136c17e84e1101201a43f688970a7e4044294822f1129322626d84e125ce1fb40348808990f13bc3b64c818ad615a4637c865079622620f8c50503e131b680a8f2d081a4172634c6450c41319e43e928111753196244888298bf0bfc1809392989b0c041818dcc989302b4069c1cf01a530f617e8301074d30de0e7926f097130a67bd840d1df930960e783df2331220617e8301074e2202611c2ff0602300a35bc2270d6d1216242888298330bf418084950755305633180af07ae15a4294918e981f21e494088b6919b226c4ee88c9a50221ca3f2c7e525021fca448c1a121b11f7689b87dc91134c942594887910e)) (q (ReplayFast.packedGroup 6 0x37ba3e4c58b217112b600783f3035212b4257833f06824c6c1fdd13b1b610fce89d8dd683c331744b283d518e9003e0078c7f269206a2007c00f1c09012e0578878801f31fc45183fb263e06a49549343007213dc84a8317255a0cfc6fc83f3154607846768007005e1f246d88dff1b8a375c025854909d602441d8800e8f9306a40308deb1b82374c6f78c4307624d1c39246c3819a1f22324c14d17f112ae1b5850b0a7506ee26c853a83630f5459341a999b244ec0d4931f1bd206c487d88a8836306dc25684ab139a0fac4e541a984ca44ec4548d1319a235d40d481bb036205fc67680dd1bae05b44594641853a2b22254c1a9036205fc45183fb0c92190425484ab19bd193e8eb82578452454a126c4df0b7d06de12690fb036e096412b8cfe836f09540db84f503d60054126864903620af499e90fb1a96097467d424d836e09548b38d1f04ba36020dbc3f30d8609746c086c304b2097412a81ed1a96193c0db82770c9206c42d382bd049922ce06688d081e31c5c14680f09163142c19e48ab8a4e14ac52f48a999a2050c68948a586d6456a451c8a3114a12a42558301115211b42398ac4915312ac2548301157e11e455c48a7808a113a452c46b2665228623c8978913f227c4508c6a914711ac99a48a188e631da44fc47908da31c244dc47f0c2d1f0691e8987058626221e5c7c30e121f043ad81dc80470f2c9be82750c76008a44cd19f1b19187e2fd861e912f1a7c95b48938cd21642448c0ad10f11d2e3a590c4911f19e48e1488980b63612303c6692375058e0b1860726e90aee0b18607252a100c15d488790aa0602441c0c3004922060e7926090fb1694936913090f705340e288c090f30f7c0e7918890ef0f5c8f148758bf61882439c5e908de1e0c3b7801c883b00f495540d78a1e500a041c41d0106112a00bc01701ad17fe00b85fe90e3005c63e4161802e0582075c01701d521be00b923690db005c9f8486b802e47aa346c0170d1921a600b920e90cf005c69b4865802e36a2431c0172525218600b92848afb005c2be4855802e4692427c01722b1213600b90dc9097005c8404845802e420a012c0170049139e00b84e690730e0c05d4833869a2d3a3ebc47d264d08fe3eb83a6835f06bc11f482d887e0dba050c1c50141209e2b58896904b13bc541482385d22112410c66d2755053e289814e88ab16b422a481f8bf64d62262c1d1098908660988218872715dc1c94027804e342240ec0271b15206e0138cc8902b009c6ee4811804e3762407c02719cd20360138dde900f009c6de47fb804e37423fac0271bc51fce0138daa8fe3009c6ea40bd802e02f23f7c2dd22b91fb60e291628fd706fc8bc47e5837e46f23efc3db21851f7615f8a8e82a7054c9ce47d7875a122c1cf40bb81761b6a3eac67124251f160138d388e2b009c6a846e388e21c52158c5fb0b9d0836157820d05611ade0138d6c8ccf056424592988cab00c495b45f383aa48d2136c4830d550836106826c8af319bc2cb456d88fa46ba272c483073d136e0d98222890b09cc138863d0045107e2bc82228797191431e889105750e062bf9382860700b43e7430188ea11fc23d8ca485ff0b245cf42fd9d7e3f840b78f068463473c0bf40a188f61b8a011c1a321b100868f68502803b197c8be4017914a005c14f86b7002e0284452828d05420a6441991730461005e011801d0042005c61e8654846320e436f882c83bb0fac0c9c41f032646320c8d32900e5062633284b2814717f47e740a1914a064432d85eb09ca136c05185b905b60bfc18180a103121fac0ee889f094608c4940889b0b96417c1f5819920ba1d8c38484bd0f5e17cc3c385e31146158c28d85968463077445288730046007401080170461077605081dd031306243fd88a50542206a050c8a5187a0284011801d0042005c17f8303250221cc118c28d0ca9028621f80a08323062405188a505fe0c0c4138191250222ec45381dd1196063460888c48323028c45380a30312209c0c888cb03bb12444034191814621f40c488270322229463382db05fe0c0425086650462231423681dd0ede1e0c2b182fd078622ca17ec56d193a21c2118c0a30312209c602848b114d077625b81cb1029064618083030bca17d498688c48313121405181dd0d6e21c444088a50312232c0e286650f8a45f43b7877b0e2606442f28301060617d44628469035a068487382fd0552436483c921d1165077645280a3090a0a744304191838a19942508c6705b61e0c0c888710d6e0b0417741918ada15ac4598c23119d062645280a3070212143e2814b02ce0a94011802105fe0c0c25483cb0322198c33388cf0d6e2204611880703ba120c0b288c50faa0b8400e80210312048c11843cb86020c0c2f285f5118a120c2304191914a0b6c0518381090a1f1463382ff06020c0c3eb88b30796308c6998871119e380c45a88c50ad6064445d47d7914a028c1c084850f8a319c3eb88cf100e120c46287dd045221c23eec4a702960b6c17f83030ada02cc3e587870e121edc45d928110fa20540df89dc8faf129c45282db01460e0424287c518ce0bfc18185690f0e1c244038483118a1edc3eac8bb250221f414688148f8b0c04181846b08ea11ec46288cb24be11840d0863b098d121616482fd82ce139426d80a30b72) (ReplayFast.packedGroup 6 0x31b2640cc8117ad355621f8d51a16a294c940459da79e18642ce4d4d947a0a245f14d4b83761bea62cc5d90bb6310c1c2833c8a7314e4618496192c231641eb8c7296a33c7476d816d1fbd139627283ac8377137c0dd4b0588124172560c9a7160a0a145934ab185862c6a489c99f058626ca455c8ab158e14b452e48ff956223fc1ea8ac0893f244c5a8891310ee127a6a4c8670791351e5a4891107be2d1a61dcb35187614a461c4ccb8062332a6a2ccd127b5350e295852716613506884824a9a7f0a7c4d34d3d988621aa44cd0af01fe226269cc015227932ae12082b89137068c0bf4531869a14c23e4c4eb0f911b0e1a786c290f711c443d460185a2226a1e5c4730795112601d8448849318041244c138cc632aa409c1c51025053e1eb91ac80b7016c0a7424b83da092a37bc1c10ded115e01684568d8f0b44363409383c6024a5cdc66323351ba614a8b9a85f30be43744c0d858e47924a2c945181a304a5cecb9d168d34de150894a89cb13941d3472b8e560e9a697c84b04e933166628d2e98ff102c63f900e9a6b0a7c5274397872e0e6426e801903fd34c614e829b144d3316662829b054230b2697cb2d16ce0a7c4d644338b5210ca07dc0fb0351092612482b8996b29445a182cf16452e46546828b14ed2bf665a8b90850f2c4457e8287163d2f5e5eb8a04990332044d94cb5a7120b3c1608b20972329849f68a4e848f091c15b48758c4a21d424c4b7595ea2da41688a5a85ff0bfc5c847dd8fba2dd2427c84f19692aae23c847b155534a632f88ad0971347e73f81431e3d27ae4f581b69a3b19bc3114d198a6e139a68bc6d321a5344e2fd81b69a23044c08a80249a1f074c06e4d09a39e4a62683d2dd217134066808e5f04063d1a680c209040a38ba19cc1ed03fa092e125833894cb4ab41d6433b81ae0cea44cc89914c9334666889f5053a283a4bcc1ff003225e267fcb43167a11f45284cfd83b6037267dc185030e00d44374c3f865a0cbc61f4cf7835602644254cf3a5962ca2677c40318d929d60598a7497af2ccc1448bd699db26b4596828516112a8e1fd8aa283df07bc8c84ceb88f611e45304ce993660a7c5994ce780320cf2671c6d30b7122569ab88951ffa0d1c80849c5852a27141478297140527164e286ae8e8700e43a145d78bae1462635c5d718d52716150829d13892afe2368abe99bf2ccc5b7829f1365336e31e931299b309542de4cd7934e2d4c14f8b2699ab135426f85b88e570e7c22d83ac87cb0ec41f2872b2585334e150829b15193346150829b1811333e9178440999b0b942738c43095e4dda664c3b1260e1cac1f24cc5a6aa27fa660c99b13420a4c4d84cbf95f626cc14c8b6e932f1f044cb4cbb85420a344844cb9988609d265bcc4304f12e361468299171932d62a984e695db36bc57685ae996718ac86b4cb1963617ac5b44cab8cca196c6554c7d8a16504211ec2e3036e08f463e41b58ca206d421a4ca58c8a154c6214ca18b5244aa1c3c3870db50cee003833a993b22ec0fd4c97988606da0d8c1b1121932061428b0e98ff103c4514c7d8c02139a4f5c9eb0bae139a638c9cf051a2e32635c32d0a3130361ea8c0c98cf0d441a59000914311b44504c658396237262fced11d960d147114c4d881a3b9a621c5d90baa139a61fc5ff08cf05842334c3d884e45d24edc5cd13b5308e2a881b68c87190c9f08fe306863f4260ccc191cbe308c72c4c1998323f541a48fe298333064611c34706a6395260cc34b1fa130460898862981f19bc3468620980b050c7844bf98c8a19342a94b9f840221bc42581a8954704ec0d44a8f89fe28a2541c6d309cd28a627690ee8a6313b42988b4e939b03cc01249cb9396235c08788d09397042408688f2930f447c96449798bfe117a230c5ff08c125c63089056849f09541274521a592148434f496794f6099a002c0052541117e2a8839e835f117c0d740eda0823eb47be8fdf01da40c24a8cf551e8a18447a848cf8bfe119a203c863004a101c466c161071602620afc15f1197056c012413182620402464c86301b9231e98c80fe918b03347f348c390e24d72011c2410045230623f9120917b02f411148bb80b201540d44577835a43ac83d8577079122e61e988e8916b0124104834b116922de12a910c813f027c08848b5828600ac03b48b3a45e100a454c01f0239228e7978f2708123c4a444c1d522ed11961cd83990aa21192003c0071111221e003918a81af001c06b4855800e221a22ec00708b91ec60038a28885b001c216473d800e4f0a2d4c0070b511b4e003940a8caf001c852462b800e25422d5c007221512be00385aa895b001c93d40f9800e03e2254c00710a90fee00390e287e7001c3d84339800e44d211ec007219106f600386d2836f001c32b41a9800e06f2007c00711120ce2003c4af035212b439e800722520fec0d484ad0e7a001c8d3800f036e33ec1308d1e836f003c0d484ad0e7a001c8d3913b04be3562007c4a9001e1cf4018862b07e60d0488187170dea12b400381a9036e08f41349139227609ac69444a9987e12a499089708c573334315437d899e0df2315cd19095b003c206800f006612b445191030e3e1a9c4548d4919e6023c3158d809153003c01984ad1146440c38f86a7263e34f4674808f0c5635c2451ce17263e))) (q (q (ReplayFast.packedGroup 6 0x3b2a5c8c2b715f929e623f8a5a85072e4414e828314f12aae6f98b26954b2aac5528c7699cf19942f14a779e1e09647c9484d806600b4712400f909a1882003c0070352003c05f8024825f04bc59448c5851229da19ecb4b1b32269202dc33d067e231402d86752126358c19a8ce6867b231402d86750b2e15c466d9093067a364e1168d44867b231402d837108720db419e8011003221ac673c22d0ef10e4e1c98ce69b1f09146c548c5845a4f9c116877900b619d42c9922f045e2f8410c82e519422be49d88d37118933266648d92918b2f843bc82191b1e079c08c8dc1278e364c57e88c51d791176212845c9b834f1c1018ec0915b197c456801c979b370414d8289179937064f3828313a936f674c82051c712f6e09b8bda9ae301ac4d04bdb81864e8a02dc22d1ae2016a489d0cd12260a7c5ed4db9a17236ae859830690d319bc4344cf7836633da6a1ca5f051a292a257c4af0da6099a3a6c74d1a86272414b8a1a9b3f09846cf4d9b8cca34aa6c7c7790dbe2f826b8c7791ab748bc21f423d847a191493c4ca5838223a23a4c1cf038a234213fc7ab0bc509f613f827d0e91016e02d8ca49a7f08a48cf4ca586e208b455dcd9b1a8927ce02d8370914b21347e748a1922626822d4c22903fd016e02d8675045208b48c285a90116228401e81190036475c10c8778914308a4116805b0ef219d48c285a90116429c0d188a50a6e2282452c8a504be09c2452d19f114910ce63e84e710e210ca2d4c05b0cea429c0d281a3230a130c2c9822d045208bc2d484f3042e0f245f08779269e27cc28681ff00221c8418b8abb1aea099c1208ca51b262bf47618fdf019a396a652ccc9194a334c0348daa994b307c3e082ea93e71de4279827727ce0e8465245a9845a08a42d4919f06d627ca2d4c22d00b608a43bc82d70cea429c0d1827119de016c1168be10ef219d485381a3269e1bec55d93e687ff16a41ff4d378da61bea664ccc9053634da664c8dd053a23b260fcd3113f1303e56482a10f8109fe13f874895cb017443549f392d6351202dc9f300b613f24f9c05b045a22866a2896b0a1648e2215d3f50855154687d8c0e83630fac7ee405b8a6a14dc2c98595045a08a4117805b198a1de466685511142307c9f38385071206c4823846d13562d8414f8b2a8363364c0d883d51a7e2d4a450c22d1142265e1d093e6914311ac11485950b2614d429b822d0ef2333427182e506ae33242c983c3045a14d429b8595045e06c48a7884f132e1a3466f891305860a7c58f45518b2a164c29a853713e6307c114822f045a1de466682e5176e154466293e7070a0e243118ce31d2241341018ae51142356c8324ae587aa01a46988ae49ab73d6c7c28feb1dd209bc88c82a71f71307e11683a927cd27ce02d8c1f045208b43bc85950b2614d429b8ccd09c60b944f98cc9909e1a34671904c93e7164c02d8357078608b4662822f13e60f546988c2105422b924f9c05b045a08a43bc85950b2614d429b8ccd09c60b941ab833f0b06213c3468ce313e640f47c483e5204d27ce814903f07ca3324757405b845a4f9c114836b233e14d429b85930b2a08b43bc8be105ca0b5c66683a7176e0e1402d8271048209842248cee932f0b8c11e8645109e12bc15c47c18f82265c50282c113e52b265648d709903006c6c74bd797ae356c64049d98516276205cc1db01710cd6a0983348aeb19d42ba4db38cee424a6d8c4f71a4136be1408aea9b5b0cbc02f4813a3ce204a6d5c1091c5136a61e480c323ad369e31584e69b4b13cc8a94337988609da19ad22f066a0cdc28982769b3f09cc02d82709b2f15fc6cb4d9d81c608e26cdd38f1b363a341a68e689b370d4c1a790109b330a345814d97818a088a6c9c8d3123a0a7c4864bdf85122f7a2eec1b701ae17726c7c01902ca22ea39fc0110e7d362e62182729b0f4ddc3754a0f941a14a45074d858956150260ac0f704a5277e8cf836a933b01a40e38c148ac30a2c4ef427f84fe26c4140899c84ff0a6413f4431a15e170c21784310a2a15826c1c2d703f6467c0fe8137282136062b591f89aff03dc128427d852a0a5c13e4d7d90ce0f0a6bccb6707be247255fc30108f22afa6b8cd7117de0b246184d77875a0e9c22c845e980f30242948c069aeb2aec37d4d739fde3fb42c58fde95cb2b944ff486990d2165a6b8cac9151933b6194838509cd2b9646e83d513f1226e0d5889a953f22e41ef8a9e958333b48ea83d31581270e3268ca48e931abc4e186af15ca0a344cd40fb8e9210fa07bc0f701f53596857835d25012f9e1448be698d731ac4264c7f8ae21462451d01718fe228a6a1c74d1349270e15089c29a27350c6b24c3b8d5e30ec5758529174930ee29693fa8c6718cc61d439d976e0e7213ec27d13c509fe14a827f1619308e3398d12976f153c6114af7920e2bdc1ef8af492c32edc4b04d6d8742423a692c86719e110062298400930f152c4c34bb7a1d2258c1ea8c5a976b2d145a483d7122124b65db8bb5125a0f4c4994cc183a645da05dd31b1a4a15ec05d4be1938a33045f08d67853e4dea5f0cbe1166122e647588b911c5270e14589c2975f2ebc49583df1759350e2968d43185d35966a18b2e836b06d44f54c9785ca325a6aecfe11dba05b478f4d5b85360a0c4f24d599dd205b47944d57a256) (ReplayFast.packedGroup 6 0x43cc11491d71162016c10b8c6491630d7c6324551a3421544007ccf5001e08bc438400f8cde14348d584f5001d21c6044805a8f0b01ac488424d849a13e45414655a45219523acd2b724524bd237dd12b160917fe01b921488b7162c1a68daa880f101c22d4507829a4672254c22f0111116e21c83271cba23ec1e441978b9617a41f592870eb21d6c3b08785032e4632217c66907a6468c5cd4407864e18fc326843924b10e961c183a524aa379c18485fe880b10143349314880b2d943318b6685cf22c41b840e781ce0d7c70340e781ce08ac9f3413b845e25dc14d938681ef09cc2d384e681cf08bc55192ad074e30e407b82e7080a08bc0dd807f00fa0bb41cf801f080e039c06d80d917d606a409d8a65095210bc22d84f10c3618749b68c9688b74ab4636442f987203dc1738405045e06ec03f807d05da0e7c00f840709524ab437d8c6c85cf08bc1734405987203dc11781bb05da0e7c00f8405085d084e2a58212885f08bc176842f09ea21c207bc22b01ce036c53292ad187212a42418489074e116c1fd83890716036c06c822f044e469c01b84f5004a03dc1338507173112a625480e7045e2a8a254c22f09522a8e1b3854085cf45c4173839e8953036c11391db01b206f4646803518724ab411784f504be0e9c6f88d8b0952006404b88cd154621c421781bb228512a639584a89be308bc173838d00fa0092646c03522c130e606c93eb0791209e0e581450d721dcc8be801d0cd22db2270c4e11be51e9e3d38826916722cc4634c33892a061a4a7cc39129e0f5c61945058a0a3d348124c67835a37c24a0c94118ce3232097c12f15fd38a62228e8c9c3f074c0c28113022a218a6ffcdff1c923ebc1a88f949ab3387c9418d589c3f3c24761816f1fd53826338800e8463074c118450f8a1e436a54ec43f272e1112282c4ff0a0a3d72431c86311512a16455810f18750afe54e8a8505960afa6a1ce0918592a6e6a18a5e953302441bf48ab9156294454d85291531385e23a8ca69c2b01740124e13a6322dcc24d4e0f9d0608248294e0d89ee3392704cc2107a630ba703c22f0a8138168488db69b83370474982031ec5093626a824c872b0e5424c4e018ca210da5f4c637203213ac80d4a8597d22a126fed0971bf937fe6ff8e4f069a391a6ffc353069e3e62627cb3d189e31426e9c4ef1ba537f612484e6980f344c6034c4f8a5a14a46274bad87b24122325c64b0c4113162628bac9be306cc08088829207240c98b89ac994b06fc65249dfa3b6277a6e4c68d2781276e2e589da9aa73b84791816d1fc933ae7478f5f040e41a2632c95521512ece1938d7c975b073c63245ad9aa626220dac6510b5a06d253ccceb14f22da2309c65b0c2507e60fc886091970adc97e88ca823b04749558df0957f2eb423c8bb2916322c41b548f58f8201a447a430186022afa4bac975169d32366e4906e86530ca46a44c2386da467c02d4bc192aa2e9249bcbc1178e11cc5de457b8cd23232061c0c3126d0cc62bd833094ff12c453f42e185c2308a1fbc2fb07ed0836317820c901319a44044dfb8cb6178a576c4d915d937e60e091de90e7128c4394ac5869e4e1255fcabf1589350e5b0847116cd15f647f838689b7091462182770afa136a47fc32b178523f66a189808baf23fc47e83df11fe175c47e4df7811e4adc88b82109beb21bc0c24d5d864e0db217ec2fd1ab937c607784369bdf42d421f4ded8922061a6f5ccf704e937a65b38b09051a26b23a4c1cb0e91371626f85d526ed194631e865092eb00c44ba494d93322b8414f8ad0895712ac1b849419b8a3a5232bc03b0cad240e98b874891eb253447a89410582240a6f3c3290af60f0a5d2c155013124a649a89291749208e1e3919f1045376643386da85fb376417e4de39232245c0c6890a9bbf3c94822840b20a1377623c895e9bb7005493145ad8b5a10ba5e1c883079124d66ed893507b62f0a6edc3dd07b224ca6ccc1611b310e1e0128883070d23ee0d290a685ff32040ff40c791f60bfc1a6834f1d31015e02b80c69bb305c40b98e9e94df18c48cc48f394da23cc1ef8a6e9baf07540754dd596de2d9c23e8a5e97eb004c0f54ba983ae12448914b998cf6338a5c9c8a90e7d2a765c98b99058229a2411c3c50786030c9e447dd97521f749cf8a9c8fbb0b441628bf485ff39b41a99018834f0bfc0d388230fb90bfe41182ff034d35be4878b3f07be2cf2511c3db07b2246a45cc8b914460f5c51d4c1387760db253fcc130cbe19a465745818b0206da441c0bf11050afe15f8a7e974735bc8398c3891f7415480583511d09175e1e988fa86630cc42eb4ad78ad615a456b492992520f7c5d148a982fa05ec0d4486d802622a22c0c24b0b0103760e9886d01b9374e04784569ba3280c52282cf132937360b68eec98d7191c6354d419a8207fa45ec8bd046537268319018960b2c148334dc59d1239b2582cb0520292f06236847917812ac65b48ab1165934ee98c80ff05720adc2d6926c99c314a48684ac5958a11cc55c49eb81fe4c6440048fd91fe23f41eb8aae8ca31914326865113d5231e4638ce097c72f8c5c28d3b1ce532ae14e89948c0b18146554d319a62307e61082a1183d36ae6d5855a9b8746548159001069640626e0c205041238d26ccc5ff08d131de7528c4d989a)) (q (ReplayFast.packedGroup 6 0x6a49cd884a81f32f843bc92c5072209041558025037a03e40ad813085572f849cd877883e32f843bc807d00fe0864012939b03e20aac1c8c39105360a845f7439193e20a744f342ab83e21de41ca922f045e167407382db0556198c29482a1053a300440a89fb0bd6172c9a6829d054215a42b58d311b2e26e2155c1f1072a14e4113877917c201fc10c807d004a4e6c1ca922f01b609141c882ab159203ac89993e7063701f406d8cfb184e039c3338491185610fc1f58b9d20b10aae117859d07222ddc2b58779245e309c2528a03025617ac32e82db03e22f8403f821900fa00949cd80db01b21ddc3b786bf0f3e4f9c3bf82730b8a18f432687cb0f0e0e1c37987031a620c6c53a80b3243a0aac102819f0b2206fc6a191c115191dfe501877f151a1124075477f82961f9218dc5eb045e167432e80db01b20c6a3bbc22f0b3a15ac3bc922f184e129432e8be10432009437f89570b8a09cc11a90cb1856185646693e6863739ac86582af151a30ac0c58ba519f6233418d4391845e167416181f1053601fc3bc8be1043201f401280db01b24f9c1c88a13236a2654662849119f50e469178a310e221c240cc88cd146d07c63bc8be100fe086403e802527360e540f88b6f163e089c598822f0b3a19744d881c905860bbc38586ff0e221ddc3bc922f16b6129406d80d9129a15ac4ab85c504e608d427090cb14be2d845d28cfb0cce0c6e243839108d62ffc66241f180fe1de45f0821900fa00941ca922f045e167406d80d90cc631944d08b29166612942e582272736253458882df0ad617ac4ab87870f761d7494392cb03e2185457e8cfb08d6184a0f8c319107a20ec3bc82690aae15549f38da1164e29d418d81f10daa23343bf83f5165518562f5866312ae1eec30a4c65845e1674331807f0ef22f8410c807d004a0e54917829f135212942e58c3993662f84117859d0ef2036c113939b129a22844cf856b12ae1c2c50991b51302331467d851989224f9a1cacbe10ef20e5427184d91b1d0e565f087a300fe1de410c807d004a039c0f4878d072a310c1c693e685e70b6c179439597c207a4458877904e6098412f86250a323824273838d072914663bc8273245e14641ae874319dd09161228dc4904f08bc4138fe7027704ec7b2482780c2209c09d8ab1a1ea3b8c4ba900a904f08bc450882715612e76117859d20b6162c8204b999a622d4a562c21503fd259e16d847505e717d425182f2928b0f7474046bd825606fc23a850702121af20f0c1e1128a0a745ce478d99ee270c13b46a589ea454a274c54122b6016a22bc0e706be48521a9c593178501d675d8f9306a6394422b80c900ea469c7e18037221a46cc7e28f9b09d200c45cc86a48e330c1c265c0a50e35115e03a83531ca2469c7e1803708ae08148868f431f3650640288215010e3dac19f84ca88af01d41a98e51234e3f0c01b910d23663e6c27480310f1a021c22b80530e324b8c7d3478d80ea44347cd803106a639447e291b309d23e4c19f86a5992e0c1a22bc6830daa01d48868f9b234e3f0c01b808700a2014c7a18fa7068607c46d7911c86a701d46328f6b0052323496486a70e3e36fc7e184f51f8a3dac01492c90d4e1c7c6df8fc30f36023c27784572172160c6d340759d761a947288d5f0f1a0cfc1a98f9b04ce3dac646802925921a8434a807504123eec53d8fc28f1b1e341a9c3531f4e3aec3528e5100523f1427783450eda1c6c6348f928f1b13f47cd43539d761a94728878d1abe30e47a182031c0e3f147d980cd158a243c7cd83531f86259c7dd4e078d4a394461c8f430406357c75d833f1f663dac6f8c0cd22024ca403a4c398d4a394475d8c391f89357e3528e511d763f1402480471f4e3d0c61cd19f042a3ecc9e98f6a8f1b1a94728878d0092011c7d38c471e851e366af86a10d2a032461c8fc30f1a3e6c3528e5104123aec5f580749abf032475d86a51ca200a46af4c3983d208bc06486a51ca23f1475d82671f7629ec7cd84ef1b4e30e422b4da7867e0d1429e850b1f4d357e9648f6a8f1b3f1427786a51ca23aec1048351001343c400484568d4b099c7e28ebb1b4e03243c68fc31f6603646af80db037a00dc7b587c90f321a9408c81670005369e3c68fc31f8a00dc8a480811e86014c1028fa71ed6152c8fb8fb2992f31a438d412181ce0482646c0cd1f6531a60528f6a98cb44347cd4c39811e3daa5f5c33f09f92e6e277834f1b552e6619f8343242a3e9a3c6c0e702423eea052c08f21161a8c0524789811e1e243c7878d21361a94052c7952236029416492f495472a8c16882cf15d12a8e52482cd149d2a0e01980311d49299683e827692ef22c44428be091f746c488348b1910a22c40c388fb04ca189247dc885116312549f34883910646fa325c625115241dc32545f78c7a31a2007c4f50bee226c007888505da454c19b8778909f187430d862b0a7517de87d800f22ce4e8444281130076454c45e80e721f6459c312817d022600ec4644551a342340a1ccc61d0c361b4c6d3400fa342340c2a891a1001e1a347e785370a6a0e6427385f70b4e45848d98011113632e4100805a873322c433791a1001e1a3429b853521aa08bc27188fb109e0f9c1cc48fba342003c346866f09c622c429b853521aa016c1148397109d22c62a891a1001e) (ReplayFast.packedGroup 6 0x3c0c3b68e250412189c19f8f0906aa3c14024907f0f1e1a6c0208e9c8edb189c1a78f0306c63c22313c34f09fa3c0a1a7cf0d069e3c2c78386271d390d3e1a78e2502423c22313c62710650d3e1a78f0d09de3a743b6871f0d4e3c1c8808efa932b4b1468b434f869e3c1a191c031064514f6279850b06ae14f24a6c4f30e4110ae2b9842b180523fe01e83ac919b01f49db40f98a0203e22d6c981021e266a1a6c34d26c216b232ac4ef0caa42e2458c4ed247d20ce276883290e7038c08848278c36187412548098a1a361a3dcc42325b51dfe0288c6100fa45423bbd40d00da01bc4704743845e26ba394c717220505c6394817102de3b12394cdcd1fe51c3e27a853a8447088c119417f83aa05fa380c80b13051bb604283688dc7419c205905c8cf73b1c0b68fc88ccf40542079066810b00dc029808500fa020232bc21503f918e6043807d07c1189e38d87950f923bea30ad19f23ae0db22f7c2051e9517962b5821c8bb344341b642e585ca176c1f9450789c62bb20f8c2fb03e10e5623a8506817701f405d424788f20e520c7c055031d056e0ad8246898b12c426245c5838a32921fbc0e701110c7618e83f68b03073c404445d88ba32822a9c4ef1b5514e632f8872895f004447f442b8a1610aa225c5e908de112a243c48b0be5115e247862488433434678874307590f963b790e70ef60b7c364821d024648ca1cbc3850aa50e560e5801c87230b7432d85cd0c710df601e9088869b06fc0e081c311b90d2e03e80868653035485688928637282c46f83df14190bbe5118d6e85c73ccc1778f131e4a13bc171831b1c5a1db438f86a71d4a4404780400986a213b400442ef86520bbc1b08f2c8683064488042ef86520bbc2a0432986520c6c71643299e623a9478083291e2a1b447964329841201241a58df11e490c8e2778d0685df3c04799854b063638b41778f13005a160c5cd8f2485df3c0479282ef063638b41918ef9008e3a945f58df086470bbc18d8e2d1a7e3c5402483491be23a92177c31b1c5a160c68d83231e62164c2ca8f2504063be427a850d1d4a03341778f13221a08a469f8267095e1bac7808f1504de139c1a483e5176e3c6a177cf251e66160c27782e305dd0c8e18d82091c590b8e1a7834d1c5a0b8c798431b85c63cc4799831b0b163c9218dc2e31e623ccc275831b067e0bbc78983631e590c6e1718f311e6613ac19182ef06350c8e01b808700a63c541718f3106860c6e27e8f1285df3c045418db885c74ab47898f3309de3c9401b84571e2a0d047528a831e1e1c647804181835a06940c042aba13e19fc02483b106fa0c8a11bc8451c01081e8eb805a83e3079496a41c9826a09c20dec729190d036e06d82b68333454c1768d8a82bf34d452f4147823626cc587828d16dd046e08d8be71489046e150828b13c903e610386271cdd03ae2f78237248d036e17181a1035a055c32b40d984be4d12053cd470afa127a04bc25f221901fe084810d149101f611580db01b201f403f833f258a1de45f081f103da03e415280a7012e051c150811b1a62089c1228b7723b2467c8c885150de22184384808d003e057c613812b037a2a344bb8cfb19aa30c423580eb2256040c0cc831b1a0630ac2438826837b06fc9bc4147814e08bc2ce8097140614a406c81f103da2f843bc8061044e09144dc91d909aa0ca469891910dda1b741054097814e01fc03e80d901b61de4962829d0536025c4ca886f0352212c04c8147088e01fc06d80d900fa029c14e829b012e265411781f101f20a9408d822712ee33ec1cb8d41092219ea08dc0d900fa07c48768c470791025e053829d053601fc03e80d901b64b143bc822f0b3a2f840f880f9023628c4252866b05b6284c388870b0e12025c012884b10c234542e2863d0bb228dc8ec85f50f0615a45139275078e0d741b990a70dc6331204bc22f0b3a01fc03e80d901b607c407c8a130e221c2438582c1014e0a7414d92c50ef22f8408d8a310cd6025c0a3c615146d025e37f84a505b61de42fa90cb046a025c67b813186e61efa04bc779258a06a413a80970b8a208c3c185691a61046e2ed90b50272218411a81a90f72051c4378a3702622652053c07f00fa036406d80f917c208bc2ce8779258a029c4d0811b1352176c85a813910c208d40d487b9028e21bc4d58981026317d41608a130e020aba08dc227014e26c42e584a5045e167433189a100fe01f406c80db03e203e40f68be10ef209144a691d909aa14541948861134e30e48c888b121ce26043858a12814f01fc03e80d901b607c407c82db03da2f84117859d0ef24b140988b310cc6089c122894d23b2467c26a84dd0a2a0ca44308b2701664644376875b02be2ca42e5812b250e29d41f485e50bd617d42c08b33165622c433881610236293c662846b014d057e9a9827a826301fc03e80d901b607c407c82db045e16743bc829f0cd604c40a381ab02c221bc5b08a5f094617d41608a130e1e1c2c3ad86ff055e08d485a827516b617142ec812b0f0647642b48b5324ea0c64210413183920a7c06c80db258a06a4091822f0b3a19ac03f807d01b2036c0f880f903da2f843bc8227048a25348ec84d506522d4c8c886f121ce401c385814b05de297c161897716dd03e607c8131163e2c4414f899e82632f843bc92c502be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42d402f897700b608f40ff8645221209d46f5845920f90c4666d82751bd60c5c83e423d8452016c12586751846110a09acc0119d1017e09a822f00be4ab411e405f8b2608a409a81af0b2a1c9c685877900b60c4429a8ccd00b6085c3a2818720ea41f48bf805f071a34423a2c05b0e67079c398c3170f190c4668587790dbe25dc29f85090c562994884848b062106be117853709e621c209ac5951a1614341148d3f23b604d40d78d450a7e13cc4b541af8b2a04d469f83410b2614dc685822f230a331466481af209a1cbe1ea8d3119ad06be4bb8b38826b16543938d0b0ef2143411481ff026a006c00c8d3f0682063c2c989770e5a14dc1b081af16721de4133826f036e35dc9f341af915206bc90293d48e5b143491c4727845a2f82392c12b25c91c5630d861d036d1aee55486bb13190fb61f6901e8d9b297452a88f114b61b2e0e7887e8d93042408789c68d6f04240868a688d1f01340278b928d132cf48a78b228ce3465c44945ad80322b92232d0eb08c901fe03f85ac8ccf0bd417b8ffc836b138c0da445d8d3e348a0d7c45d17361ec44678425035d11861c484608bbb19c42de45a381fe21f2250c6c10941168621385dc871b0e341d4424b849607fa1c8d08700f1009e013839087cb009c1f24197804e065a268c027216d12fe01389dc897b009c9a644a7804e1fba252c02726e5128e01389568943009c3654481804e1b320cfc027033d1156013868e8817009c36443c3804e1f2a1bec0270f8d0dee013878686f3009c3c1433b8b6a16dc4334321939a34ba0b9c493088905be80a866714463ca208fc4f10da6139a07ec3552405009e07e802721f61fd207ec11f01fa103c40840fd8fe220340b9881506421fcc3fa816f0ff6203c08f84ef0b4a0c1425284a10f72108c07e92d308aa201c1d38c4518c60cfc25e84bf06750c86407811f00620d0c46241738fea05bc3fd880f023e2034277803109e2348430586b702da1d643e2416f881a047e40e8beb023e203c40e802702e60c84407881102de0de43fa84f7228d0de63fa84f7094e128c25284a106f20c2c1bd8aaf15722adc1c18c3f1b690dee40887f509ee115c690840b0ff50de625384a309422a4c54b8d3315290c8668184fd004e129c250832106f22abc0b686b686f30e843fa84f706f20c9c1e18e030b4a219a1bcc027094a12842d04321894612942418321080e2ad40848a2a8643129c2518aad021228820b9c1871a061fd427b84a70946129425084d10742122c248830b1906324c3a388830b5e2eca08fc80f0fea05cc40e8d951036047c3fa826501161fd4706835512f615443a385a316e1047e01487f5007a13dc18b880d100e0de4399872f0d4e1a24132930b023d05ce3f987f5103a45ec190881502e61d1208fc03d0fea128c252837d0e62047c3fd871501be3582190c7f522f64ab440d832102e71c9c392876b0e5a0dec40688070742204435b84a3094205cc30884808643129c2528320918b440c8608744841b15ac05685550aae12846968879220a00a43b790e70dfe441c2f28a39256e011c4ab869f0126083211ec3e1009e048404484f5191616542c98535047a1de447c8779245e34e41f081c9115e11246ab47c18f820a844ec47c197be286a06ec22b27ce1de406e807d01ce08bc2ce8cd10a561f0491788c5198a110c5d648c580fa11049fc47c181ba01f467c40dd845603744e246418f82190446242ab81220aaa60ac6d70465301626f914297ff0b8413d499586b60d841a0836700b519c6337899488af115c5ff848f1b7619c460286230bf209845e581a319721de2603ce17158d301624784570ce22ffc2df901d0da50abe0a582ae8dc71b8c1714bff891e13dc3124107820e01021ced22d203a0f0c170839c97cf00dc4434bd7a58a3052126d2c504990e669628398909f4b144274bb7a58a387a431d2c510c50bfe96282fe97274b145c948a9a58a22a222ed2c508b92e7e9628cb288674b1421943ffa58a0ffa5ced2c51a6d001e96280068bbb4b142ee4b9ba58a32825bbd2c51afd2cfe9628c80873b4b141ce4b3ba58a2eda59cd2c519c50cee962833a96034b1464e48bba58a22ea576d2c5173d221e962888681af4b1406b4855a58a21523d8d2c50f6110b6962842c8e7b4b1439e46d3a58a1b4a315d2c50c5516ae96285aa87f74b141fd43f3a58a0fca0dbd2c5036d06a696281a8844308849ef4a4587be4332451c38309160ea2063c8a324d2031a103d161221a0044103473184c61cc251bcc4f16862cfc9ed8a37121e0bbc0e78aed162611e4522941a95db2bb46278a37121e073c9ed8b4314fe4bfc5a08c4f0ede439c2f5890f039e0bbc59f84a1167634a42c289570b96173459c8b01245e07b4112850315a52cee235846f0be62cea576ca3705de243c9ed8b3f1686313c53f88ab19fe373c3b8879d148a2c4c2f582c90c2d29164218841044a16045694a3784564f6a511c40f05c5279e0e3920085df35bc177891907ba2d9209dc22f027507e628a81f893732f5c1648bcd15f926a669e877892bb096c171478f980e344c591476d8b6a16dc273469b87ba0f3c4ae46278b7a0b8a1a7cced1bb10d062b992751b5101061a78f030c4e0cfc0208f0b255a0d841ab8e251d3a3c1c6028f051df603340148049068101067838f0d069e) (ReplayFast.packedGroup 6 0x2c7c7328b4a82af028c5b3817702ae2f745d48b4a82af028c5b38177169612440518b6701f22dac2a08b41025a25ec7f18745123a34246f680391b22190a096c0f916d6028c5b3812d16820f741e7891d16962d4c8f981772352124431f8420825b2f840968a5f02ee2d2c0518b671362042459880f916d619ac8f98bcb123a06841eb8b531a662d843bc814d08ea4b848a286f6825b03e45b580a316ce075c5a591c3092218fca0281830afa2d4c1eb8865123903e60518b6701f2297c57c8b4a81f3059c5a581630147028c25880f91baa2dbc52f812d163e055c0e18b6b03a608ac48e41d38bd60b24882887f0ee1070e116815781f2028c0bb412d814603e40bb812d15c2028c25880f91baa216442b822b123a206c1168b6a825b03e4051822502ed03e60518a5f0962070c5b580f903a635e40968b3126322a6c8d782cb02ad04b60e9891d01f217f40e18b6b10b2215c1128ae1025a441423585ce83a703e4074c22b01d22f8207cc0a314be11ec58f81c316d6074c48e91050ef61c4c07c8b31058246d207cc0a314be071423d8b1f03862dac0e9891d220a1dd43d090850ede439c3bd84b11af2052c20289b1044a2b84056880b0bca310443c89e7097e13ac07c41d3963e028c52f822b136245bc59841c38146297c4d8822d166245bc1488b1f02af1abc074d3d90ef1028e0b3885910ae070c5b7865f0622028c5b581570456089448e8ae1039e0b7c056856b1696121c5b0846f251a34b443c8f77184a1dbc096802909d60834873875f163e441c2f2815126be023c052804708aa03a434241578622070c5b78b3102ae1abc1668479235d055e0518157123a2cc45b581c316de11e44558ffe82af2cc418881c303a62f843bc89131982055c36f939b11763442188c1c316de12c41ea8d7916d62d2c1168b3108f20c441cb43d5845e2dac1ec83d316822d4c03e8d0c838746845a540a3969612c41168b31014611ac23c83ad0aa22dba051c0a306220e5c5b740a38146070a0b1c16316cd0e5e1cb8af902c50e5e93b8b668623028c5b782e9059a0b3c5ee86af14be0ba4438877881472d9c33682d9045e24740e7831116c223e41ea84b90eea1dec84280a316a602bc5ea897714be053420581411361028e3379093118a19bc849857305822c7c2fe839701450f56337822f123a0f6c1ea8b4116a637242b990931f9e0e5e3158397023d23e68a78b66918b003c52f4311891217ec68e416394be26c408488c50296053458f8b6109061aac3ea83110d5e058c3bc48c594be26c44628b6109061aac59888670faa2dba462c8c516de238622b93b0918b297c4d888e1038708b4598417796de2cc452f8df30e221b144d88b6f1662297c16781c3021211fc1888c8902ee231435748e1829a219a462c779163e058c5b047458a4e1d1436b8d131172032404483dd00d60a145868d6710e2124c5ee8e588e8b0f742938745080a2d9c9448775210a231445c47458e8a10142938b6725121dec38988b9038e344c8db8d6712ee22ae3bc887117b91d16202852716ce4a243bd87130eea42143b986b907ba22e40e3806b1156238468991b70e8a279c0b6819b2775238645c8527080a2d9c9448775210a0f74462c9e7015a089457048b9935e26c429389a291074f34507487d80de23aa433cdf3059e2e9c3f242c387ea285c43382c324fe21f44fb8a1d0d760b3c8a743fb87f618e2161c2c301ba2692161c867143a21f44fb8883059a0b0c4e489e902ae0adc1208bce91070fd440e88e110ce287450c887d13ee285c23c8ffe90fb08ac43e487f8f3a444a43ec9a510ce28741fa8a17103a238450c8225244626ea1fac6d727cd0c761fa831c90e3055c12082b690cf269450d8867053a27da433c9a50dae285c44286bb103a28640ec88e124e208944dd481d845a4f9a09dc13b12c11c9e39380cd224d19860c38660903704b488248158bd612f2408c549060507d626a84dd03ea362a407cbcd050d203629a8d188d37164c08f466185fa1aea301c94f0d36316c1e88962877b19841de8602900f351c3fdc6ab27cd136626f84d903fe32da1acd19f0a220f2201cc359020613f41b1803909f62acc0f5435989f613f41ac8363255a00e47ef8fd31fda3fbc76187fb062e0fb47ec47fb80823b0c0178fed1fde13ac6b98d5909823dba3fac9c31bd51fce6be83c50b4a169c63347f1807218e23f7c5d702121d623efc3851af91f2e34786388f8f187469047c5840a41aa377c42306b64ac400d92ef225512061b08cf52356335422b844486971204377821a80a300dc8a4805106951e1e36b84448f0b49cc62a47838b0201e23bbc25d05c51dae0b6897489972d3c01884ca8c8326e43208afc8eb32a7c45c43bf89e60efa3a3d40d0eee1e144d247458cda1f7a393ce79076239d2379ca7f09751b269cc840304cd1ade51f82a1195917464ed89e30ba228c2194c1cf065115b6167856c8983130485c43c38de60f0a22cd2bd2611112627787188887075492e431184aa16f404582e2847b1adc364898a80bb145c02e8aec810302042248187047a13f4681835515f2122c07d423d8102112444d805f047a336c13b423d8452322c02f822f229234fc6b18c231a890206645805f047a020400c8cdb1a5d08f60f38be08103017c04084fb0621020611780810452)) (q (ReplayFast.packedGroup 6 0xc1496d8bd30f72106c2238257143e089c16b83431e723d0479d854903610d0e2768305044e2c1c38b871b0cfe1e548628f9f1f4a407c7ce42d79f523cfc7d18fc10e960dfa12bc0331f7e3ef479e8fa10686431433f872880171ad40198873037a0444005840d04ae0b5a192d2171d690b5e7258fb709de3eac3618eb484af1a7401986b510e6103c20681110016037c0de807505ae095a189d2171d6d0b5e5e984f91a42122424686ba84af00cc7dc8e4d1f6a4b6c3dc84251f420d1403b84f9040622d479e8fbd04ae20220dec1bd0b4e13e413085be837b00cc35a8111001a1a9c0de92171dd506f601986b502220034353830505ae0c4c01986b50222003420786a70806108c0de92171de906f607f8447060a485c7118c5f1dde294c76b81bd06fd0c4e01986b50222002c00686a7010e0c4c2018423242e0484201841b09de3b44779834309fe4b1c1924313860a0b5e90b8c4c856726246558980827f0fdc1b3813f21f24f9a09fc0e7027e351c16182a10a8504fe0738089067e0484189813f200906b60d681a5110d04fe7ef8edb1efa412c0188448819f11a44d7845b0b3a008c58e84af05ae17ac16d89af07622974051865b0782246c0e38d0b0dae18f41128b6515be091c23c88ad015a1dbc3ba86ff08aa42140918275027e050411a895f019e195415944af876229740a88b5f090e2d221d8c2d7135e0ec436b8b6510262c74011845b961610b614680a2876326bc16b8b2f07622c74433814d26322d7a1d8c2d7135e0ec459742d78b3a26bc5b6842d14ba0f0448d81c70dae2d9423d845b034211a40518405096e0a3458592e1163a0b6c0a5822515be02b43e8812b16b2176c16b922f216a0f948cf856305c203ea234c6e9135d116e1788b6c885b46845a443c1878208ac59743c185d216721d8c14b10cd0d96008801903e621aa1a7c5690cd242ea113c33f1ac60224110c22b0ef208ac6b1834f06ca0cfc8b8822119e2089c8ec84dd09ca4f9a1b2c895067e333a1a7c33f088a22521a3c4f1109e352a16ac2d507b60f7451d42d591d60f6447442cb8906130a078c14b0bd61342053c22b01e202240428051014e0d9404382d5209a3e2c8148cdd20d5029e0788037045634e41f3808500a2029c6c6848510d618f42ea8d0b222a355a053c0f10456022419f8d3907ce0214028808704fa07a405387c105962fa41a382050bde3aac8508f490e323cda1a3cef31f1a3fdc265901885ab1f147b042cb84fa00dc31c936d05da230c0e9823f0d92046463640a784fa07a41158225182a03c469c8089006e021c165936d014e4132165c33f1fe22fa47758f8b09964052078c22b011200dc31c805106c603c4165827d009a013c1158d39087e0b5403a82670d1e44fc32583ad028e1f04581880704d6254216ac8b31d2e18f4322864d21b231bc21642cb844a08ac60a40f18456089460a80511ab5021e1a7907105aa01447b4803720da021c029902d1dea415c1a3820513460b2c171802f09fa081482b83471dea140480d883301e222c21a7c12120d90b5616a833f059641b216ac2e320da0d8c80d83670c6e0cfc7c78ff91dea023c3b542cb8efe3da401a812120e218e43478c991dea081482b850120360eb42988b350b0601f4403429986160b2c62541719de644347788eb10a963b1427d803f04aa09941308ea31d72038c15382991dda05c430882d50e0a1c1c84d86f50f2e2a84266855e85333ac475c82a7062e3b543fa8edf26a21ea437283b10df23b3c11c85c304d63aa2148c34f1a9109e663886ae84971ddc53b41b9967e092a097c299014503a66f99243239902ee117822b0b3a08ac23583d907a602ec24480e91a8a08ac03e91cf045e06e40978a5483731c8c3d18be0825f2c9c4d3916d05222c5457792e1158103a6334822b0ca645f43b9876f0ef61d6c3af8713045604bc07489a11656116c59440e9942603a458c8b1708b6267a097ca4f14b2295c0dc80e9149902ee115846b093602ec09782790706227213ccb5514aa2f14593412f996a1a2205dc6690456194c8be87730ef61d6c389812f070602ea097cb551556295205dc22b02c64e4c41c83190176193432391cf276e11a420183c104f22bf48db812e8437140c920821a89270f7c3f5819b10f1116e1ca862f0e4910860f4915287ab0d541848c7f09cd0e4e2de807482771de404fc07d06e20dbc11780c909f600fc1ea8421245e4434115839304aa0864435884b004a18f4322827106564a2c12f8261046218844e1813b07420e241808f5b1e523ba4745809f1fd504ee09d904c884301f4623836e87ab311c1e7430d80fa0c341e7d3b7066d0e4e26e8392873318f426341d183a2073c4a5409f8052050c0b690bf0d321a5c35886a3013d0e1e205877a869315cc1c342ab86920aaa1cbc3df18910c463318ce0826f04dc6d642cb8ba6141a106c0110b59074e00d84ae83872b1c4808ac3220a1dbc3af8a8123ba2af20cbc473032d06c6276845a830713c41cc4177976e43fa0b1c3831045055e6078afc825b1b5c21f40f9834606cc5bb40a381462d9c36b80a316ce2d2c47080a316ce03e45a5812d02ee4fe42488ba908722f740c38de516b64c740d88b6081f32d2c0518b6702ae03e40b18541168247cc22b80892789058e0518b6702ae124c52f8b310582) (ReplayFast.packedGroup 6 0xbc128812d825a00148868265071904b69568a7b1cfa29ec09682030d4a3d3a096d2ad001e09cc53d8fdf001e4ab4886825f09e614346fe842105a63a12017c251025a00140178347001e09ca017c00503fa003c0b8802f1c1d05c671382091e4100be00281fd001e0ea42a58171042a00bc1528df682e300141418170854b05b41a24283841238720fec2290d4a00141c6412d854a09446818315001e0d1c09681fd03f60064288805509ee0a0a1d4cf7f041238fa1a2ce5904123f8a141c51509be13742dc8977104e0bf41d4839f05c20a0a096d10d04c2467c01f800f0d9e32f427b87f5048a0c5c1e78059276e16e40968344879f09d465c922d25e50c561c683150dd609ca18ac38d062a09ca1c6ce85041241521a3cf531c6208147404315a21a099c12084211fce3a146d282d3845e08b402f88f4854b0014128425b806a18e2128d00b04b63e5413085a709f20c54788867b1d8e00bc7b9900914720a94951825084b70c54788867b1d8e00bc7b98fc92012096c95a82a701c61b9c37286b30df21c1c4398239050a0b4a18ad0fb20150c06113836d121d09264868d711645069e0a79265220903b62ce8cc507b23512053d3c104650016002910d01da097c01f84fb212a01f402883e103921de411680a681db00fc27d92ad212a01f402883e11a720f9c07681a7117a08cc32683650ef1069e66d886b0ef103b627d803f212a01f45c58315000a06b468190f9045a03b40c383a1078a076482640ed89f62e2c01f909500fa443418a800504ce014445992ad1a0643e411681ad0dc60e8439883c501d90016953800504c213ec028803f212a01f41f081c9255209940d681a7062a4ab443485b512ee3524076c1d90491001613084fb00a200fc84a807d07c207241328255034e0c5468192a91a421de41168005030e0e843f981d901d90016954826109f6014401f909500fa0f840e481a7062a1de411685b90b3200e413281ad04aa340c956824903b21fcc9dc8317060235647c28fb91dd241942a5800484932d448248f4f040a23f20d3c05109f600fc84a807d1a064aa487c93f908ae16ec0d383e10072072432082490b71069e681845725524fe487c84fb034e44442e0433d88364c72186c0350e7e18e216bc87d019d09ce7ab82031d09003e186822b067a0b5c1868673017e43e413984f1001e454c178936d0a760bb40d181a50a1218ac63e8337186a0b8413e845f03b209541ff826101d90c3600785410ef20f3c073827309e2003c8a982ed068e0c341c643818702143a1e7c3cf05ae09cc00780bf09e24db429d82ed068e08cc0c1850b24ea1d041f9917b12c24e3416143f3801e1504185838c879f0b5c00784f1255a04fc9b682ed03060eb20ecc1d9093d0e3600784f105da454c4d44347801e02fc2788d8484e70b5c1f98347002609cc17f80bf067a0dac4a6838d079d0fce007861b0c3a2e7a1a3c00f05ae19cc1a3861b173d0d1e009827305fe02fc19e836b129a0b5c4bb8c85045643e46d0800f0a3608946ac85d7271a0d1c4c843cf85fe007c009800f09e24db48a98779079e22f219ec00f0a810bfe00c80130c7109ce007850b21ad003e2ca85930da613c400785b882cb34c4593400f8b2a164c11786d304e62034007881d017e27cc6ba83a707120f9c4579097045a34e454381df02ca2f9a0dcc7c10679003e2ca85930da613c42dc8595001e09cc2c986d307e62032007c5950b261b4c869822d001e13c43998778801f11a411680bf045216542c986d3045e13c432788090dd6004432282ff21a6423c16b8d750912003c9ec81df03710bfe27882730c9e006c05f82291b064b6c375822d045e16542c986d3101a14d4261805f17c2077c9f3846105fe4f6416b44698b2a164c369826121a509ce278853f22b61424116877904e609845f043298ad602b41ef8328873b266440588d2868f23443808992821b4dfc084810d14d90ce62c9936c8607138c1c28bb285af13c466a92f305ae14ea172c7a1056b15a418141e1815e15a486f91d0817f120405f411f98ce352205fc0bf023e07842c98595173a14d416b85f9017e0ad4172843f091e0fca15ac12100b608a419c41e1824213c427441d98eb20a844b7411f868e0eb205fc0bf0a8202fc8d5850d056902fe08f835b08d212bc0ec80bf03c249d44ca8232817f11a40ec84af091a02fc08f41d983b24f9a05fc0bf0d1a173a05fc67306b6435c4b08c35017e0e72257c7fb091b047c1a3899507ea08bc11681e088d3352c29a92f305ad0fce91683f288b715ac181c6630b21047e22d836706c20cfc87d8661068e160c2c985950a6a047c5ce85dd0a8a182c130855d0f221e6484d871d06063f247ca8f73256a3b1a181c4ef06062c1c713445ba1f619846a9834700be1aea210c4f50a1a4434452842082df1bec58280f502dd0ad609082b500b511262458186884b02b45d843f789160ec21e0c2a1019d0ec619383831b690dfe0e58a8a86b318a43188590868b08cc8eb93c90af1069e0d38038868723c448c847d123d0c9630586268627161c9b842d78b2a1a6a083c2d1020d095e0818186837b0f5c5ea405583f601541ac400d8f0a2562005c6b5006621cc0de800b0222003435383128017002c35a803310e606f403a811101be0034206840f0d4e014419281210066))) (q (q (ReplayFast.packedGroup 6 0x18b438d8795217200141288553099e01447bf8f35040a28a2053c005045e0cfc0724081825a056c114858300560204886825100b600c48cf82270aa6152c7bf83a9151e3de2040c12d02b608a4015808103d221a472c8fe3068a3db401484eb03c6023c2a58fe704c243ec6908f9100823f74071814305f6167c9288f45233e30647e88049089d0206116802b02b604b41148583010200bc1d48347060a00c42a5919f044e154a040c12d10d2336c9e080a7209a020457e937d0ef1020693c80810ef1029e0f3886903d2336c117826121f6029c44d896882b704b466d93c1045208bc829822d1fca3e040ad8e0f1d0607c40f4886903ce415c13090fb1f620ae4053889b054e09d440741f1a21a094461183511a89056e0ad92a720ad056e82b812d04524f041178cdb045a21a40ad92791f023f94829826121f63ec444d82a704ea4a7c14382051ea9056e0f480371fca414c0288f55040a029c4579056825b13d40ad812d09fa13a2096c22902b6081c114812d02b614d427a800f045a22940f8836104ce08043bc938d060a00bc36f81fc84034e34182802f0dd609040fec8a11fcd07c600784f50a6a08a40ad88a500b61bac122880d045a003c302805f02ae3f9a096c15b0a6a13d4007822d114a04b48eb805f0e7d04b602d8305025a025c66f415f8566334c0af415b8242003c8264111a3060932072c5ff044d00ae756802b01ca34ec77190fb1d3e103c76e81111d6609844f5411189f21f1c75f90fb1d3e09742d28ee10a960a9c071811121361bd4107910f04720854769826904d6114c50a8ea70036350441382008223169427c8ee10f224bb401583b31dbe13b497a40e580563b64771840d01c900d601a87ca81cb43ec74f402b9db63b1c072802b03e207f404b802f02b5039601582a5005625dc132808a80573b1c74f8ee30da23b3468192a91c3a02fc76f802b1dc213ac0a188b50d261a6434b909b0cfe1ac43ca92b30836039475f825d02220bf41d08ed325d23ab2072c0df01ca4b6c76c402b8056001470e431b8bd6230216ac2df06950ade1a08540850b4f1c0668c76850709442068fdc846b0b5418d413b860a07f2093c125024e1a2a019c5cd06f50026117813b0a8204ec27e8033019209441f9823500123afc6658f6c801300cc115813b0192018412883f3046a4264183871f0e361a9c3ca8421050a002475692f50c163b8c87d8231050632d2004c0610192332c1d48008850b3b7c6658f7e846b4264128806106a24f1471e930120a6261c91582a70c1641542dd8dfe806700cc09d81fc806700cc09d822b01ce0c1404281e5844e35120bbc6331d0100ce74280c921f6389c0198e1d001e08c472c8e3f1d060fcc740816d19964a841918e490a56098403f413b80fa08ac9db91cf056e0944017910d02ee04ec87d81f104be2e440f2413b80fa4edc8e782b704a244340bb802f09f600fc115813b05fa0cf45278981271a08d46ef86250d9210e453c423584c20f3c142413b856e094488684fb007e08ac68183a107ca0adc128822b045e08d429e86d1027508d603e82b7005e0f849db91cf04a244340bb8981046a0d845a8423580fa0adc128910d04ce08d49db91cf02ee00bc1f089810456268468183a1067e03241b78e85071a00044d98693059e138484d8f6d221e3f5a142c28514950f8615b825100fa340c1d0910d09f600fc11583e107cb09843fa877887c33a140a182e2871b0d5440f85f708ae03fc99d433d85fa347c4c042b7856e0fcc19f80c9071a43ec7c18ccb1dc50ade03e83f30456473c19f80c9020600cc1188b0707c21c7c353842107ca2c1c38d87950e3e1a9c01980c9067a4b2497a860b15463b8c57e8261056d0f861f983e08843032477092c91f010fce18290f509de13b4007905287c300bc19f80c9160e1c7c35383e107cb3db45a68eac87c300bc19f8b070e3e1a9c019807d01924b241418edf0767003c771438d80fa0cfc0648f231d3e3bf46e98e26867b00cc583871f0d4e4b2475f431594de34a2169c4df0a1a4cc20fbc26517d106fe293852b0145056e0ad8d0309f600f40f5825f022607dc0df8865119a218a0fbc22d19bd06fe4d9891f038e25cc59080cf19be1b5c11284871a162da4051840515c62d8c31e8079015a15ac2fa815107ca129c587415b83ca00f408c808b136629840df885f10ba037c0ad8afd16421b5c115822d044a052c53c8b69123e033c57186070926202c0568d2d0ad61dbc3bd802900c6026c87384bf0d02087436a8e6e814f07ac57e88cb1bfa0ae40fb80a683e309440fe85f7209a0d542a8803d1a06115c077c119273203bc99d41e5a21a09947f34097812e07940b8c1711fcd025e04b90fb2099025e04b81e58c160a9204bc251005e07f404b81e506aa0d8c1b0846b007a040c7428de120aa408c27581f1062e3b8c81b802905a6177c98187891f050b4e2a4809108b20ecc307860d06f21d3c20c41f189f609420f2c60b054a3f9a04bc60b1fca025c12a85bd20ad025e01e8097206a13ec18b40979a060d5481083631d060d84829803d1dc2079404b8fb083cb0244014804905ee07940b3848b1a461a7c33f81f125660cf482141e581224e640f29043059207c422e42a584ca16f20f2c1e52732046482180df0b3e1a1a0fec4fd04a105c64b89050805f) (ReplayFast.packedGroup 6 0xe41af8c03001e165422f8017007a38440da8a14807b2e6c63640398c9e016a00fc9950ae6509c66d81d3003e0d546019275087e0c7c6818383070a0c2c07f83490b5e0f5485a8054803f509c66d857303a60c7c01c8a9c802f15cc0e9825b01e609c433b863d0ae6074c00b803d0692007c1908778802f03cc00b859506e1005e13880f30cea18f42b981d300be10fc18f832701ea36842be8017007a2a72138c0f30cee4f9a090c57303a6016c114861481e715cc2cb81d30a6e193c116805f04b627cc10b803d21520d4c0d980f304e21de202fc05f0a0e048453d805b0a6a1cfc2d44507824229ec396805a846b1aec5d082c517e50026004823489ff00243f7400d80120032124c00904910c06004830085af002416b439d80120e720ecc00903b1015e0048056835b00240d6434380120d0a0e8c00903a1070e00481c289f7002460a44f380121b32063c009018d0d36004834c8447002411144c580121312278c0090b8913b600488f289d3002448144e1801224a2268c0091269133e0048de2899b00245d144cb80122eba263c0090eb1130e0048be285df002417744c180121d22257c0090e8d12a6004885a893f0024664448d80122ed2240c00912c111a6004892c88c3002457b445f801234e222ec0091a8d11660048cba88af002424f44218012272a20dc00910ed103e00493a687db002495f43e780124c5a1f2c00923e10f3600483cc87c300242a143d3801225ba1e7c009229508ce0048232878300243f143b380121f820efc00903bd0ebe00488ea875300243ed438d80121f621bdc0090fd10d4600487e68697002449c43458012249a1a0c00912490cf6004892e866f002449943358012235a191c00912290bf6004890485f7002448842f78012241a15cc00912110ace00488f0855b002448642ab801224fa152c00912150a3e00488da850f002449042778012238a135c00911dd0976004897c849b00244a142418012256a11cc009121d08c600488de845f00244b2422b80122462110c00911a5083e0048958840f002446a42018012248a0ffc009125507f600488e883e3002447241db801223620d8c00911d90646004891e82d7002449d4169801223da0a1c00911a10466004890081fb002449e40ed801225fa073c00911b9038e004894681bf00244a540dd801224c2066c009122d032600488e6817700244a440b98002082401f40098456002203ec2ed00f902de0f4807d8d4a0cda004c22f17c200243bc81e900fa0bb4621408993022ea4450405380a6022201fc0b70002033405d8e451cb2398427580c9007e13ec70d8e3b0f921e443c9909b0cfe1a0c88d8db7055a085406e80b91a0208148cf8e5518320fb42978e570bc2177c7318a7521f60c5c3c58e190981037672c80c90002398471d87c90f261a0c01f907f1caa398c07e8e5a819339840008e5301923962066c0b71cb200042c58e60817702ec12f803b1cb244348b08e611ca60004064ce1b006206c42a58e3a8177396405b80011cc202ec72993c5109a440c38d87950f9238ea05dd10d04c2398a05cc0010a0238bc27f8e55099e13ac8cf82150ab6386c7028e3a816f003c73140b58b624bea053c5db17fd027e1478293014501ce1748d44808731541e08a0c80131de400480730012014c87b83351a8a13f4110400980a600240ed80b919fa02dc05a81e71192218410c851503fd002602981e703d2010c0298009045e167466283d3276e4d3c0af809f105a349499f8d31162a45b4593409f801208bc9f3859d198a0f4c623809f0f1a0d5467683ad1a6202ea03ec053276e13d4117877922a609da029c00500a501ce004822f01d9014e01b807d2326039c31c805303c901c650582a118a1010e1188c111a1d00e601b8638805b220c45c40019d8a010c01680411fee3fb400080391cbe3f8c0668029007e423c07e8fd51832012403986930d2e0aac3518fdb0f7a0e847f94043800200e472f8143008200b687d8ff680033fd47e684ef03fa3b140008583014e2d3c38d879521723dc2000cfcd1fc607f4762803709de000401685ff00a242c46ed8fd5044e3d1c4128b4f1fb61c5c33f934b075e180c1e683ad09061b5c4b688bc805b07f4376833f03fa3f8c7e684ef06ba3f547b8854b1d8a00c46658b4f0aa60f5c38b867f269601447a340019d8a00b401c8e5f0052032406e80011a02311c7b88fd518324b24024819080033dc406e802d0072000411880411cbe35ec04781e30052032411592c913421d0c3ff89810d3e1a84071816b02d246e434a871100e2010c0cf400181ba00b401c84fb1cbe00a40648f7125921a8434a8ce5067e000206ec02d007213ec72f8fe3028601047f68ce506aa0cfc7ea804901ba37c47b840dd805a00e472f8143008213ec7f68ce506aa3f5402482f7007e00a406480dd02323dc406f8520805b3f347f182011cbe4f1401681f11fe9080603e8085044e08ac6a241fd9cbe3f347f193c5005a07c6881871f0d4e3b148808f7082b7469c042800506d104b6254822d27ce08b4002812d045e2be489f83e71a7219d427283a711c20eb426b84e30ade28542dc85970ef22f8413381211aca33ba096c675212626541af84c9034a42a2072c22913be456a071c04501c219f2040c583005604b40ad8081000a094401883f3014e)) (q (ReplayFast.packedGroup 6 0x12241b9860b08d6117c50f81c303b200ac128803107e6154c6148d53259d070e0ec802b04a200c43e78d5320a6070c29484f28307187430d80fb0026003c1d0848909ba209c06b8369087e0cc417f839e8223003c0c180132306122430e84f902220eec5fa839e83074a9c00983a1044e0db4021849501f6187427c8111088a35cc02f82bf03d600440c182252791060e333850509f216fc2cc860b00be43ec0c18ceb276644b47c3852f1dfd060e5898a51058a2baa009c61d01f6123c86a8183001e004c8c1839b2632340c08892a70702304c2228227008608d46b941838b6a16dc247845301f6182c1328d0304c2084c266848106760e3c38a81830eda144c1b68037023d084e6818251005609841098f23081a410a109cd0304a200c4277800f1852152c97a808f0f9e1e4419f909b00a6084c6ff82a72789123e07d89770931004e00992a481f71b5c24793e6802f005c07d452f802e2a1216bc01705ad09c600b827084f3005c13c452b802e1c3a03ec01700f9010e00b8042816f005c05b4009802e002227fc01709fd0e0600b8380801b005c00641d9802e076209fc017027d033e00b80ce8387005c0e1402d802e00b227dc01709f5149e00b86f28a43005c86b44f3802e13ca287c017180d143600b8a368a17005c3524223802e088a0ccc0170331101600b84048a0f005c3c744ab802e12aa276c01709d9138600b84e089a3005c26844cd802e1332265c0170995131e00b84c689b7005c53f42ef802e0bba246c0170919136600b8c3a8903005c2404469802e11a2230c01708c106ee00b81ba88bb005c22e4457802e115a264c0170c31113e00b86e885db005c1764433802e4f5a1e6c01707990f8600b83e087a7005c1e94431802e14ea215c0170a810ebe00b83ae87ff005c4f743fb802e2ff21e8c017137d0efe00b8a248723005c5204357802e28ea191c01713a10bae00b8c2e856f005c517427f802e2782137c0171325098e00b8b8681db005c0764245802e327a119c017146908b600b8ca68453005c654421f802e2f9210bc017140106be00b8ac682ef005c63c4165802e290a0abc017195d055600b8232826713e488885b900bf13e402f826122bd04b600b859c8103094454e8bf080bf44442df405b802e033c19183df16ad005e116881d00b6005c0b286750aea165c2b8856f025a308c18484e70ef209145f0403d8146133c1914017845a207402d803d074e14dc040801717c20554096805e807b016c29b881d0102005c1b08357255a08a40b288e112a60e845f08779093e09142dc803d0e4e335a01ec81d00b605941b0835711c2254c1d08be1026614d429b84c9034200f40ab801705d634c20b2c05b02ee0202099c81d00b62be40408017045a055202dc22d1a8a016c0a4808080b708b4029867502ca424ca07800f0102127c02d81330a0e11040d782848267016c0298675103a0594849800f15f2254c8538263034a0e4485483a1043e4aba02dc675103a0594849940f1a6615cc1ff87b100b604cc27a843280b719d440e8165212634cc2b987b1002a501c02986ef056e016a0d7c573077e085c0d787ac84c7384410b8262843f1cfc63641af835e1942039c073181505966c9822d0102127c1e8821f02ca0a7c5cc421f87a2087c4fc829d134d098e218805a83bf0ab403780e681cb077c1fd405f801e08a402d850d0dd625e42d580e504de017c13340ab8156035210fca2707a206c20d4c06f00da06c20c7c95d00e905de00b8155893e1cbc6624149998a0f6c24f412784c637ba07dc54100a64e340169048809708b402586a5245d029e85a8243245e04e42ed81d5022a063c0d4815502b2385407d935c8097049c319922f00960b0c0538149027200bc18282c300d2182c10f827f02ed087e24e849703aa06a445d821f00a2185213fc479054231d20bbc0511cfd049e05382c300d248bc093814985420f82093c0511d01012e02580a785860a84117404b809631ec049c2a10585012e44282c30d7601a4025809300a613342a08176812719cc442832710ea0cec053404b858601a40258c7318f2366c62d404b80d20a8463a8c5d08f6012a03bc327245e208c13d8d510561019e32d85cb0e4a065c1e594090eae161413f40638ad602b416f81cf258203d46c0880b01a61dbc3bd806300ce439c88385030a96023c075809300ee225a075c4bf08aa39bc09386d880ef02b40a58149043500a62a5808f005201dc22786930d2e426c3be80a501d6084a16bc06d05ad102e257803e87ab05043e8431b85920c6a1c8c01708550d7e0408232868b135c1a24087810e3a6a063c33f018d06de2d081b686a7136c6c5434989c6136206dc0d901b5065e32d819681ef310c07b434589c61f7a16ec26b00da26ca019c2dd00650c8621c93f881a70f7c1c880d284f32e3c1f283df04f10c7e1ce89ac84e32f641ee842084b71abc1a2829f0669074e57782f70d962bd20dac6630b19048636b8be081eb0f7c647807881e71f340ca8c3680ab0d7493a403d917e471c273403997e2094200fc2df015a102a00bc57303a6007c00b8db300721fc41b78d3f0ef24f9c5f0821906160d2201cc017003e1bb40904017845a005c29b85730ef22f849f383ad03a6085c185864f04322f0a00bc017042e300c1168996802f15cc0e9801f0a6e) (ReplayFast.packedGroup 6 0x198c06180dd08da000c182830b0612002c1a585e9011e0cf42e583eb0796104430987550b161ed4673408f88d2138426583270606368411b83e9011e10443a8824680170c1419b846d0aa213b49e8814d038a1dc4360817508da002c0a691650669002e0e2816d12bd000e265810d02c2000c543834a8007000c086833701860374236846909c2023c0338247051a0cf43b98341064e1d4c90492808007070c1b9816102ce043406180dd066e134426583c10766198c54385bd069617a40e4858b0b0e155c2aa800b1b463b2c25e91ff0005002e0818a83081a440c225871f0ebe002c3b78246839317a4236901b0c2610343e187090895070e1d384ca82c3043419b80c301ba132c27693d10ede1d7c0b0818386e60e9a0bac42102e905860a6833708da11a427087bf089a0cf41f48327250209e2061c10d08d2132c1c183a709c211a426583830186379c19b830506160c240b088a3119e3664276846b07d24f443b98753082104361ef81210996138423481830706379c06181c306160c240b088a31b32207c20e810d178d070e265860908d104360868324835b0c9c13d418382420f7c0c189cf08d21384193827b1719060e09083df17722ef4265818323422f1c033808e830704841ef8bb90b962ef433184ed08ea060c5e381ad03861edc17987630b12499a0e1c3df02422ee45de83eb17c22e545b985a320b602fc830852908c106b609083df177a2ee41f585cb0cc6162c2f187b50eba4a1c047418388ea172c331860b079616f424d94091c160c4a09fc3cb0ec650243d7813e82b71ebc0a7c58b1bf504fe2c585e281fb09c411e40178a5a005a072c00500a5029647083f4810f037c1758085185a0f7c3348087186202945468dcf08fa1dc43ce931917de2b248c040a5a7ce05640438c3101be0bac0428c2d091611e488287730ea602940d3837308c60fa41d5830504ae104a052c48b18420e0c6e5864707560e9427e4087810a30b406f82eb27ce021c54691fd24d630841b9834e810f02149f3848914060bac616866903a2037c23d810912be0c141d5837307060d3c6104085982e018698c8bef00c2052c6f28a8c80c3037c50181c726322fbc3ea82eb1a6630842b480af07ae0b6c042814f076a1cdc09586c1184e021c1908060810f021c6184085810a037c50187d518624c645f782eb06e6474c5468ac9038e17ac32e8524810f2a3456487e4810b18ec50187d5186234cc610931917de0214613806108720b2a030c0df1406071c1758c310cba15a40578060810b18ec06f80af0256037c0e382db23862a3423f81090296128464440619812489c051405589060aea028c56b0fad013e13f81db065226da01bcde905421582002c037000a00c400786ec809b087c1448390808306c414480fc806f00dc31c804f08be0bfc0428051008200c40d68005009a07a41338369027e0ce403e81bb05da01541d68291047e088c12984fb1c250136018815a808303640028037006201440428035061a18e483e907503921de468585f303aa18f421a873d160900c61b1835d03060e9c1d68035006e014402a815503860d8c1ae8183006e014402a84fb02aa18e402683ad006a0e9c17f8d770062135c27181eb0082018444481d50b7235545eb826680c30d8c0c183a7075a0d7401b805100aa055417f8d77006201041c484fb0935010633980130c4100c60c1803105fe0d8c1ae803700a2015427d83ad006a0e9c1b3823f008213fc12883f300c200aa020c1d900823c8202ac639009a0bfc93a8225083e08fc39584e501c901061028ef680630d8c02a825107e6060c19f83ad074e00ac01a8031060e1c6c0308f230082029477e4061867e0d8c1288031060e1c6c01a8061010e089c22f8a1e844f09442068031050630a40529042810f09440188fe7010e02947c1405580aa089a109c213019d089e22b80cf0dae084e66b83d7093d015602a815503060d741b183ad074e00d40e1c6d703860f240d2895505e245320e1c6d70c7e342c8a680132741060e1fa82c30386060c15083e08387060c22e848d00aa13ea0c1d3e706ba070c0c192250cc1060e030818303cb19cc44286d710e9060e00986d705e2069421f81b90e9a0f14025818283870d8c12883f3005600c41ae833f060e1c7c35386d7038600d424e849702fd070e22f82ff0056070c0b381d510aa348c2f98577113e40ca0e1c2c3061a2a9435d81b782123c7a0c1c405168e0bec6958b44823f49d41af40eb88a64b4c20084e31985023e4e7833507be0c8a039c21502a9011603980450dae314a022c24100860f7c62b8a7d0cd2073c5a1920d053a047c5bd401f87be19a454887750f4242143b786ff21ce1dec0a68471039e0b7c2b580ad003e17948838397112248346209327008a1404047809d09d603ac014411f844a302a07dc0cf14b60f7c15940d795d211842b68a4880bf0f741ec825c802f06fc067401380be014c088826504c2187430d80fb0026003c2da85b707420dcc23581e7002e1db441380d703060cc4969811e8307089c02183cd068e0c0459e81a7166d005e132838516760f3400b843b0f0e109c0f2405f8c3a186c0098111001e16d42db83a100be0db41b880d719da1db42a78b3b036e30f46cf405f802604440c1805f04ca1db41c28545067e03ec00784950742)))) (q (q (q (ReplayFast.packedGroup 6 0x50c26082c924c101fe04a80c90102050c1d780a503fa13c40d8801d27a2000c3ba87a104420a2c0ed8023016a0a3c2178231031a01fc13b409581661b5c088826b0102050c04a82c90209025604a83af03fa02040a1811104d611f427881b125fe49843b983330c5e056a059c105022209ac040814301ce37cc07e81b0812b0ebc088826b0cba035c103856b088e02040a1838d0752053c0fe86d701ce0d341678df321461e9c388870b0aae155439d90e70dfe0b0c69982770166487490f80952632492414785e70946166c157414f822209ac1d7808102860414098cdcf0ee21e7423e85eb0592444a088c111058503c624480f0823b122405284c701e3496c07840d78586035c13581118bf612242e780e70362043e14e822081af0b0c06b81fd0102050c24186ab01ce37cc0d880fd020b4c6414740fd8e1a1e74040831b0285035e25880d7098e471416140d78102050c2b6822501cd02d61d78225044215ec1034081893e0b0c8d0826b075e06c424382250192088410385e908e614a416f856b0dae0ebc33181fd097a19c42e685cb098e00240ed807f835a07c200ec0b5003a01fc040840304aa09644bb8392810301fc332808101ae073c087807922fa371c236823281af0a5c110408180fe12c400e843f04aa1dcc3d7815d010207c42e58977081e16f413580d7029e41b2040c07f0962007421f825507be25dc04040d7887e095444280818b7a413203fc0b504aa0a5c03f401d81fa12c4040801d028609bc03c876f0e6a0a044c285db02724a048578319088a349c9d7898e803b041400e4081803a25dc00e80b501fa09541498a67050226140408801216902065b993190b45007605a80fd04aa020400e81111002035c13787f70ff20a4c53382250f06260a06bc081022203fc12a8801016a040c06b844309160b0a06bc0d7016a09542de8081003a043c3b9811101fe1d4c1f48131082211e408e41318962131c0818a230586122c82840d7896209542de818b064e04c406b411184aa16f405a825900e9035e140827b01ad007604082550b7a02d408180fd096209ac0a1801d0ee21e7414980e7022205d40b6818b888a002482641758962131c6068889051d05b607e814302630fdc1614111875e03fc064818f24f90076135847901fa050c1d7808107d209542de80b502061994258801d0966062c263800905860fdc07f80c9031e46348e4927c810309542de80b5020612c4040828101ad043e0e7807925fe059206bc1db04fe200c40289e507be0a4c60680d713ad020694090af088a00c4193835506b6131c04040b5822202d426284b70ee61dbc3a98735082a0a041f4810f02620a4c073413189620a4c4eb82170bb604e494090af0632111469393af13f104761498a04821f043c05a811d096210fc12a85bd0526085c1ef904c823b095420740b584aa043c2de82e3011612c409880b5087e07c4161848701924c7491d40b5821e04c4135811104aa16f4171866507ca095404581d510da12c409c80b5096630343b9828f0ea612b420a83e9215e4a041128445064e015a05ac1390bb64b3425884c7001218d419393af0586047420e88ff074e4bec05a8348826304c40aec297019d04c608881cf050219944af82f507be04c4606815d1006035e4ea878301ad057608883df039e12dc3b98753082a0fa43b7873504aa043c2de84b1209a111421f85db02724a049d783191a4e0a5c4d3413184aa043c14b8cbe8223043c23c826b02ca01ec29489b2821f03f44bb826f028601ec2948980820b468416140fd8cca12c412a8167021e071423d808b05c6257c2de830501ba131c00480fd1e5210fc01880bf1ab903f600983a70585037612a85bd021e059c04583251e3a3c7c79184450062004c19f8e2710223c5a06bc225136d000e0908002818b0fa485740ab8b9a14e2001c00317c1023e08293228007089400189b519222b2a001c08f01ba000c235846d00e602ac2e785fb1756468453540ab80e603740018479011e2afc5398487126d000e07e80030d5e037494887750f420c443b790e705ee441c0f1882b00c6266a047c08f0d5d019603280aa811f03740e280fd000611eca0d87750f42031417b8311011e2f82062c0dd01fa000c23d810d01ae0314291807a821b14742b3932c81af03740e280fd000611eca0d816d105620a43b8879d02ce0c6c06b8ae7044a160456540c581ba071407e800308f6506c3a6816d105620a40ae87750f4242143b7875f0e6a439c57d807b09b205d4088855f0f221e6c33f909f0dfa043457780c506be2b2c1748063054504360e2834f1a4e06f45388a99256604341ca40c5818a15fc8e286350db62bcc0988af08223037407e800328361dd43d086691b02163c0e98acb0ac6031482b86db0222413a0bac0dd01fa19a400185650b1e152c2a38549220e0d3c43d8acb15de4714579416d81ba03f40b0c52900f50576134827c821b151c2f485ed217903f6227832280170fac00540f187062f2430f8489262205741d892da81bb273c14a8af48187070407840038d5e03f408680c3067a000c052834b066a019c06e84830d56096a07ec10d03fd030e08681ff021a000c052834b018610e407e888f17c103f607e808b0649030e00190f917c1023e112828680171d5c3af81928007043419b84e10996) (ReplayFast.packedGroup 6 0x945298bc0803f4d8c0174019815a03d2005c00b004e007c02a82a10066012402a81cb25821dd484287730d72007c043888b111a037c0328c2b00d22eec23680d1033602a4249801902890156024801f1406058403f404985d6132400f4033825a00cc1ef849e8067002c013cc2d003e0a844ff400b804e002c00f8033049a01a44fa4033803e01b40ef40278016009c604812d01be0f74283842b0285009e0058053003e0a840058507085604b44fa894500fd0066085808e801704b49f380191a66101c024801f0016037c00f80490032101c9f38d330016280c013801f0092006420393e71a66002c0348c2b003e012400c840727ce34cc00585e908e60fac35e8a8d03ae12449fc80311d0e4c740c0873c804f007c0248019080e4f9c6998c270017002c15089fa801714a432e85cb0542178c4fe87ab08e6002a00cc019006210e402493e7003e127c0138c1b184e26744fd4027804e30840428c2b14060f5c2f4847300d239fc35e84911519009e32e85290542172c4fc85e307ae044200cc01f183e006401393e727f2012400f856907ae05a406f847f01c6197429485cb0bc612943da82ab0e123fec02a80ba8033007c0178305004e0064072836a80334f9c00f802f060a0d7c8ba80e505ce0064060841f09c9009e9f393f90092007c01380611856037c6108a8d0bd20f5c0578477005e020c41f4027a7ce007c024865d004e031424180331b1a04e419780b107160e2414c83ac818b02ec0708c1c8163120c16583a30c760c2c2334033a7ce012432e801f016203840b58049003e19749f3828d01c201fa013c027006602c65e8828d13f100ce013804927ce4fe45448477029a42bc1f4918d0ebe1eec18d8d3b17d9009e2b480490bd2007c29493e727f2197405280e106f605a41a88027036a155c2aa80c50ec61d943b4875f0e121d843a987390e061eec019816b1b1a42bc18c811f0b8e172426987810df2422c09f83a706e60ee46b480b10422481c086413f87d211dc2f48447060a36c407f831b0c02105c6ce8074823f15a41be82db021b34ec15540c5a7ce4fe40b4804927220fa485783ec804f17a43d287a10e12009c9c880c502d5038629483d7005e0784041c3050305012600f80a5186202941508a04803f007c59680830092007c596808313420294599814f0146033c9f393f90872019c5944083949e2c9400f8b2d029e047c5948439021a2cac09f8083164e033c07080a5166617a415680af107e0d7c10a80a3209641342ab8cd50a42412428e815b0b8e0be47be415b829e007c59680cf023e2ca421c80a3014a2ccc09f904d021a2cac0418b270ad2198c07084a502662c4208fc0cf021a2cac00f8b2d027e020c5938569014a2ccc05181971341020e0a7801f165a0d7c0528b330bd20384051811f080e0f1c18c8b2906e60fac041413f8146007c59680a516660434595814f019e198c15683d7164e101c59485cb027e3fea086c01f165a120c08683050759043600f8b2d0906268406782ad1a662c9c1eb80e1014a2ccc04b81b681c3007c59680a51666038423f8a4e81c3007c59680a5166611cc024cde51655007e00f804908f22cca024c01f08f6043200fc15d019e0ab488287730eb60f7c0a780a3003e0dcc0d38b271342056c08f401f96662c94051801f019e0ab40e7866326c6377200fc9a1003e293c06782ad220a1dcc3ad814f01460384592815b0091057600f810d92ee293a070c01f149e033c15683df039e028c3318b27015e15a41db8319164a01260518103019e30cc0c38b3309162cac033828d165209ec57f401f819e0ab488287730ea603840a7816700922bf400f8b2b27ce03c42448b27034e0dcc98883e91342042420a401f80922c4406782ad220a1dbc3af91dd06e64d7c07082c90eea1e841ef814f067e028c331883b107a043400f8ad1078e2c9ca0e83f1261e0dd464a415b86320c9c6794049819e0ab41ef80a3021a4c6459591050eea1e8441d883d009218c42f485ed0be20d6464a8c248093033c15683df0146043498c8b2b107a20ec40d8ad1220a1dd43d09085039e053c19f866310f628441b983e9078e2c9c0578569076e0ad45388bd506ee0dd418c80490a4602741fc831d0d262ca4968928122a9038606782ad07be073c0a7833f0146198c41d883d02b62c4498c8b2b02ba44143b787710d8205b45278649029a05e404e809b01ca00fc6b580e082db033c156815d220a1dc43ce815b16224c64595912524fa2cca0aec15b16224c64595847108de293c8928b3282b7056c527847b019e028c33182ad02b6293c0a582db07be073c0a7833f107620f488287ed21c21dbc04e809b01c2039401f40e18196115409e80e1114d056e0ad89771665056e15685eb1101053e15680cf16460f74283842b0492050e0298e80825f23ec03c411185ca1eca087c3271b420d145ed833106da0c2418584e7046e0ff40124105806e35346f440fd81ca38da073c24b0169017e02f822907b603b206bc0e5068d0326020845900fd02d613380028167000c14a812e81572e5c15e40958046000a040c5cb03b901fe0d8807f021e039a03fc07f0dae07f203fc095019201fc13585e9075e19740408143029a1304363800301660a3c1128023040e076c16f856b015606c2059c07f04d6025406485e90102)) (q (ReplayFast.packedGroup 6 0x16141bc406f8116021c4e08069011e2e1404380a51712055433c806f00022de48e1826d011a298a047c0871382022c0aa808f171201bc8d08a63012211ac23885cf0bf62e0a048c069010e124c131408f8116021c13183df138201a40378091220a21e43b7819516fe1d7c00f83730706023a048c06f010e055423e846f14c6121c5c1408fa3962e0a046cb8307c617a435e8b8081170804043c4fb010e0a844de4087810e0584150807e809f00dc150828b009d021e15083d0810b0004021408389120ac2040cdbd0412080c7b34075839e072c03f406f80d6024c5be406b82aa2b540358add0146029457180cf00de09b41f18adb15b2019c4cc406f80022b4a035c15513320bf406783df039e19a40358a4708f612e43b886c10ee61d4c258810900de000c04580a1159e041c5718b7301ba1062037c2fd00d6291c23d80cf0cd20f7c08480f30926032c0e784b90ede10b45668023159e0b6c0a5814108a901ae0358ae323422b52035c999048e11e43b9876f0eb61d7c051828d159a2b542438adb01022b64032c23b04f501260568e7313c6130c0348328807702b42b586f121ce1ab43cf8bbb08b6224c51e4035859e11fc1de40338a1203e41694027806a0124013803b087e00cc0dc404d819e01341508057851609fa01ac03b27cd00ce024802700ae00d4015812703ca127408a80a700ca13540194061821e07641a3403b8092009c030805700563214035803b21f603640f4939900de0d541d080ef17f208da037d0b5190a21149cc806f0b860c9c1968427074e35dc2d984e707122cec24d8673265501be01a836c80d70124013843e80c3001c248849502fa00ac08a81130092436431f857d00ae43ec0ec843f01b242d40be90d90cb205ec1128b0100d6033c56b802b0146033c23582550206051c6f48061031219c43b3807503ee1dcc3b7851d0bbe15543a984a3022e1052035c057006a0d1a032d22f2502145c0534061860a025a02bc049004e06ec06c802b03d2066401d804906b6003c53d833f05da10cc21f865101de044c5e18057046e02340ec81671561015e6c481b880a7010c03d85290a19012622286d700023512015c121005601240458053115210a421f4053888a21b4024939500ae08945f0402b81164b34024802b00c210f42118053075a13340b985bd085605c4063804480570cfc0298061075a059c024886d00ca0c9c211848108ca094401583f312ea02448198409205d019621f806180a60eb43fd40538da20122013c02709f5012600180e522ce443487d804900a6022c0b980db1b860114222849117e612bc163803e80a743ec312804900764aac886916701ca000c03080530816250402282cd058e2fcc90d800a80c303948b3910d21f60124312803b0fa644544658dc30fba00fc1d684ae80a744341d6404981ca459c2ec4031819e211c17d806315a900b613280028003005c016833f0856019403081bf01461b5c00580a5053e0b74003815f059e0002016c02d0dae005a016c0310146002c14d833f00a610ac016807f128a0e42018c33f00a6005c05286d7007e002c00380490269005e19f842b0062005c0298e2900de0174018801700c2019411284e9063e01ac115851f05f901be02e8031198a002c0a4829f219a2f843bc829d02be0b3c1608cdf27b2267a036c22515c501760038031002e0cfc112805d00c20194177831f00d608ac17e856b06fd0196036806f00fd018616b80ce80bb10ac0298e2880ab0464531880b158500c6051803102aa00e40df833f0856014c0d48e288073017c114826301da02b403681cf01aa42143ba8527096a19cc23586230bf608b42388177234206ba018c031044a04b2018c33f0062028c02f842b044a035c051800b0536017c66281ed037e028c96087730dba01fc036820a8063089400581d11a9d009e01c8225004e0294003800b27ce0e9c1d683730906057c14f8135053a03a44d54027844a001c05180a5044a002c013803100aa0a6c6e840558172028a01cc225004e00c4052835524ea340c1848039060a0174015802f00aa36c42dc81330b322bf401f8fe500023f747e883ef1ed90176096849f04260f5c6984055801600bc66f8fe700930b3c0af4039844a001a013c22506b649d41768361017e4f9c21c8031074e0eb4272849101d6321401c8285093d001e0138007025a127c6a283dd037e10ac8244007800e002c04f8003004e1de4222844103ae06749178fe904f60c3c0f3805c800f009c005809f0006044c08a87790092111422081d71bca176c917813904f6083428b886f000d012609680271a8a127c1ee813b004e10ac0298aba804f0154005809f0006012408a8779004e018483e907502aa4d3c07280d903d243ec3fa8275242206640b781f31a0631641b7406180aa002c04f800300921de401a8155022a044c05e88a910962e9406c81e903ea10c418b837080ab002c04f800300921de4013843f0a3204540aa81d71bea0e641b240498016027c0018027009210fc6f693e68093061c28c800b013e000c3bc889b269e04b424f8977198a0f7c0f485b92099009e4bb812d0ef2127c2ed922f027242d40138439198a0f7c2dd80d9009210dc1aa8038809303fc01884390a1603640f381e9089200ce3908a9c804f42d412190af1b1a0cbc06c81e7030e) (ReplayFast.packedGroup 6 0x1960fc800280c701ac1a9800280bf095413e405d84aa459a02dc2190005015e10a851080a7054c001405184c2000a025c25f000501060f48002807f079c001403d822a000a01cc21503f5002e2da8002800f039400b800b000e057c3bc829b053a02e41608dd127b227c201ac09f001500c61508bf6801b071c006402382aa075436b8027087e06140ac806480430134112806b009e35341948040801b0084212400980120e4400480ed00d602b40aa800d00120b7c03a84b1002e091401c812b008602cc026802307f600740d7897702ae136c01883e123de1092018c487045a091c0a88386803b02b416f80750962052c22a86a9007e1092006c00d003a00240358075002e03b421290850eea01342ed8527104212d4005846b203a0b844bb850e801b002402684b100be00341e9807907c100761c8800980d601d425880170cca00a400484bb0ede439c0428031053a002c01a801d000600f41df804d008b005c03c804a807b46440f781ed245e09fa01ac07f00ea199425d8775210a02b406a87730f5e0adc2e582090bc5002601a803100fe0b0c25884c7001200a4096804d00de4f9401182b707fe063403b8233090e09ba01ac031058612c426380090052005c21f807900ad00a601483df00fe00c61508016805301d4035856b002e14a45454017819e00a401e808307ce011432e803500a6028c00b805100d615ac01884870166008c032805d00b644dc545876f0bbe128a02dc0cf07be133c02d405d819e0a941ef80cf054a20dc41a8062802f00d4014803d0106005c03d4053806a00a4051803d0112033c02983df051a0ae2029c0cf051a023c15c4035807a005c0418a5b008a00d401480a300a62c6c65882250456033c32e83e700d615ac0568b47090e2d74033815116ae129c0328b0880a7028c1128031044a033c243805316ba019c1468b5711322c22029c1d52246009c4444045806a020c0224017810600d400b804596d2064406783df10ba217c014803d00c601b200bc0290106005c01a8167068608ac067865d07ce00f48ab81090ee21b0464482a5008a0b440018023085a0ae2022c0cf0052020c00b8109006a059c1a183e7045619748ab87710d8232241528d052632033200bc083007a033c00b83df044a01ac02e80ad006a059c04180cf002e29e41ef841b00520f9c01e82df0ad601143f286bf21ce115410e8129025607b4584922f00b50116067856b02ce0f9c1648b751636008c98c8b0916ba04a425f85e905aa1da44e94017819e19740b3802901060f9c00b803d006a0114028806b0ad602b4029806901222d742f48087163602345ba80231612129c051408d819e0f9c42985e9010e02b44288df90136027404680930f76444a049c0ad0ad60b7c873875f08aa441c22881250a9a086a043c0ad010d024605683e7019e4c6458d8cb1010f0b24043808d82121562043c2c9015a0b7c32e80870f86185a043c6c5033e04f46444069810601760a6814b16ba4c6458d405382ce29e2028c2250079011619f80cf026202246e787750f4242143b790e708fa19742b5805111220e5c056910718820874275850122361b8436a86831cde0a342994017807a1b5c029803d006a005c17780cf167a08e40228a511082210c6e7813100d22c4a029c08300a6017411c4053810600d4051800100a62cf2041c6d7007b002c014829f014500c622e8031168d00d601e80a5006a11740148083044a00c64248030810700d40528b46807b388401ac977014a00a404680a3006a0a7c03d800a806b00d401480a3053e002c0528083011a089401480a3053e002c067866900d60b7c048802300ca4aec043803c812300a4051828d019e1164023808f906220bc031408d806a02940678a5b080a028c6628037010608940118b5d279601ac58d856b05e601945ab407b80f60226112806a80f7033c1598819102e03ec0314035816600a6014803480d308942c0806a806b01a4051800b006a26b403f80cf052601ec00180070ef226cc4c093d90582267a034c00b019e01fc01a8a45135900d601a8029844a00a40464035819e02944d9865d00fe002c0e682c301124fdc0348981011e00d44d5408f819e01fc2418d33140e269a034c00b00fe033c05289b30cba02249fb870d0f3a37940344089801602944d982cf0111023600089a280d349f44d5403f808e0764072822500d60b7c056806f004600fc067845d080a028c01483df0ad601e458d8b570256172c4b380c316ba03c45b4403f808e008c05681d9038201a4045856b011a0f8451e83cf17f601e401f814b19360b2409586b705aa03c415486bd19450236045856b00460b7c294866305420b0c4f68079145a172c04680f1102a28fa046c6630ad6259c519408b84520a841ab4069808e008c0ec83df00d20a841ff82c300ee01e6917832702c609ea03bc2c307be0adc4098165023a06341194069808e008c0ec83e107220fec034803f0592055c0788077045a09142fa86bc80df000c0598029052e0e441ef8a3c808f01341ef810480531b5c19f806b00fe02b406789ad0ffa1ffc2b5807507be028c1ce807901ea034c09791f909d614743b790e70dfe1794023802880d701bc035408780f21dc4360847b177e124c06583d480f70b641ef81cf0cbe4bfc23c8a45062a01ec3b785df0c1a))) (q (q (ReplayFast.packedGroup 4 0x18fc31e8089002e221436b803f12aa05fc0c380531bae006c0288d2f009a02e408d8cd5092e195c2be813703b20032005c0050016004c00884f900d2137c27180f700bd004600880168027000c0448aa7001622dc1b640118eee02e2005c00500061b5c0088041007e006c0288485001612ac21f801f05e231ac0d081a3034a173c09b80130132009454e8100803f005c0dc914d005d002e0018011002e006c0288485007e010436b8d03003e0bc400581a5052200be0ec80d6803f00bc00b8d031b62335405c80fd028e18446e08d6d06de126c00f8d9906560762017c0171a06018421f401b80d600460018089154e0db40018089002e1b5c1828011008a2a9c65e4011809e13dc1828003002e022436b80570072004400d87210afa00ba027c00301122a9c1b68003011202d400b86d7060a013c0368045887e0114017c1d9005d01b6001808900b32a9c1b7404f954e00e432b88c700b2145421b882c801b032432e800d040a080c027803b0091002600b8009011501ae0408016801b15ac16f8691001a140c30685d1078500d60448003806a000a003c8b706e1000e003800280d309542df4023842a008a004c2150011013e10a804e809308540244055842a0152019c255006501160228002805709540154029842a00a2033c0b70005) (ReplayFast.packedGroup 3 0x9ca008c009002e0034023803b101600dc024400d8192005a005c0070dae000c0448009002e0bb428d87c10586025403382a10062048c44d822f18ea007402a4007800e000c02e8003001e001c07384f50a1606ec5048433002a088c12781b300f9001e00180410a160bb403980630ef1000e072800b000600ac0034003800600340ea800b007a1b5c0448d0b0c7a00440138023087e41f46fa85f320ea0cbc09b8437180a195a008c0030016005c044802d00b20202006c00b061a002c663800b005a005c040800b006a00fc39f8c85158a019401c400b81ca000c0058885001a3364008800d8016000c0ea8fe91a16)) (q (ReplayFast.packedGroup 2 0x10c00b8029095200641074003800a000c007800b000e01740014007800e1b5c00580030a36022400b80090a16012c242800d0042011c101856b0076140a005c00b000606ec00380e709ea282429580150066093c03e81ab034602aa005c0070006005c285803f08661b5c28d80890016004402d857d03b2) (ReplayFast.packedGroup 0 0x400180050dae3512002c001002e000c6a2808900e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27587 : (runProg 6 (evenMask 217) (s27587,get4 s27587 0) p27587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h38 h42 h44 h58 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27587 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4056 u76 76) u84 84),(R Z7740 u58 58),(R u1 Z3 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5009 u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2131 u106 106),(R Z5708 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3163 127),(R (R Z6686 u44 44) u58 58),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4520 u38 38),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u28 Z1398 28),(R Z5136 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2372 u38 38),(R Z5826 u124 124),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3319,(R Z6866 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z455,(R Z4766 u124 124),Z455,Z455⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5237 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6131,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,(R (R Z7081 u58 58) u85 85),Z3591,Z3591⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4904 u76 76) u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1897,(R Z5497 u124 124),Z1897,Z1897⟩,⟨Z2855,(R (R Z6532 u58 58) u94 94),Z2855,Z2855⟩,⟨Z3769,(R (R (R Z7472 u85 85) u104 104) u118 118),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4172,(R (R Z7780 u104 104) u118 118),(R u65 Z30 65)⟩,⟨(R u88 Z1162 88),(R Z5031 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2214 u44 44),(R Z5730 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6727 u70 70),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4608 u38 38),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u28 Z1414 28),(R Z5159 u38 38),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5863,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3373,(R (R Z6896 u44 44) u70 70),Z3373,Z3373⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4799,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1787,(R Z5257 u84 84),Z1787,Z1787⟩,⟨Z2655,(R Z6234 u85 85),Z2655,Z2655⟩,⟨Z3642,(R Z7155 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4926 u76 76) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1955,(R Z5542 u38 38),Z1955,Z1955⟩,⟨(R u113 Z2940 113),(R Z6564 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3829,Z7601,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z88,(R Z4213 u84 84),(R (R Z7818 u44 44) u104 104),Z88⟩,⟨Z1262,(R (R Z5054 u76 76) u124 124),Z1262,Z1262⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5764,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3251 127),(R (R Z6788 u44 44) u85 85),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4699,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1503,Z5187,Z1503,Z1503⟩,⟨Z2499,Z5995,Z2499,Z2499⟩,⟨Z3452,(R (R Z6986 u70 70) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u28 Z573 28),Z4848,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1819,(R (R Z5275 u84 84) u124 124),Z1819,Z1819⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6331 u44 44) u85 85),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3690,(R Z7330 u118 118),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4964 u76 76) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2022,Z5580,Z2022,Z2022⟩,⟨(R Z3016 u106 106),Z6608,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3876,(R Z7630 u118 118),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,(R Z4252 u84 84),(R Z7840 u118 118),Z141⟩,⟨(R u82 Z1323 82),(R Z5072 u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2342,(R Z5802 u38 38),Z2342,Z2342⟩,⟨(R u63 Z3268 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4742 u38 38) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5220 u84 84) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6038 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3519,(R (R (R Z7020 u70 70) u104 104) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z659 79),(R Z4872 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1858,(R (R Z5305 u84 84) u124 124),Z1858,Z1858⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6447 u58 58),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3735,(R (R Z7391 u44 44) u58 58),Z3735,Z3735⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4988 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2051 u38 38),Z5643,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u28 Z3089 28),(R (R Z6649 u58 58) u104 104),(R u28 Z3089 28),(R u28 Z3089 28)⟩,⟨Z3993,(R (R Z7714 u94 94) u104 104),Z3993,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4084 u76 76),(R (R Z7752 u104 104) u118 118),(R u1 Z8 1)⟩,⟨(R u28 Z990 28),(R Z5016 u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u42 Z2141 42),(R Z5715 u124 124),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3175,(R Z6696 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4544,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u28 Z1402 28),Z5140,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2382,Z5832,Z2382,Z2382⟩,⟨Z3324,(R Z6873 u58 58),Z3324,Z3324⟩⟩,⟨⟨(R u42 Z472 42),(R Z4771 u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1750,(R Z5243 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2622 113),(R Z6143 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3613,(R (R Z7123 u44 44) u94 94),Z3613,Z3613⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4910 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1905,(R Z5508 u124 124),Z1905,Z1905⟩,⟨Z2865,Z6540,Z2865,Z2865⟩,⟨Z3793,(R (R (R Z7481 u44 44) u85 85) u118 118),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4197 u84 84),(R (R Z7790 u44 44) u58 58),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5035 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2224,Z5743,Z2224,Z2224⟩,⟨(R u63 Z3232 63),(R Z6743 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4628,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1456,(R (R Z5163 u38 38) u124 124),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5869 u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3392,(R Z6929 u70 70),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z518 15),Z4816,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1797,(R Z5262 u84 84),Z1797,Z1797⟩,⟨Z2665,(R Z6276 u44 44),Z2665,Z2665⟩,⟨Z3661,(R Z7163 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4931 u76 76) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5550,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2952 113),(R Z6568 u58 58),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3854,Z7609,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4219 u38 38) u84 84),(R (R Z7824 u44 44) u104 104),(R u1 Z92 1)⟩,⟨Z1268,(R Z5059 u84 84),Z1268,Z1268⟩,⟨Z2300,Z5779,Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R Z6811 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z353,(R Z4716 u124 124),Z353,Z353⟩,⟨Z1510,(R Z5192 u124 124),Z1510,Z1510⟩,⟨(R Z2505 u104 104),(R Z6003 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3460,(R (R Z6996 u44 44) u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z619 15),Z4854,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1825,(R (R Z5282 u38 38) u84 84),Z1825,Z1825⟩,⟨(R u49 Z2706 49),(R (R Z6348 u58 58) u85 85),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3701,(R (R Z7352 u58 58) u94 94),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4970 u38 38) u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2028 u104 104),(R Z5584 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3023 63),Z6619,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3881,(R (R Z7690 u94 94) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z158,Z4348,(R (R Z7846 u44 44) u118 118),Z158⟩,⟨Z1341,Z5105,Z1341,Z1341⟩,⟨Z2347,(R Z5806 u38 38),Z2347,Z2347⟩,⟨(R u63 Z3272 63),(R Z6843 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4747 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1606,(R Z5224 u84 84),Z1606,Z1606⟩,⟨Z2541,(R Z6080 u70 70),Z2541,Z2541⟩,⟨Z3525,(R (R Z7027 u44 44) u70 70),Z3525,Z3525⟩⟩,⟨⟨Z676,Z4878,Z676,Z676⟩,⟨(R Z1865 u104 104),(R Z5309 u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6496 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3741,(R (R Z7397 u58 58) u118 118),Z3741,Z3741⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R (R Z4993 u38 38) u76 76),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2083,Z5653,Z2083,Z2083⟩,⟨(R u63 Z3127 63),(R Z6656 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z4007,(R (R Z7722 u58 58) u94 94),Z4007,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4112 u76 76),(R Z7760 u44 44),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R (R Z5021 u38 38) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),(R Z5720 u38 38),(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨Z3197,(R Z6703 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z201 1),Z4552,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1406 28),(R Z5148 u38 38),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2389,(R Z5837 u124 124),Z2389,Z2389⟩,⟨Z3328,(R (R Z6877 u44 44) u58 58),Z3328,Z3328⟩⟩,⟨⟨Z480,(R (R Z4775 u38 38) u84 84),Z480,Z480⟩,⟨(R Z1760 u106 106),(R Z5247 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2633 113),(R Z6151 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7130 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z730 15),(R Z4917 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,Z5521,Z1912,Z1912⟩,⟨(R Z2884 u24 24),Z6548,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3810,(R (R Z7581 u94 94) u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4203 u84 84),(R (R Z7798 u44 44) u104 104),(R u1 Z42 1)⟩,⟨(R u88 Z1228 88),(R (R Z5045 u76 76) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2237,(R Z5752 u124 124),Z2237,Z2237⟩,⟨(R u63 Z3238 63),(R Z6772 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4640,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1471,Z5169,Z1471,Z1471⟩,⟨Z2454,Z5903,Z2454,Z2454⟩,⟨Z3417,(R (R Z6943 u70 70) u85 85),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z550 79),Z4821,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1808,(R (R Z5266 u84 84) u124 124),Z1808,Z1808⟩,⟨Z2670,(R Z6291 u58 58),Z2670,Z2670⟩,⟨Z3668,(R Z7171 u58 58),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1978,(R (R Z5557 u38 38) u124 124),Z1978,Z1978⟩,⟨(R u113 Z2958 113),(R Z6584 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3861,(R (R Z7616 u104 104) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4237 u84 84),(R (R Z7829 u58 58) u104 104),(R u65 Z117 65)⟩,⟨(R Z1286 u81 81),(R Z5063 u84 84),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2319,(R Z5784 u124 124),Z2319,Z2319⟩,⟨(R u127 Z3259 127),(R Z6817 u58 58),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4733 u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1519,(R Z5211 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2518 49),(R Z6012 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3467,(R (R Z7008 u58 58) u70 70),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),Z4860,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1834,(R Z5289 u84 84),Z1834,Z1834⟩,⟨(R u113 Z2743 113),(R Z6423 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3708,(R Z7379 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u15 Z768 15),(R Z4976 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2037,Z5600,Z2037,Z2037⟩,⟨(R u63 Z3037 63),(R Z6631 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3885,(R (R Z7698 u94 94) u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z162,Z4368,(R (R Z7852 u58 58) u118 118),Z162⟩,⟨(R Z1388 u92 92),(R Z5113 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2352,(R Z5810 u38 38),Z2352,Z2352⟩,⟨(R u127 Z3293 127),(R Z6851 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4751 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1655 u92 92) u94 94),(R Z5229 u84 84),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u113 Z2569 113),(R (R Z6099 u58 58) u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3542,(R (R Z7034 u70 70) u118 118),Z3542,Z3542⟩⟩,⟨⟨Z690,Z4891,Z690,Z690⟩,⟨(R Z1870 u104 104),(R Z5429 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6512 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,(R (R Z7441 u85 85) u94 94),Z3759,Z3759⟩⟩,⟨⟨Z941,(R (R Z5000 u76 76) u124 124),Z941,Z941⟩,⟨(R u42 Z2089 42),Z5662,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3138 63),(R Z6671 u58 58),(R u63 Z3138 63),(R u63 Z3138 63)⟩,⟨Z4020,(R (R (R Z7726 u44 44) u58 58) u94 94),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4123 u84 84),(R Z7767 u58 58),(R u65 Z24 65)⟩,⟨Z1142,(R (R Z5026 u38 38) u76 76),Z1142,Z1142⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R Z5724 u38 38),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R Z3203 u58 58),(R Z6713 u70 70),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4592 u38 38),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u28 Z1410 28),Z5154,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2396 u106 106),Z5857,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3355,(R Z6882 u58 58),Z3355,Z3355⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4780 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1765,(R Z5253 u84 84),Z1765,Z1765⟩,⟨Z2645,(R Z6164 u118 118),Z2645,Z2645⟩,⟨Z3633,(R Z7147 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4922 u76 76) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1919,Z5532,Z1919,Z1919⟩,⟨Z2912,Z6556,Z2912,Z2912⟩,⟨Z3816,Z7594,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4208 u84 84),(R Z7803 u44 44),(R u65 Z65 65)⟩,⟨Z1256,(R Z5050 u76 76),Z1256,Z1256⟩,⟨Z2273,(R Z5758 u38 38),Z2273,Z2273⟩,⟨(R u63 Z3247 63),(R Z6778 u58 58),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4684,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5183,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2478,Z5943,Z2478,Z2478⟩,⟨Z3434,(R Z6968 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z557 79),Z4825,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1814,(R Z5271 u84 84),Z1814,Z1814⟩,⟨(R Z2694 u124 124),(R (R Z6323 u85 85) u104 104),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3684,Z7324,Z3684,Z3684⟩⟩,⟨⟨(R u79 Z754 79),(R Z4955 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2003,Z5573,Z2003,Z2003⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6599 u58 58),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z3868,(R Z7623 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4247 u84 84) u124 124),(R Z7834 u44 44),(R u65 Z128 65)⟩,⟨(R u28 Z1291 28),(R Z5068 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2329,(R Z5792 u38 38),Z2329,Z2329⟩,⟨Z3264,(R (R Z6832 u94 94) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u88 Z385 88),(R Z4738 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5216 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6024 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,(R (R Z7016 u70 70) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z648 79),(R Z4866 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1848,(R Z5300 u84 84),Z1848,Z1848⟩,⟨(R Z2774 u38 38),(R Z6432 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3718,(R Z7387 u58 58),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4982 u38 38) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2047,(R Z5608 u38 38),Z2047,Z2047⟩,⟨(R u127 Z3062 127),(R Z6639 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z3973 u76 76),(R (R Z7707 u44 44) u94 94),(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨Z166,Z4456,Z166,Z166⟩,⟨Z1393,(R Z5125 u124 124),Z1393,Z1393⟩,⟨(R u42 Z2360 42),(R (R Z5814 u38 38) u124 124),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3300 127),(R Z6862 u58 58),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4759 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5233 u84 84) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6112 u85 85),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3559,(R Z7067 u58 58),Z3559,Z3559⟩⟩,⟨⟨Z695,Z4897,Z695,Z695⟩,⟨(R Z1892 u38 38),(R Z5471 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6520 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3763,(R (R Z7454 u85 85) u104 104),Z3763,Z3763⟩⟩,⟨⟨Z963,(R Z5004 u76 76),Z963,Z963⟩,⟨Z2102,Z5694,Z2102,Z2102⟩,⟨(R u127 Z3152 127),(R Z6680 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4051 u76 76),(R (R (R Z7732 u58 58) u94 94) u118 118),(R Z4051 u76 76),(R Z4051 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4069 u76 76),(R Z7743 u44 44),(R u1 Z4 1)⟩,⟨(R u28 Z978 28),(R (R Z5010 u76 76) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2133 u106 106),Z5709,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3164 127),(R (R Z6687 u44 44) u58 58),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z189 u76 76),Z4524,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u28 Z1399 28),Z5137,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2376,Z5828,Z2376,Z2376⟩,⟨Z3320,(R (R Z6867 u104 104) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z459,Z4767,Z459,Z459⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5238 u38 38) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),Z6132,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3596,(R Z7118 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R Z720 u94 94),(R Z4906 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1899,(R Z5501 u124 124),Z1899,Z1899⟩,⟨Z2859,Z6535,Z2859,Z2859⟩,⟨Z3771,(R (R (R Z7473 u58 58) u85 85) u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4176,(R (R Z7781 u58 58) u104 104),(R u65 Z32 65)⟩,⟨(R Z1181 u85 85),(R Z5032 u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2217,Z5731,Z2217,Z2217⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z6730 u58 58) u70 70),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4612 u38 38),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u28 Z1415 28),(R Z5160 u38 38),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5864 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3375,(R Z6898 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z512,(R Z4811 u124 124),Z512,Z512⟩,⟨Z1788,(R Z5258 u84 84),Z1788,Z1788⟩,⟨Z2658,Z6242,Z2658,Z2658⟩,⟨Z3644,(R (R Z7156 u104 104) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4927 u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5547,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R Z6565 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3830,Z7602,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4215 u84 84),(R (R Z7821 u104 104) u118 118),(R u1 Z89 1)⟩,⟨Z1264,(R Z5055 u76 76),Z1264,Z1264⟩,⟨(R (R Z2293 u76 76) u124 124),Z5765,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3252 127),(R Z6790 u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4700,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1504,(R Z5188 u124 124),Z1504,Z1504⟩,⟨(R Z2501 u104 104),Z5996,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3455,(R (R (R Z6987 u44 44) u70 70) u94 94),Z3455,Z3455⟩⟩,⟨⟨(R u28 Z579 28),Z4849,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1821,(R Z5276 u84 84),Z1821,Z1821⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6332 u44 44) u85 85),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3691,(R Z7331 u58 58),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z761 15),(R Z4966 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2024 u104 104),Z5581,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6611 u44 44),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨Z3878,(R Z7631 u58 58),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z146,Z4320,(R Z7841 u58 58),Z146⟩,⟨Z1324,(R Z5100 u124 124),Z1324,Z1324⟩,⟨Z2343,(R Z5803 u38 38),Z2343,Z2343⟩,⟨(R u63 Z3269 63),(R (R Z6838 u58 58) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4743 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5221 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6062 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3521,(R (R (R Z7021 u58 58) u70 70) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z660 79),(R Z4873 u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1859,(R Z5306 u84 84),Z1859,Z1859⟩,⟨Z2806,(R Z6448 u58 58),Z2806,Z2806⟩,⟨Z3737,Z7392,Z3737,Z3737⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4989 u76 76) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2052 u38 38),(R Z5648 u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3092 u44 44) u58 58),(R (R Z6651 u58 58) u104 104),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩,⟨Z3995,(R (R Z7715 u94 94) u104 104),Z3995,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4088 u38 38) u76 76),(R (R Z7753 u58 58) u104 104),(R u1 Z9 1)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z5017 u76 76),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u42 Z2143 42),Z5716,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3177,(R Z6697 u58 58),Z3177,Z3177⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4545 u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u28 Z1403 28),Z5144,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2383,(R Z5833 u124 124),Z2383,Z2383⟩,⟨Z3325,(R Z6874 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R u42 Z474 42),(R Z4772 u84 84),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1751,(R Z5244 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2623 113),(R Z6144 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3614,(R Z7125 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z726 15),(R Z4911 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1906,Z5509,Z1906,Z1906⟩,⟨Z2871,(R Z6543 u104 104),Z2871,Z2871⟩,⟨Z3794,(R (R (R Z7482 u44 44) u58 58) u85 85),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4199 u84 84),(R Z7795 u58 58),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5042 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2229,(R Z5745 u124 124),Z2229,Z2229⟩,⟨(R u63 Z3233 63),Z6744,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4632,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1464,(R Z5164 u38 38),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5870,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,(R (R Z6931 u58 58) u70 70),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z519 15),(R Z4817 u38 38),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1798,(R Z5263 u84 84),Z1798,Z1798⟩,⟨Z2666,Z6280,Z2666,Z2666⟩,⟨Z3663,(R (R Z7165 u44 44) u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4932 u76 76) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5554 u38 38),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6575 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3858,(R Z7612 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4220 u38 38) u84 84),(R (R (R Z7825 u44 44) u104 104) u118 118),(R u1 Z104 1)⟩,⟨(R Z1282 u81 81),(R Z5060 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2316,Z5780,Z2316,Z2316⟩,⟨(R u127 Z3256 127),Z6812,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z354,Z4720,Z354,Z354⟩,⟨Z1512,(R Z5208 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2510 49),(R Z6004 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,(R (R Z7000 u58 58) u70 70),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z621 15),(R Z4857 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1828,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2707 49),(R Z6408 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3703,(R Z7361 u58 58),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z765 15),(R Z4973 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2029,(R Z5586 u124 124),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z6624 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3882,(R (R Z7692 u44 44) u94 94),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z159,Z4352,(R (R Z7847 u44 44) u58 58),Z159⟩,⟨(R u28 Z1343 28),Z5110,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2348,(R Z5807 u38 38),Z2348,Z2348⟩,⟨(R u63 Z3273 63),Z6845,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4748 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u28 Z1618 28),(R Z5225 u84 84),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u49 Z2542 49),(R (R Z6082 u44 44) u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3536,(R (R (R Z7030 u44 44) u58 58) u70 70),Z3536,Z3536⟩⟩,⟨⟨Z682,Z4879,Z682,Z682⟩,⟨(R Z1866 u104 104),(R (R Z5310 u84 84) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6505 u94 94) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3746,(R (R Z7422 u58 58) u85 85),Z3746,Z3746⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4997 u76 76),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u42 Z2084 42),(R Z5654 u38 38),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3128 63),Z6660,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z4008,(R (R Z7723 u44 44) u94 94),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4116 u76 76) u124 124),(R (R Z7761 u44 44) u118 118),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),(R (R Z5023 u38 38) u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u42 Z2158 42) u44 44),(R Z5721 u38 38),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R Z3198 u58 58),(R Z6707 u58 58),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u1 Z211 1),Z4560,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u28 Z1407 28),Z5149,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2390,Z5853,Z2390,Z2390⟩,⟨Z3351,Z6878,Z3351,Z3351⟩⟩,⟨⟨Z491,(R Z4776 u84 84),Z491,Z491⟩,⟨Z1761,(R Z5248 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2634 113),(R Z6152 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R Z7136 u58 58),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z731 15),(R Z4918 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,Z5522,Z1913,Z1913⟩,⟨(R u88 Z2892 88),(R Z6551 u44 44),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3811,(R (R Z7587 u58 58) u94 94),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4204 u84 84),(R Z7799 u104 104),(R u1 Z44 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5047 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2238,(R Z5753 u38 38),Z2238,Z2238⟩,⟨(R u63 Z3239 63),(R Z6774 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4648,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1473,(R Z5170 u124 124),Z1473,Z1473⟩,⟨(R Z2475 u44 44),(R Z5911 u94 94),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3418,(R (R Z6964 u70 70) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z551 79),Z4822,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1809,(R Z5267 u84 84),Z1809,Z1809⟩,⟨Z2671,(R Z6292 u58 58),Z2671,Z2671⟩,⟨Z3670,(R (R Z7172 u58 58) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4936 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1989,(R Z5558 u38 38),Z1989,Z1989⟩,⟨Z2961,Z6588,Z2961,Z2961⟩,⟨Z3862,(R (R Z7617 u58 58) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4239 u84 84),(R (R Z7830 u104 104) u118 118),(R u65 Z118 65)⟩,⟨(R Z1287 u81 81),(R (R Z5064 u38 38) u84 84),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2326,Z5785,Z2326,Z2326⟩,⟨(R u127 Z3260 127),(R Z6829 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4734 u76 76) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1521 u22 22),(R Z5212 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2524 49),Z6016,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,(R (R Z7009 u70 70) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z645 79),Z4863,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1837,(R (R Z5290 u84 84) u124 124),Z1837,Z1837⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6424 u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3710,(R Z7380 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4977 u76 76) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2038,Z5603,Z2038,Z2038⟩,⟨(R u127 Z3056 127),(R Z6632 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3886,(R (R Z7700 u44 44) u94 94),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z163,(R Z4436 u38 38),Z163,Z163⟩,⟨(R Z1389 u92 92),Z5114,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u42 Z2354 42),(R Z5811 u38 38),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3294 127),Z6853,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4754,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1659,(R Z5230 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R (R Z6100 u58 58) u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3543,(R (R Z7035 u58 58) u70 70),Z3543,Z3543⟩⟩,⟨⟨Z691,Z4894,Z691,Z691⟩,⟨Z1871,Z5431,Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R (R Z6514 u44 44) u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3760,(R (R Z7446 u85 85) u104 104),Z3760,Z3760⟩⟩,⟨⟨Z960,(R Z5001 u76 76),Z960,Z960⟩,⟨(R u42 Z2093 42),(R Z5663 u38 38),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u63 Z3139 63),(R Z6672 u58 58),(R u63 Z3139 63),(R u63 Z3139 63)⟩,⟨Z4028,(R Z7727 u94 94),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4124 u84 84),(R (R Z7768 u58 58) u118 118),(R u65 Z25 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5027 u38 38) u76 76) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z5726,Z2189,Z2189⟩,⟨Z3209,(R (R Z6720 u70 70) u94 94),Z3209,Z3209⟩⟩,⟨⟨Z249,(R Z4600 u38 38),Z249,Z249⟩,⟨(R u28 Z1411 28),(R Z5155 u124 124),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R Z2397 u106 106),(R Z5858 u124 124),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3357,(R (R Z6883 u58 58) u118 118),Z3357,Z3357⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4781 u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1782,(R Z5254 u84 84),Z1782,Z1782⟩,⟨Z2647,(R Z6166 u58 58),Z2647,Z2647⟩,⟨Z3635,(R Z7151 u58 58),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4923 u76 76) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1920,Z5534,Z1920,Z1920⟩,⟨(R u49 Z2927 49),Z6559,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3817,(R Z7596 u58 58),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4209 u84 84),(R Z7809 u44 44),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1257,(R Z5051 u76 76),Z1257,Z1257⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5759 u38 38) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3248 127),(R (R Z6782 u85 85) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4692,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1496 u94 94),Z5184,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2479 u44 44),(R Z5951 u58 58),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3437,(R (R Z6970 u58 58) u70 70),Z3437,Z3437⟩⟩,⟨⟨(R Z562 u76 76),Z4827,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1815,(R Z5272 u84 84),Z1815,Z1815⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6324 u85 85) u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3686,(R Z7325 u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4957 u38 38) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2015,(R Z5575 u124 124),Z2015,Z2015⟩,⟨(R Z3013 u124 124),(R Z6600 u58 58),(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z3873,(R (R Z7626 u44 44) u58 58),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4248 u84 84) u124 124),(R (R Z7835 u44 44) u118 118),(R u65 Z129 65)⟩,⟨Z1294,(R Z5069 u84 84),Z1294,Z1294⟩,⟨Z2330,(R Z5793 u38 38),Z2330,Z2330⟩,⟨(R u63 Z3265 63),(R (R Z6834 u44 44) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4739 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5217 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6027 u58 58),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3506,(R (R (R Z7017 u44 44) u70 70) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z656 79),Z4867,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1852,(R (R Z5301 u84 84) u124 124),Z1852,Z1852⟩,⟨(R (R Z2776 u22 22) u38 38),Z6439,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3719,(R Z7388 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z793 79),(R Z4985 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2048,Z5612,Z2048,Z2048⟩,⟨(R u127 Z3063 127),(R Z6640 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z3975 u76 76),(R Z7709 u94 94),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨Z167,Z4460,Z167,Z167⟩,⟨(R u28 Z1395 28),Z5126,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u42 Z2361 42),(R (R Z5816 u38 38) u124 124),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R Z3316 u124 124),(R Z6863 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4760,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5234 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6120,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3561,(R (R Z7071 u85 85) u94 94),Z3561,Z3561⟩⟩,⟨⟨Z704,Z4898,Z704,Z704⟩,⟨(R Z1893 u38 38),Z5472,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6521 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3764,(R (R Z7468 u85 85) u104 104),Z3764,Z3764⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5006 u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2109,(R Z5703 u124 124),Z2109,Z2109⟩,⟨(R u127 Z3153 127),(R (R Z6682 u44 44) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R Z4052 u76 76),(R Z7734 u104 104),(R Z4052 u76 76),(R Z4052 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4071 u76 76),(R (R Z7749 u44 44) u104 104),(R u1 Z5 1)⟩,⟨(R u28 Z979 28),(R Z5011 u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2134 u106 106),Z5712,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z6688 u44 44) u58 58),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z190 u84 84),Z4536,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u28 Z1400 28),Z5138,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2377,Z5829,Z2377,Z2377⟩,⟨Z3321,(R (R Z6868 u58 58) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u42 Z463 42),(R Z4769 u84 84),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1712,(R Z5239 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6136,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3598,(R Z7119 u94 94),Z3598,Z3598⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4908 u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1900,(R Z5504 u124 124),Z1900,Z1900⟩,⟨Z2860,Z6536,Z2860,Z2860⟩,⟨Z3773,(R (R Z7479 u44 44) u85 85),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4180,(R Z7788 u44 44),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5033 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2218,Z5738,Z2218,Z2218⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6737 u94 94),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4616 u38 38) u124 124),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1447,(R Z5161 u38 38),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5865,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3378,(R (R Z6900 u58 58) u70 70),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z513 15),Z4813,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1789,(R (R Z5259 u38 38) u84 84),Z1789,Z1789⟩,⟨Z2661,(R Z6250 u94 94),Z2661,Z2661⟩,⟨Z3645,(R (R Z7157 u58 58) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5548,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2946 113),(R Z6566 u58 58),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3831,(R Z7603 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4216 u84 84),(R (R Z7822 u58 58) u104 104),(R u1 Z90 1)⟩,⟨Z1265,(R (R Z5056 u76 76) u124 124),Z1265,Z1265⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5774,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3253 127),(R Z6807 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4708,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1506,Z5189,Z1506,Z1506⟩,⟨(R Z2502 u104 104),Z5999,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3456,(R (R Z6989 u70 70) u94 94),Z3456,Z3456⟩⟩,⟨⟨(R Z587 u44 44),(R Z4850 u38 38),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1822,(R (R Z5277 u38 38) u84 84),Z1822,Z1822⟩,⟨Z2700,(R Z6336 u85 85),Z2700,Z2700⟩,⟨Z3692,(R (R Z7346 u94 94) u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u15 Z762 15),(R Z4968 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2025 u104 104),(R Z5582 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,(R Z6612 u44 44),Z3018,Z3018⟩,⟨Z3879,(R (R Z7632 u58 58) u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z147,(R Z4336 u38 38),(R (R Z7844 u44 44) u118 118),Z147⟩,⟨(R u82 Z1334 82),Z5103,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2344,(R Z5804 u38 38),Z2344,Z2344⟩,⟨(R u63 Z3270 63),Z6839,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4745 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5222 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6064 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3522,(R (R Z7022 u44 44) u70 70),Z3522,Z3522⟩⟩,⟨⟨Z669,(R (R Z4874 u38 38) u124 124),Z669,Z669⟩,⟨Z1860,(R Z5307 u84 84),Z1860,Z1860⟩,⟨(R u63 Z2808 63),(R Z6494 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3738,(R Z7395 u118 118),Z3738,Z3738⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4990 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2053 u38 38),(R Z5650 u124 124),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3124,(R (R Z6652 u58 58) u104 104),Z3124,Z3124⟩,⟨Z4000,(R (R (R Z7716 u94 94) u104 104) u118 118),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4104 u76 76),(R Z7754 u44 44),(R u1 Z12 1)⟩,⟨Z1038,(R Z5018 u76 76),Z1038,Z1038⟩,⟨(R u42 Z2145 42),(R Z5717 u38 38),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3186,(R Z6699 u58 58),Z3186,Z3186⟩⟩,⟨⟨Z194,(R Z4547 u124 124),Z194,Z194⟩,⟨(R u28 Z1404 28),(R Z5146 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2384,(R Z5835 u124 124),Z2384,Z2384⟩,⟨Z3326,(R Z6875 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u42 Z475 42),(R Z4773 u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1754,(R (R Z5245 u84 84) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2624 113),Z6148,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3615,(R (R Z7126 u94 94) u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4912 u38 38) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1907,Z5517,Z1907,Z1907⟩,⟨(R Z2881 u24 24),(R Z6544 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3795,(R (R Z7487 u58 58) u85 85),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4200 u84 84),(R (R Z7796 u58 58) u118 118),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5043 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2235,(R Z5748 u124 124),Z2235,Z2235⟩,⟨(R u63 Z3235 63),(R Z6747 u58 58),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4636,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1465,Z5167,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5871 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3397,(R (R (R Z6939 u70 70) u85 85) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z524 15),Z4818,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1799,(R Z5264 u84 84),Z1799,Z1799⟩,⟨Z2667,(R Z6288 u118 118),Z2667,Z2667⟩,⟨Z3665,(R (R Z7166 u44 44) u58 58),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4933 u76 76) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5555 u38 38),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2955 113),(R Z6576 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3859,(R (R Z7613 u44 44) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4232 u84 84),(R (R (R Z7826 u44 44) u58 58) u104 104),(R u65 Z115 65)⟩,⟨(R Z1283 u81 81),(R Z5061 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2317,(R Z5781 u124 124),Z2317,Z2317⟩,⟨(R u127 Z3257 127),Z6814,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z366,(R Z4724 u124 124),Z366,Z366⟩,⟨Z1513,(R Z5209 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2511 49),Z6008,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3464,(R (R Z7002 u70 70) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z622 15),Z4858,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1830,(R Z5287 u84 84),Z1830,Z1830⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,(R Z7365 u44 44),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z766 15),(R Z4974 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2035,Z5587,Z2035,Z2035⟩,⟨(R u63 Z3025 63),(R Z6627 u58 58),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3883,(R Z7694 u94 94),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z160,Z4356,(R (R (R Z7848 u44 44) u58 58) u118 118),Z160⟩,⟨Z1356,Z5111,Z1356,Z1356⟩,⟨(R u42 Z2349 42),(R Z5808 u38 38),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3274 63),(R Z6847 u58 58),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4749 u76 76) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u28 Z1619 28),(R (R Z5226 u38 38) u84 84),(R u28 Z1619 28),(R u28 Z1619 28)⟩,⟨(R u49 Z2544 49),(R (R Z6084 u44 44) u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3539,(R Z7031 u70 70),Z3539,Z3539⟩⟩,⟨⟨Z688,Z4880,Z688,Z688⟩,⟨(R Z1867 u104 104),(R Z5311 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6507 u94 94) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,(R (R (R Z7437 u85 85) u94 94) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z917,(R Z4998 u76 76),Z917,Z917⟩,⟨(R u42 Z2086 42),Z5655,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3136 63),Z6663,(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨Z4012,(R (R Z7724 u44 44) u94 94),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4120 u76 76),(R (R Z7762 u44 44) u58 58),(R u65 Z21 65)⟩,⟨Z1129,(R (R Z5024 u38 38) u76 76),Z1129,Z1129⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R Z5722 u38 38),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R Z3199 u58 58),(R (R Z6711 u58 58) u118 118),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u1 Z213 1),Z4580,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1408 28),Z5152,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2394,Z5854,Z2394,Z2394⟩,⟨Z3352,(R Z6880 u58 58),Z3352,Z3352⟩⟩,⟨⟨Z502,(R Z4778 u84 84),Z502,Z502⟩,⟨(R Z1762 u106 106),(R Z5250 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2635 113),Z6156,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7144 u58 58),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4919 u76 76) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1917,Z5528,Z1917,Z1917⟩,⟨(R u88 Z2903 88),(R Z6552 u44 44),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3813,(R Z7590 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4205 u84 84),(R (R Z7801 u104 104) u118 118),(R u65 Z63 65)⟩,⟨Z1235,(R Z5048 u76 76),Z1235,Z1235⟩,⟨Z2240,(R Z5756 u38 38),Z2240,Z2240⟩,⟨(R u63 Z3241 63),Z6775,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4676,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1492,Z5178,Z1492,Z1492⟩,⟨(R Z2476 u44 44),Z5915,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3420,(R Z6965 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z555 79),Z4823,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1812,(R (R Z5268 u38 38) u84 84),Z1812,Z1812⟩,⟨Z2679,(R Z6310 u85 85),Z2679,Z2679⟩,⟨Z3680,(R (R Z7300 u85 85) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z752 79),(R Z4952 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2001,Z5562,Z2001,Z2001⟩,⟨Z2998,Z6591,Z2998,Z2998⟩,⟨Z3863,Z7619,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4240 u84 84),(R (R Z7831 u58 58) u104 104),(R u65 Z126 65)⟩,⟨Z1288,(R Z5065 u84 84),Z1288,Z1288⟩,⟨Z2327,(R Z5786 u124 124),Z2327,Z2327⟩,⟨(R u127 Z3261 127),(R Z6830 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4736 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1525 u22 22),(R (R Z5213 u38 38) u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2525 113),Z6019,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,(R Z7013 u70 70),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z646 79),Z4864,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1846,(R Z5291 u84 84),Z1846,Z1846⟩,⟨Z2755,(R Z6430 u44 44),Z2755,Z2755⟩,⟨Z3713,(R (R Z7381 u104 104) u118 118),Z3713,Z3713⟩⟩,⟨⟨(R u79 Z787 79),(R Z4979 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2039,(R Z5606 u124 124),Z2039,Z2039⟩,⟨(R u127 Z3057 127),(R (R Z6635 u44 44) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3950,(R Z7702 u94 94),Z3950,Z3950⟩⟩⟩,⟨⟨⟨Z164,Z4440,Z164,Z164⟩,⟨(R Z1390 u92 92),Z5115,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u42 Z2355 42),(R (R Z5812 u38 38) u124 124),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3298 127),(R Z6855 u58 58),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5231 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6106,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3553,(R (R (R Z7036 u58 58) u70 70) u118 118),Z3553,Z3553⟩⟩,⟨⟨Z693,Z4895,Z693,Z693⟩,⟨Z1885,Z5443,Z1885,Z1885⟩,⟨(R u127 Z2841 127),(R (R Z6516 u44 44) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3761,(R (R Z7448 u44 44) u85 85),Z3761,Z3761⟩⟩,⟨⟨Z961,(R Z5002 u76 76),Z961,Z961⟩,⟨Z2095,Z5671,Z2095,Z2095⟩,⟨(R u63 Z3140 63),(R Z6676 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z4032,(R (R Z7730 u94 94) u118 118),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4156 u38 38),(R (R Z7777 u44 44) u104 104),(R u65 Z27 65)⟩,⟨(R Z1154 u24 24),(R (R Z5028 u38 38) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2210 u44 44),Z5727,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3215,(R (R Z6724 u70 70) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z258,(R Z4601 u38 38),Z258,Z258⟩,⟨(R u28 Z1412 28),Z5156,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R Z2400 u106 106),Z5859,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3359,(R (R Z6890 u70 70) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4782 u84 84) u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1783,(R Z5255 u84 84),Z1783,Z1783⟩,⟨Z2652,(R Z6167 u58 58),Z2652,Z2652⟩,⟨Z3639,(R (R Z7153 u44 44) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4924 u76 76) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1922,(R Z5540 u124 124),Z1922,Z1922⟩,⟨(R u49 Z2930 49),(R Z6562 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3823,Z7597,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4211 u84 84),(R (R Z7810 u44 44) u118 118),(R u65 Z70 65)⟩,⟨Z1259,(R (R Z5052 u76 76) u124 124),Z1259,Z1259⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5760 u38 38),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3249 127),(R Z6783 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4696,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5185 u124 124),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2492,Z5960,Z2492,Z2492⟩,⟨Z3439,(R (R Z6982 u70 70) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z567,(R Z4836 u124 124),Z567,Z567⟩,⟨Z1817,(R Z5273 u84 84),Z1817,Z1817⟩,⟨(R Z2696 u84 84),(R Z6328 u85 85),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3688,Z7328,Z3688,Z3688⟩⟩,⟨⟨(R u79 Z757 79),(R Z4962 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2016,Z5577,Z2016,Z2016⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z6603 u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨Z3874,Z7627,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4249 u84 84),(R (R Z7836 u44 44) u58 58),(R u65 Z130 65)⟩,⟨(R u28 Z1300 28),(R Z5070 u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2338,(R (R Z5794 u38 38) u124 124),Z2338,Z2338⟩,⟨(R u63 Z3266 63),(R Z6835 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4740 u76 76),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5218 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6028 u58 58),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3510,(R (R Z7018 u70 70) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z657 79),(R Z4868 u38 38),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1853,(R Z5303 u84 84),Z1853,Z1853⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6444 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3722,(R Z7389 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z794 79),(R Z4986 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2049,(R Z5621 u38 38),Z2049,Z2049⟩,⟨(R Z3068 u124 124),(R Z6643 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩,⟨(R Z3976 u76 76),(R (R Z7712 u94 94) u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨Z174,Z4468,Z174,Z174⟩,⟨(R u28 Z1396 28),Z5127,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2364,Z5823,Z2364,Z2364⟩,⟨Z3317,(R (R Z6864 u44 44) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z450 65),Z4764,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5235 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R Z6127 u94 94),Z2594,Z2594⟩,⟨Z3587,(R (R Z7075 u85 85) u104 104),Z3587,Z3587⟩⟩,⟨⟨Z710,(R Z4899 u124 124),Z710,Z710⟩,⟨(R Z1894 u38 38),(R (R Z5479 u38 38) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6523 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3765,(R (R (R Z7469 u44 44) u85 85) u104 104),Z3765,Z3765⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5007 u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2125,(R Z5705 u124 124),Z2125,Z2125⟩,⟨(R u127 Z3154 127),(R (R Z6683 u44 44) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R (R Z4053 u76 76) u84 84),(R Z7736 u44 44),(R (R Z4053 u76 76) u84 84),(R (R Z4053 u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4080 u76 76),(R Z7751 u104 104),(R u1 Z7 1)⟩,⟨Z980,(R (R Z5012 u38 38) u76 76),Z980,Z980⟩,⟨Z2135,Z5714,Z2135,Z2135⟩,⟨(R u127 Z3166 127),Z6691,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4540,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u28 Z1401 28),(R Z5139 u38 38),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2378,(R Z5830 u124 124),Z2378,Z2378⟩,⟨Z3323,Z6870,Z3323,Z3323⟩⟩,⟨⟨Z471,(R Z4770 u84 84),Z471,Z471⟩,⟨(R Z1735 u38 38),(R Z5242 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2621 113),Z6140,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3602,(R (R Z7121 u94 94) u104 104),Z3602,Z3602⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4909 u76 76),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1901,(R Z5506 u124 124),Z1901,Z1901⟩,⟨Z2862,Z6539,Z2862,Z2862⟩,⟨Z3774,(R (R Z7480 u44 44) u85 85),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z35,Z4188,(R (R Z7789 u44 44) u118 118),Z35⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5034 u76 76) u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2223,(R Z5741 u124 124),Z2223,Z2223⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6741 u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4620 u38 38),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1452,(R Z5162 u38 38),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5866 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3380,(R (R Z6925 u70 70) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z517 15),Z4815,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1796,(R Z5260 u84 84),Z1796,Z1796⟩,⟨Z2664,Z6256,Z2664,Z2664⟩,⟨Z3647,(R Z7162 u58 58),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4929 u76 76) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5549 u124 124),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u113 Z2947 113),(R Z6567 u58 58),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3832,(R Z7604 u58 58),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4217 u38 38) u84 84),(R (R Z7823 u44 44) u104 104),(R u1 Z91 1)⟩,⟨Z1267,(R Z5058 u84 84),Z1267,Z1267⟩,⟨Z2295,Z5775,Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z6808,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z349,Z4712,Z349,Z349⟩,⟨Z1507,(R Z5190 u124 124),Z1507,Z1507⟩,⟨(R Z2504 u104 104),Z6000,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3458,(R (R Z6994 u70 70) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z618,Z4853,Z618,Z618⟩,⟨Z1824,(R (R Z5281 u38 38) u84 84),Z1824,Z1824⟩,⟨(R u49 Z2705 49),(R (R Z6347 u58 58) u85 85),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3696,(R Z7350 u94 94),Z3696,Z3696⟩⟩,⟨⟨(R u15 Z763 15),(R Z4969 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2027 u104 104),Z5583,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3019 63),Z6616,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3880,(R Z7688 u94 94),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z152,Z4340,(R (R Z7845 u44 44) u58 58),Z152⟩,⟨(R (R Z1337 u92 92) u94 94),Z5104,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2345,(R (R Z5805 u38 38) u124 124),Z2345,Z2345⟩,⟨(R u63 Z3271 63),(R Z6841 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4746 u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5223 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6075 u70 70) u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3524,(R (R Z7026 u58 58) u70 70),Z3524,Z3524⟩⟩,⟨⟨Z671,Z4877,Z671,Z671⟩,⟨Z1864,(R (R Z5308 u84 84) u124 124),Z1864,Z1864⟩,⟨(R u63 Z2811 63),(R Z6495 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3739,(R Z7396 u58 58),Z3739,Z3739⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z4991 u76 76),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R Z2054 u38 38),(R Z5652 u124 124),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z3125 63),(R Z6655 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z4005,(R (R (R Z7717 u58 58) u94 94) u104 104),Z4005,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u76 76),(R Z7758 u58 58),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R (R Z5019 u76 76) u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2154 42),(R Z5719 u38 38),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3192,(R Z6700 u58 58),Z3192,Z3192⟩⟩,⟨⟨(R u1 Z200 1),(R Z4548 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1405 28),Z5147,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2388,Z5836,Z2388,Z2388⟩,⟨Z3327,(R (R Z6876 u44 44) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u42 Z478 42),(R Z4774 u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R Z1759 u106 106),(R Z5246 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2632 113),(R Z6150 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,(R (R Z7127 u58 58) u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z728 15),(R Z4913 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,Z5518,Z1911,Z1911⟩,⟨(R Z2883 u24 24),Z6547,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3799,(R (R (R Z7488 u58 58) u85 85) u118 118),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4201 u84 84),(R Z7797 u104 104),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5044 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2236,(R Z5750 u124 124),Z2236,Z2236⟩,⟨(R u63 Z3237 63),(R Z6768 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4637,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1470,Z5168,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5872 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3399,(R (R (R Z6941 u44 44) u70 70) u85 85),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z531 15),Z4820,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1800,(R Z5265 u84 84),Z1800,Z1800⟩,⟨Z2668,(R Z6290 u58 58),Z2668,Z2668⟩,⟨Z3666,(R Z7169 u58 58),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4934 u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,(R Z5556 u38 38),Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3860,(R Z7615 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4236 u84 84),(R (R Z7828 u104 104) u118 118),(R u65 Z116 65)⟩,⟨(R Z1285 u81 81),(R Z5062 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2318,Z5783,Z2318,Z2318⟩,⟨(R u127 Z3258 127),Z6815,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4728,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1516,(R Z5210 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2514 49),(R Z6011 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R Z7006 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z630 15),(R Z4859 u38 38),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1831,(R Z5288 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2738 113),Z6412,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3707,(R (R Z7378 u44 44) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u15 Z767 15),(R Z4975 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2036,(R Z5599 u38 38),Z2036,Z2036⟩,⟨(R u63 Z3031 63),(R Z6628 u58 58),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3884,(R (R Z7696 u58 58) u94 94),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z161,Z4360,(R Z7850 u58 58),Z161⟩,⟨Z1382,Z5112,Z1382,Z1382⟩,⟨Z2351,(R (R Z5809 u38 38) u124 124),Z2351,Z2351⟩,⟨(R u127 Z3292 127),(R Z6849 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4750 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1630 u24 24),(R Z5227 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6088 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3540,(R (R Z7033 u58 58) u70 70),Z3540,Z3540⟩⟩,⟨⟨Z689,(R Z4881 u124 124),Z689,Z689⟩,⟨(R Z1869 u104 104),(R (R Z5312 u84 84) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6508 u94 94) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,(R (R (R Z7439 u44 44) u85 85) u94 94),Z3758,Z3758⟩⟩,⟨⟨Z922,(R Z4999 u76 76),Z922,Z922⟩,⟨(R u42 Z2087 42),(R Z5661 u124 124),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z3137 63),(R Z6668 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨(R Z4016 u38 38),(R (R (R Z7725 u44 44) u94 94) u118 118),(R Z4016 u38 38),(R Z4016 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4121 u84 84),(R Z7765 u58 58),(R u65 Z23 65)⟩,⟨Z1141,(R (R Z5025 u38 38) u76 76),Z1141,Z1141⟩,⟨(R (R u42 Z2161 42) u58 58),(R (R Z5723 u38 38) u124 124),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R Z3200 u58 58),(R (R Z6712 u58 58) u118 118),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4584 u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u28 Z1409 28),Z5153,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2395 u106 106),(R Z5855 u124 124),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3353,(R Z6881 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R Z506 u76 76),(R Z4779 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1763 u106 106),(R Z5252 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2636 113),Z6159,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R Z7145 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z733 15),(R Z4920 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1918,Z5531,Z1918,Z1918⟩,⟨(R (R Z2906 u104 104) u118 118),Z6555,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3814,(R Z7592 u44 44),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4207 u84 84),(R (R Z7802 u58 58) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1254,(R (R Z5049 u76 76) u124 124),Z1254,Z1254⟩,⟨Z2241,(R Z5757 u38 38),Z2241,Z2241⟩,⟨(R u63 Z3242 63),(R Z6777 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4680,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5179,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2477 u44 44),Z5931,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3433,(R (R Z6966 u44 44) u70 70),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z556 79),(R Z4824 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1813,(R Z5269 u84 84),Z1813,Z1813⟩,⟨Z2685,(R Z6312 u85 85),Z2685,Z2685⟩,⟨Z3682,(R (R Z7306 u58 58) u85 85),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z753 79),(R Z4953 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2002,Z5563,Z2002,Z2002⟩,⟨Z3009,(R Z6596 u118 118),Z3009,Z3009⟩,⟨Z3866,(R Z7621 u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4245 u84 84) u124 124),(R (R (R Z7832 u58 58) u104 104) u118 118),(R u65 Z127 65)⟩,⟨(R u28 Z1289 28),(R Z5067 u84 84),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2328,(R Z5788 u124 124),Z2328,Z2328⟩,⟨(R u127 Z3263 127),(R Z6831 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4737 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1553,(R Z5214 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2526 113),(R Z6023 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3501,(R (R Z7015 u58 58) u70 70),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z647 79),Z4865,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1847,(R Z5299 u84 84),Z1847,Z1847⟩,⟨Z2764,(R Z6431 u44 44),Z2764,Z2764⟩,⟨Z3716,(R (R Z7382 u58 58) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z788 79),(R Z4980 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2040,Z5607,Z2040,Z2040⟩,⟨(R u127 Z3061 127),(R (R Z6636 u44 44) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3954,(R (R Z7705 u94 94) u104 104),Z3954,Z3954⟩⟩⟩,⟨⟨⟨Z165,Z4452,Z165,Z165⟩,⟨(R Z1392 u92 92),Z5116,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2358,(R Z5813 u38 38),Z2358,Z2358⟩,⟨(R u127 Z3299 127),(R Z6858 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4757,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5232 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6108,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3557,(R Z7061 u104 104),Z3557,Z3557⟩⟩,⟨⟨Z694,(R Z4896 u124 124),Z694,Z694⟩,⟨Z1886,(R Z5462 u124 124),Z1886,Z1886⟩,⟨(R u127 Z2846 127),(R Z6519 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3762,(R Z7450 u85 85),Z3762,Z3762⟩⟩,⟨⟨Z962,(R (R Z5003 u38 38) u76 76),Z962,Z962⟩,⟨Z2096,(R (R Z5678 u38 38) u124 124),Z2096,Z2096⟩,⟨(R u127 Z3151 127),(R Z6679 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4049 u76 76),(R (R Z7731 u58 58) u94 94),(R Z4049 u76 76),(R Z4049 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4160,(R Z7779 u104 104),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),(R Z5030 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2212 u44 44),Z5729,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3224 u118 118),(R (R Z6726 u44 44) u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4604 u38 38),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u28 Z1413 28),(R Z5157 u38 38),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2401,(R Z5860 u124 124),Z2401,Z2401⟩,⟨Z3372,(R (R Z6894 u70 70) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z510 u106 106),(R Z4783 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1786,(R (R Z5256 u84 84) u124 124),Z1786,Z1786⟩,⟨Z2653,(R Z6168 u58 58),Z2653,Z2653⟩,⟨Z3641,(R Z7154 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4925 u76 76) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,Z5541,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6563 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3826,(R Z7598 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4212 u84 84),(R (R Z7811 u44 44) u58 58),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1260,(R Z5053 u76 76),Z1260,Z1260⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5763,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3250 127),(R (R Z6786 u85 85) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4697,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1501,Z5186,Z1501,Z1501⟩,⟨Z2493,Z5991,Z2493,Z2493⟩,⟨Z3451,(R (R (R Z6985 u70 70) u94 94) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u28 Z568 28),Z4838,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1818,(R Z5274 u84 84),Z1818,Z1818⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z6330 u44 44) u85 85),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3689,Z7329,Z3689,Z3689⟩⟩,⟨⟨(R u15 Z759 15),(R Z4963 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2019,(R Z5579 u124 124),Z2019,Z2019⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6604 u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨Z3875,(R Z7628 u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z139,(R Z4251 u84 84),(R Z7839 u58 58),Z139⟩,⟨(R u82 Z1322 82),(R (R Z5071 u84 84) u124 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2340,(R Z5795 u38 38),Z2340,Z2340⟩,⟨(R u63 Z3267 63),(R Z6836 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z406,(R Z4741 u76 76),Z406,Z406⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5219 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6032 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,(R (R Z7019 u70 70) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z658 79),(R Z4871 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1854,(R Z5304 u84 84),Z1854,Z1854⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6446 u58 58),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3733,(R (R Z7390 u44 44) u118 118),Z3733,Z3733⟩⟩,⟨⟨(R Z810 u76 76),(R Z4987 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2050,(R (R Z5623 u38 38) u124 124),Z2050,Z2050⟩,⟨(R u28 Z3080 28),(R (R Z6647 u104 104) u118 118),(R u28 Z3080 28),(R u28 Z3080 28)⟩,⟨Z3992,(R (R (R Z7713 u44 44) u94 94) u104 104),Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z180,Z4516,Z180,Z180⟩,⟨(R u28 Z1397 28),Z5128,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u42 Z2367 42),Z5825,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3318,(R Z6865 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z452 65),Z4765,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5236 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6128 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,(R (R Z7077 u44 44) u85 85),Z3589,Z3589⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4901 u124 124),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1896 u38 38),(R Z5486 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),(R (R Z6531 u58 58) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3767,(R (R Z7471 u85 85) u104 104),Z3767,Z3767⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5008 u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2130 u106 106),(R Z5707 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z6684 u44 44) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R (R Z4055 u76 76) u84 84),Z7738,(R (R Z4055 u76 76) u84 84),(R (R Z4055 u76 76) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27587 ok27587)
