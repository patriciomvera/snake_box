import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s36710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 11408850980) (lf 57349)) (node (lf 2751766537) (lf 79169938063376) (lf 8707908148962381332554) (lf 2751766537)) (node (lf 59928820162635) (lf 1135001672419475500) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487820840) (lf 860290895269298232) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1171595) (lf 3473761) (lf 7305676356389798494246) (lf 1171595)) (node (lf 3959873587) (lf 7516569624) (lf 3959873587) (lf 3959873587)) (node (lf 118211795902611) (lf 1135009369000837178) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846332147) (lf 1062964973599031378) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558702747794) (lf 123158389325848) (lf 9002893911361545863218) (lf 116558702747794)) (node (lf 8120639513) (lf 1008892084880785436) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 136347495825484) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284664) (lf 9002839845076273135624) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778267) (lf 113260637323342) (lf 8117477222917199183932) (lf 778267)) (node (lf 614467) (lf 8264961092519480180776) (lf 614467) (lf 614467)) (node (lf 123709890896033) (lf 1062924286098661384) (lf 123709890896033) (lf 123709890896033)) (node (lf 2056439) (lf 8707664924895688933396) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 3178821) (lf 882806686598234148) (lf 1335435)) (node (lf 1044936279962468488) (lf 927820695592353808) (lf 134154512400466) (lf 1044936279962468488)) (node (lf 131405666967695) (lf 1116987273641852972) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 990896933999181884) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907479498884) (lf 3244397) (lf 129753513033766) (lf 774704907479498884)) (node (lf 3825623061) (lf 113254932774936) (lf 3825623061) (lf 3825623061)) (node (lf 51132995624981) (lf 981897974504865864) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 1099005865245966440) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84626873552489231146975240) (lf 107213658374184) (lf 8117414170323392626744) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 1134992876326420508) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398229021) (lf 963886876006727764) (lf 51133398229021) (lf 51133398229021)) (node (lf 9298289549712696230074) (lf 8560181037701221892104) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826959) (lf 1135026965952036954) (lf 9003074060844199149628) (lf 1826959)) (node (lf 116561454579844) (lf 1134999473396219944) (lf 116561454579844) (lf 116561454579844)) (node (lf 1990887) (lf 105015306240036) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 7305793440084505690132) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1613957) (lf 3244363) (lf 909834881834975268) (lf 1613957)) (node (lf 4094009387) (lf 85764994203672) (lf 4094009387) (lf 4094009387)) (node (lf 44535523123217) (lf 123151745384494) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792233005) (lf 1062957277017636932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5435957257) (lf 3473785) (lf 7305793452179133595690) (lf 5435957257)) (node (lf 7852236821) (lf 981902372551442456) (lf 7852236821) (lf 7852236821)) (node (lf 121510330671253) (lf 1117012562409111624) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 882780298319003656) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 94565516541987) (lf 8117477220718175928376) (lf 12550627467)) (node (lf 499771) (lf 954848890426392604) (lf 499771) (lf 499771)) (node (lf 123709890978005) (lf 1117010363386036310) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180221) (lf 9003001974662858768392) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 123156108116112) (lf 6198808649475800924176) (lf 8117513256112264724548) (lf 123156108116112)) (node (lf 1035945575395639430) (lf 1134999473396514856) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 127556167467044) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 114359142055956) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3293523) (lf 1098989367538040868) (lf 7305658333200028598407)) (node (lf 385069) (lf 92366493253656) (lf 385069) (lf 385069)) (node (lf 101553901350691461298454544) (lf 1117015860944044078) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211047) (lf 13556768842) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161191059) (lf 89619861962768) (lf 9003001993354556440618) (lf 14161191059)) (node (lf 135801968418983) (lf 8043537106642709839900) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951430) (lf 981901273039798348) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440393785) (lf 7674611221371986198536) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14832345243) (lf 107214866546746) (lf 8707908139066776682552) (lf 14832345243)) (node (lf 103916399599773) (lf 8264916056523206393896) (lf 103916399599773) (lf 103916399599773)) (node (lf 1826911) (lf 105012487553032) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 1062930883167944724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 819747502366670982) (lf 8043555114444149587984) (lf 9002947965552190685254) (lf 819747502366670982)) (node (lf 50033081294923) (lf 9297978762848117375020) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 12819185706) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 9003074038853966594068) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 90119) (lf 3522871) (lf 828760191729549348) (lf 90119)) (node (lf 57727112224777) (lf 79172353982480) (lf 127557308317776) (lf 57727112224777)) (node (lf 51132727140421) (lf 9150512896649229615148) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915945) (lf 12348809272) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476787339) (lf 3162467) (lf 8560090982201348735014) (lf 11476787339)) (node (lf 63225878437907) (lf 954863182198259736) (lf 63225878437907) (lf 63225878437907)) (node (lf 133605361377491) (lf 954865383100809274) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880243) (lf 14967079004) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 756690503801831452) (lf 8560226096787239862322) (lf 1237015)) (node (lf 66524279021593) (lf 6863008536317934354460) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 954876378217087054) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 103363220307976) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319067) (lf 1008922875703066708) (lf 8560226102284798001212) (lf 1319067)) (node (lf 1663171) (lf 92364077596712) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 828743701672427540) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2023663) (lf 7674674278363839266836) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 990893079265738788) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 8043735258429244735504) (lf 134155183489116) (lf 90068884532267570048622626)) (node (lf 131405532684431) (lf 100063074762798) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943819) (lf 891820484734795844) (lf 16040943819) (lf 16040943819))) (node (node (lf 94568470102148) (lf 3375473) (lf 8560090984400371990570) (lf 94568470102148)) (node (lf 7852236851) (lf 123151745384472) (lf 7852236851) (lf 7852236851)) (node (lf 64327672045637) (lf 963886874261880904) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 6789068426640514777096) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428900450345598984) (lf 107213658914856) (lf 7674728341350577111096) (lf 10330428900450345598984)) (node (lf 138001394393259) (lf 981870486714155036) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555767837) (lf 9298140914424935563348) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366077) (lf 8707773004689676255240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2214830097) (lf 1135030264486920288) (lf 8560181070686570725444) (lf 2214830097)) (node (lf 47834058006599) (lf 9298086847040151207976) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 107764957872164) (lf 1925315) (lf 1925315)) (node (lf 1056865) (lf 107762072190996) (lf 1056865) (lf 1056865)))) (node (node (node (lf 4764803079) (lf 3440975) (lf 990899676335603748) (lf 4764803079)) (node (lf 59927477723179) (lf 1008892084880637976) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750395977) (lf 954876376337989678) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824868412175078228012) (lf 909835982755938374) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114908697059465) (lf 3219847) (lf 8560172049193664806954) (lf 114908697059465)) (node (lf 11363716799950965997588) (lf 123152819290136) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 990909030104334484) (lf 1135030259721961544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130803) (lf 1044909887320260616) (lf 16712130803) (lf 16712130803))) (node (node (lf 1286173) (lf 100066497314862) (lf 8117504242315940200504) (lf 1286173)) (node (lf 4094124061) (lf 8265105201110486532124) (lf 4094124061) (lf 4094124061)) (node (lf 121510733455517) (lf 9150593986731289870426) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719037) (lf 765693303332306964) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 417827) (lf 7895909104260166680592) (lf 129755526299716) (lf 417827)) (node (lf 40136939708425) (lf 94562832203820) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 134153237332004) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 9002947938064399990804) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605864921497911300) (lf 3359063) (lf 1062963868517138468) (lf 79791760605864921497911300)) (node (lf 385041) (lf 819749693805658136) (lf 385041) (lf 385041)) (node (lf 123159329751184) (lf 100060658991158) (lf 123159329751184) (lf 123159329751184)) (node (lf 16040911055) (lf 1062960569982378058) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 1008895936393117712) (lf 101167015591986) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9297915703657241051164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 981902372551442508) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 9002776794681489833992) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12684894365) (lf 10939367496) (lf 7674728343549600366652) (lf 12684894365)) (node (lf 103916332482716) (lf 819747494782418984) (lf 103916332482716) (lf 103916332482716)) (node (lf 778319) (lf 860290892048072712) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 6567806583544469602324) (lf 1056863) (lf 1056863))) (node (node (lf 1035927981061849222) (lf 837748699420803088) (lf 129755660517446) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 927836086473392172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 860290894866645042) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 936839987327189028) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 909824986230177828) (lf 1204357)) (node (lf 101716168335497) (lf 981863889644388368) (lf 8707854109065387671632) (lf 101716168335497)) (node (lf 1695823) (lf 8265105209906579554348) (lf 1695823) (lf 1695823)) (node (lf 128108541542568) (lf 882808887433527356) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624500363) (lf 3342691) (lf 9002857875967457067046) (lf 13624500363)) (node (lf 133603213598867) (lf 1116992771199516696) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056162730178) (lf 116553870311496) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 15838576735) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 927831143905607708) (lf 127555295051826) (lf 5838921751)) (node (lf 16644513974) (lf 837755300114546716) (lf 16644513974) (lf 16644513974)) (node (lf 53332555817045) (lf 9150548944137946316878) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 7453367386077380771848) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826977) (lf 1135023667417153620) (lf 9002956967253887303740) (lf 1826977)) (node (lf 55530505183301) (lf 981877083783888936) (lf 55530505183301) (lf 55530505183301)) (node (lf 876647) (lf 909808494965243924) (lf 876647) (lf 876647)) (node (lf 1827007) (lf 7231970434992514236436) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 882808885621522468) (lf 4630585349)) (node (lf 129205167038635) (lf 9298122862643030704144) (lf 8707908158857985982556) (lf 129205167038635)) (node (lf 8781650092566125265038) (lf 116553870278702) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 945863686705791044) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3482023) (lf 101166478721066) (lf 5301985295)) (node (lf 4094107685) (lf 963883575726948376) (lf 4094107685) (lf 4094107685)) (node (lf 12544308438262509764628) (lf 1117009263874179144) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9298276040563618513108) (lf 8117233999950018412552) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6107144219) (lf 94568939356204) (lf 8707746009480191049784) (lf 6107144219)) (node (lf 138001260109979) (lf 1134992876326453276) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556749) (lf 1135023662652325972) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672658288700) (lf 8707800026287440527368) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270361) (lf 702640708586242064) (lf 111063828348996) (lf 270361)) (node (lf 98531217785703672605851654) (lf 9298122875837170237480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 114355585286180) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304157634784) (lf 9002893894868871446548) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 10134560903) (lf 3178833) (lf 909835981346619428) (lf 10134560903)) (node (lf 59927477723173) (lf 92362064068632) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750395921) (lf 963886874261880878) (lf 53331750395921) (lf 53331750395921)) (node (lf 138554371817700) (lf 990900776048754758) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 114909770817673) (lf 3539325) (lf 8707755008982864412714) (lf 114909770817673)) (node (lf 11437512781245968597014) (lf 756690502392545308) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1098999269653250196) (lf 954876376337989708) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 7231871349203642138632) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280084) (lf 10939367470) (lf 115461069619256) (lf 85837127663781805736280084)) (node (lf 499741) (lf 1008892085954936860) (lf 499741) (lf 499741)) (node (lf 139103322218653) (lf 1135030259722092640) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527069) (lf 882786895388770324) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 88255274378863047984037892) (lf 7822176171160722800656) (lf 9003056050843736145988) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 963864884029014060) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 11140849702) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 9002956945263654748180) (lf 3490073) (lf 3490073)))) (node (node (node (lf 756683911430455428) (lf 3490139) (lf 14764703780) (lf 756683911430455428)) (node (lf 368657) (lf 963864884028997656) (lf 368657) (lf 368657)) (node (lf 50033618231379) (lf 1008906378532192310) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584194641) (lf 990906273606893648) (lf 7584194641) (lf 7584194641))) (node (node (lf 1946361877) (lf 1135014318145765392) (lf 7231970451485188653106) (lf 1946361877)) (node (lf 3825655833) (lf 774704902915325980) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357895706) (lf 1135024762163740748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554745) (lf 8560090965708674318344) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121508719730837) (lf 123156241842248) (lf 8560172059089269456956) (lf 121508719730837)) (node (lf 138551150084252) (lf 954855485616799784) (lf 138551150084252) (lf 138551150084252)) (node (lf 1827023) (lf 909832137216704520) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 6789203541226405904404) (lf 974959) (lf 974959))) (node (node (lf 22542605918217) (lf 963849490866225168) (lf 9003056051943247773766) (lf 22542605918217)) (node (lf 129206509461643) (lf 1008900880974020652) (lf 129206509461643) (lf 129206509461643)) (node (lf 15503777959) (lf 945860937054306354) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 1098969576328445988) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3473729) (lf 1044932977064558628) (lf 1204359)) (node (lf 101166412513416) (lf 7822347307946563190800) (lf 9003074071839315427408) (lf 101166412513416)) (node (lf 131405666967755) (lf 981879284283686956) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742795) (lf 945859282216828988) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537279621) (lf 3228009) (lf 108862791794726) (lf 10537279621)) (node (lf 1089973376418857106) (lf 123151745351704) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929206034056095482002) (lf 7516815432) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 16376389748) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429642887) (lf 89620667564060) (lf 8707908135768241799218) (lf 14429642887)) (node (lf 1531963) (lf 954848888547246108) (lf 1531963) (lf 1531963)) (node (lf 51133398294605) (lf 9298140911126400680014) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315707) (lf 8707745983091911983112) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826971) (lf 1008926174237950042) (lf 134153036005436) (lf 1826971)) (node (lf 97926681079912863791333380) (lf 927833887450169384) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 9932890132) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 8117414150532183326740) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1122437) (lf 3375433) (lf 1044938474622779428) (lf 1122437)) (node (lf 8633913990596238000266) (lf 1116971880479064080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 136347495497774) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722662989) (lf 14966882372) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13892706443) (lf 3375481) (lf 103365502009386) (lf 13892706443)) (node (lf 7852204069) (lf 963886874261880856) (lf 7852204069) (lf 7852204069)) (node (lf 134704470319301) (lf 117655261069384) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980628) (lf 765686706262540296) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12550643867) (lf 981879287706239020) (lf 8560181064089500958776) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 927827292662120476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715726983244) (lf 9298140915524447191126) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139105067245805) (lf 127552476479496) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 794657) (lf 981863889643962384) (lf 8560226106682844512324) (lf 794657)) (node (lf 118211393151111) (lf 1008898683024703528) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047258181) (lf 778276) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 7674755343157132083220) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 936859778536783908) (lf 13355835527)) (node (lf 129754989961386) (lf 954855485616750616) (lf 129754989961386) (lf 129754989961386)) (node (lf 62127843385361) (lf 1117009263874179118) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135037413930598572) (lf 936859779543466058) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570453523) (lf 89619861717008) (lf 8560226092389193351210) (lf 5570453523)) (node (lf 101717107859607) (lf 756690504405811228) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248573974) (lf 113257214492748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 8707610875103090622472) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361557) (lf 13087146030) (lf 134152767569976) (lf 10537361557)) (node (lf 8389107741) (lf 1134992876326748188) (lf 8389107741) (lf 8389107741)) (node (lf 9298167940976811344028) (lf 107764958093380) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345131228) (lf 945837291111481364) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88859811120682653817520134) (lf 9297915697060171284496) (lf 114362497499206) (lf 88859811120682653817520134)) (node (lf 12101532530700077023300) (lf 1116987273641312300) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047274567) (lf 882810541734133802) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 134150351650836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92368641532038) (lf 3318163) (lf 1062970465587003428) (lf 92368641532038)) (node (lf 925737) (lf 4832215064) (lf 925737) (lf 925737)) (node (lf 102158438020455122562727954) (lf 8265123229802647207990) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255348851) (lf 14093639762) (lf 8255348851) (lf 8255348851))) (node (node (lf 117108525670547) (lf 13086818328) (lf 9002857882564526833714) (lf 117108525670547)) (node (lf 66524279136281) (lf 837755296490569756) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 1135026961187029068) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641238713) (lf 7674674271766769500168) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270359) (lf 123156241842252) (lf 108864268189756) (lf 270359)) (node (lf 1441222253529727008) (lf 1116985074618056744) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 12986944728738600452128) (lf 9127583752) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105591) (lf 7453286327881157722132) (lf 2105591) (lf 2105591))) (node (node (lf 7046766631) (lf 1134986279256440848) (lf 8707800062571324244042) (lf 7046766631)) (node (lf 1053962173196812426) (lf 981879282807177260) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528037642341) (lf 990896933328093234) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309867) (lf 882798990016725028) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3244337) (lf 1044928579017981988) (lf 90117)) (node (lf 7046766629) (lf 954842291477479440) (lf 115462680232016) (lf 7046766629)) (node (lf 51132458688581) (lf 7822347323339725979692) (lf 51132458688581) (lf 51132458688581)) (node (lf 108807456308923179341512744) (lf 882810542673657912) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1269899) (lf 3490145) (lf 6936777503711955402790) (lf 1269899)) (node (lf 7717969971) (lf 136347495284760) (lf 7717969971) (lf 7717969971)) (node (lf 133605361361107) (lf 102262098198586) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 1062964968028889170) (lf 16443662547) (lf 16443662547))) (node (node (lf 116558232961156) (lf 10939662360) (lf 108863597101106) (lf 116558232961156)) (node (lf 3825541145) (lf 85769423536156) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855771) (lf 138546787516492) (lf 138003407855771) (lf 138003407855771)) (node (lf 1121531563521933496) (lf 7231970428395444469768) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 188431) (lf 1135020366734786638) (lf 8707773033276978577468) (lf 188431)) (node (lf 680003) (lf 819747498674798632) (lf 680003) (lf 680003)) (node (lf 1153045214564942032) (lf 105013292859412) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056431) (lf 9002812830075578630164) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597579) (lf 3195205) (lf 891813885987192868) (lf 1597579)) (node (lf 127555698237576) (lf 9150512881256066826256) (lf 9003002015344788996178) (lf 127555698237576)) (node (lf 131405532717255) (lf 1135001672419770412) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846266603) (lf 990895278490615868) (lf 16846266603) (lf 16846266603))) (node (node (lf 85771571773572) (lf 3309933) (lf 6936777505910978658346) (lf 85771571773572)) (node (lf 7852204083) (lf 116553870311448) (lf 7852204083) (lf 7852204083)) (node (lf 64327135158341) (lf 1008919572671742024) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 1099008059235991647) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330320810210796666888) (lf 837761900606865448) (lf 9002857885863061717048) (lf 10330320810210796666888)) (node (lf 103916399648923) (lf 927827290380402716) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605853) (lf 9298122900026426048596) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 8707754990291166740488) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627507527822) (lf 123156241973344) (lf 7453376426261984362564) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 8043708250025619996712) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892547) (lf 105015708942372) (lf 1892547) (lf 1892547)) (node (lf 1056889) (lf 7453367392674450538516) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 936856480001851428) (lf 13221666949)) (node (lf 7315234859) (lf 85766739034136) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192783) (lf 7516815406) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623630630956) (lf 1062957271447494724) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10035389081661512728584) (lf 3506553) (lf 7453367404769078444074) (lf 10035389081661512728584)) (node (lf 7852040213) (lf 1008923970718318616) (lf 7852040213) (lf 7852040213)) (node (lf 134705007206549) (lf 1135026961187029064) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 909801896485879816) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 94568939651116) (lf 8560199078488010473528) (lf 14698111115)) (node (lf 4094124077) (lf 9150539909450900865052) (lf 4094124077) (lf 4094124077)) (node (lf 139103322218715) (lf 1135024762163953750) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 8707908112678497615880) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 303139) (lf 702640709794234384) (lf 9002956971651933814852) (lf 303139)) (node (lf 8486466157489704943750) (lf 9298275998224501112872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 127550328922148) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 8117504222524730900500) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3391829) (lf 13959299108) (lf 1122313)) (node (lf 7583686701) (lf 1116985074618007576) (lf 7583686701) (lf 7583686701)) (node (lf 123709085573265) (lf 136347495825454) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584210991) (lf 14966931530) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 954852740864573456) (lf 8707908131370195288106) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 8264898035527627112476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917328870719638) (lf 1008922871206674508) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 93467615510536) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805813397) (lf 1008908582051905594) (lf 9003074058645175894072) (lf 10805813397)) (node (lf 139100906021037) (lf 774711502401011752) (lf 139100906021037) (lf 139100906021037)) (node (lf 794719) (lf 74773166325768) (lf 794719) (lf 794719)) (node (lf 9445872510601273245884) (lf 1098959680723779604) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1035927981128999074) (lf 8264916043329066860560) (lf 115462009143366) (lf 1035927981128999074)) (node (lf 58829979639883) (lf 837764096207568940) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 11409285162) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 846767993437601828) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 846774590507466788) (lf 77978150488493595035746308)) (node (lf 3825541129) (lf 927820693310636048) (lf 129756331606096) (lf 3825541129)) (node (lf 59928820162629) (lf 8043735273822407524396) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899561) (lf 14966784056) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3195235) (lf 7674674288259443916838) (lf 13624270987)) (node (lf 102816619585683) (lf 981884780365135896) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953375891) (lf 8265105217603160948794) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315731) (lf 15570821224) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910023) (lf 89620667023388) (lf 8707800049377184710706) (lf 1677910023)) (node (lf 136901614297257) (lf 8264961085922410414108) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 8043744299713359953998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 8117414143935113560072) (lf 8389615675) (lf 8389615675))) (node (node (lf 1319063) (lf 1008922877850550356) (lf 8707800054874742849596) (lf 1319063)) (node (lf 1728707) (lf 927833887450136616) (lf 1728707) (lf 1728707)) (node (lf 1153045214564843680) (lf 860290892853379092) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023615) (lf 101165002326036) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1044936275599491108) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 954842293356625936) (lf 129757942218856) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 954865381221548078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787))) (node (node (lf 94568470151300) (lf 3408241) (lf 8707664936990316838954) (lf 94568470151300)) (node (lf 3422855189) (lf 7516815384) (lf 3422855189) (lf 3422855189)) (node (lf 51132995510293) (lf 981901273039798344) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028053) (lf 7231790284410349322248) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330428900450345582600) (lf 94568939110444) (lf 107764488110136) (lf 10330428900450345582600)) (node (lf 138001394393243) (lf 1008892084881031196) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057741) (lf 1008922872280514644) (lf 68725987057741) (lf 68725987057741)) (node (lf 68726792364093) (lf 114358336749576) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270365) (lf 136350381572208) (lf 8707755023276515573828) (lf 270365)) (node (lf 56630151028807) (lf 954855487496159272) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925283) (lf 108864469516324) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 8117450179329202356244) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 1044942872669356068) (lf 2617434119)) (node (lf 4094009381) (lf 85769423388696) (lf 4094009381) (lf 4094009381)) (node (lf 62127843418185) (lf 113257214492718) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623227781164) (lf 945864779774967878) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10805715081) (lf 3391869) (lf 8707746001783609655338) (lf 10805715081)) (node (lf 1499191) (lf 1117015860944044056) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 136347495825480) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 1062924286098178056) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569877) (lf 102265520603182) (lf 8560226100085774745656) (lf 51131384569877)) (node (lf 8389107771) (lf 8265123215508996046876) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766813) (lf 9298167939321234718810) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 801722100888141844) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 702640714223419408) (lf 134153572876356) (lf 1368227)) (node (lf 57729796874311) (lf 94563100639276) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 882796792805621798) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 115458653700116) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605869319544422404) (lf 3424599) (lf 1098992666072973348) (lf 79791760605869319544422404)) (node (lf 925743) (lf 94562832187416) (lf 925743) (lf 925743)) (node (lf 123159329751184) (lf 954863182198407222) (lf 123159329751184) (lf 123159329751184)) (node (lf 131407344877774) (lf 1062972121162809418) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14161436819) (lf 1008913528579162128) (lf 8117396152626348228658) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 774704900902060060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1008923970718318668) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 7231925392399170682888) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14832378013) (lf 13086851144) (lf 7748515319844572790844) (lf 14832378013)) (node (lf 138551150198956) (lf 837761893560336424) (lf 138551150198956) (lf 138551150198956)) (node (lf 1843423) (lf 882810539452432392) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 93468420816916) (lf 1007735) (lf 1007735))) (node (node (lf 1384489) (lf 79169669414928) (lf 134153707094086) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 954857684640268332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 882810542271004722) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 11140382756) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 936846584397053988) (lf 1335429)) (node (lf 128105521160359) (lf 1008885487811264528) (lf 9003002014245277368400) (lf 128105521160359)) (node (lf 100949364644900102929465358) (lf 963864885774172204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136355080093864) (lf 909830485197799484) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 10537279627) (lf 3424615) (lf 107763280150566) (lf 10537279627)) (node (lf 837769598262853778) (lf 5100863512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8043744303020015894674) (lf 117653516157000) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 15839518828) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 954870333855924252) (lf 129754318340146) (lf 12282159251)) (node (lf 136351858475176) (lf 9297996768450533867548) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555817037) (lf 9298122896727891165262) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599003) (lf 7674728314962298044424) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269911) (lf 1008923975214694486) (lf 120958896275516) (lf 1269911)) (node (lf 42336097181701) (lf 1008898681950765096) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 936830092729516052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 7453331363877431509012) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 909830483788398628) (lf 2483200005)) (node (lf 837764100167843978) (lf 8265123208911926280208) (lf 9003074078436385194076) (lf 837764100167843978)) (node (lf 8781650092016033906830) (lf 119852807815214) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 945863680263340100) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956875) (lf 3506545) (lf 8707691958588081111082) (lf 9731956875)) (node (lf 4094107669) (lf 981897974504865816) (lf 4094107669) (lf 4094107669)) (node (lf 121510330785989) (lf 1135023662652096584) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982863588) (lf 8559955857719852957704) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 6107389979) (lf 927836092177694764) (lf 9002893914660080746552) (lf 6107389979)) (node (lf 138001260044443) (lf 7896134290838605381660) (lf 138001260044443) (lf 138001260044443)) (node (lf 51132995575837) (lf 8265123247394833252438) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792889672121417788) (lf 9002947931467330224136) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509830169) (lf 79167924404240) (lf 8707773037675025088580) (lf 6509830169)) (node (lf 98531217821732469624815622) (lf 981877085260431400) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 115461539381284) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 108861583835156) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 13288128548) (lf 11208302727)) (node (lf 12684992683) (lf 837761893560287256) (lf 12684992683) (lf 12684992683)) (node (lf 62127843418129) (lf 981901273039798318) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135037413930598572) (lf 1044943972181205062) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936836693155233928) (lf 3359103) (lf 9002902914162754109482) (lf 936836693155233928)) (node (lf 101717107957927) (lf 6715371533333206204444) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 963883575726948428) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 7453232278088559411208) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164998020239958042) (lf 119857706909742) (lf 120958627840056) (lf 10478164998020239958042)) (node (lf 1024061) (lf 9150593952646429409308) (lf 1024061) (lf 1024061)) (node (lf 139103053717661) (lf 9298276029010826690656) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664527037) (lf 891794094777729044) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1368103) (lf 8043537100045640073232) (lf 9003074065242245660740) (lf 1368103)) (node (lf 44535120437257) (lf 981879282806931500) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 860285396771553322) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 120956211920916) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79174032212100) (lf 3178845) (lf 15570108452) (lf 79174032212100)) (node (lf 925741) (lf 1008900880973791256) (lf 925741) (lf 925741)) (node (lf 102158438020456222141603906) (lf 100063074943030) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584161873) (lf 1062963868517261392) (lf 7584161873) (lf 7584161873))) (node (node (lf 46731190542357) (lf 94568939094040) (lf 7674692309255023198258) (lf 46731190542357)) (node (lf 3825655849) (lf 7822194192156302082076) (lf 3825655849) (lf 3825655849)) (node (lf 121510733439179) (lf 1008926169741606988) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 9002812823478508863496) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14832607389) (lf 123158389325896) (lf 8707746011679214305340) (lf 14832607389)) (node (lf 1564859) (lf 963862685005758504) (lf 1564859) (lf 1564859)) (node (lf 1843297) (lf 909801897895477256) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 6936777493816350752788) (lf 974943) (lf 974943))) (node (node (lf 57727112241189) (lf 1008885487811018768) (lf 9003074066341757288518) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 94565516771372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870068535266164902) (lf 12819251250) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 801734195516096548) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3506497) (lf 1062947375842476068) (lf 1335431)) (node (lf 127555698237606) (lf 7896134284241535614992) (lf 120960372670546) (lf 127555698237606)) (node (lf 114912858300559) (lf 1008900882047959084) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315742763) (lf 12819333180) (lf 7315742763) (lf 7315742763))) (node (node (lf 11611021445) (lf 3309929) (lf 8707755006783841157158) (lf 11611021445)) (node (lf 8929061901273685835922) (lf 7516782616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1744981) (lf 136347495530568) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 1044956066809110620) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429905047) (lf 107212853608476) (lf 9003074055346641010738) (lf 14429905047)) (node (lf 33539064487979) (lf 981870486714122268) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605909) (lf 1008919573745631310) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846250203) (lf 9002893888271801679880) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237135) (lf 1008926176385433690) (lf 8707854098070271393852) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 954855485617045544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 14966489108) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 8560136008302017871892) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 1062952873400696868) (lf 10000343173)) (node (lf 1053944578863022218) (lf 1134986279256981520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434573) (lf 138546787188782) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930637) (lf 990899676537126980) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 3408249) (lf 8560136020396645777450) (lf 13892706439)) (node (lf 7852204053) (lf 1008922871206674456) (lf 7852204053) (lf 7852204053)) (node (lf 117112149942421) (lf 1117010363385823304) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982748884) (lf 801715503818375176) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14698127515) (lf 981891932693938220) (lf 8707755016679445807160) (lf 14698127515)) (node (lf 9224227824150619963546) (lf 7896161312436369653788) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105180088500219139439820828) (lf 1008923971792142422) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 139105067245789) (lf 129751499767816) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10805813393) (lf 1008885487810838544) (lf 8707800059272789360708) (lf 10805813393)) (node (lf 1035945575865442498) (lf 9150593959243499175976) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047258149) (lf 1826852) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 111060607123476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3195219) (lf 13556596772) (lf 11208417415)) (node (lf 3154468903) (lf 963862685005709336) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 1135023662652096558) (lf 62128917192721) (lf 62128917192721)) (node (lf 138554371768492) (lf 1004417079669555274) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10134659219) (lf 107212047761424) (lf 8707800044979138199594) (lf 10134659219)) (node (lf 135802102669479) (lf 7600815248872875294748) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1117005965339246668) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150697582724241866934) (lf 6936741458422261956616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386186389) (lf 138549404860462) (lf 8560280143281303289912) (lf 103914386186389)) (node (lf 4094009373) (lf 9298275991627431346204) (lf 4094009373) (lf 4094009373)) (node (lf 1135030266232520860) (lf 1564767) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345131196) (lf 9932406804) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100616656707719) (lf 774698303832293392) (lf 8117504250012521594950) (lf 100616656707719)) (node (lf 12101424440460528091144) (lf 1135001672419229740) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047274535) (lf 882798991828877354) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 8707854076080038838292) (lf 3522845) (lf 3522845)))) (node (node (node (lf 92368641532036) (lf 3375457) (lf 1098999263142838308) (lf 92368641532036)) (node (lf 925713) (lf 5100650520) (lf 925713) (lf 925713)) (node (lf 102158438020456222074355730) (lf 1008906379606097974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 14966997074) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670533) (lf 113260637044760) (lf 7674728338052042227762) (lf 117108525670533)) (node (lf 466985) (lf 85766739181596) (lf 466985) (lf 466985)) (node (lf 121510733373595) (lf 123152819290188) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185273) (lf 101164197019656) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 778273) (lf 10939662412) (lf 8560181066288524214332) (lf 778273)) (node (lf 1597507) (lf 1134999473395974184) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695200) (lf 990896930509520904) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 7674647256766074994708) (lf 2105583) (lf 2105583))) (node (node (lf 31338833174537) (lf 8043600150440423374864) (lf 120959835799626) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 1008900880974053420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66528037642313) (lf 1044940128856637490) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326251) (lf 891806189405683748) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 1062942977795899428) (lf 155653)) (node (lf 31338833158153) (lf 981863889644355600) (lf 8560235120479169036368) (lf 31338833158153)) (node (lf 59928551710789) (lf 8265069181109560524844) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751456828358694338600) (lf 936853738202202168) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1400971) (lf 3514795) (lf 7674647266661679644710) (lf 1400971)) (node (lf 7718002739) (lf 100060390408216) (lf 7718002739) (lf 7718002739)) (node (lf 120410819158163) (lf 1135009369000869946) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 14765514844) (lf 16443662515) (lf 16443662515))) (node (node (lf 954848892909928580) (lf 136352529055768) (lf 9002902918560800620594) (lf 954848892909928580)) (node (lf 8120639529) (lf 1116978477548290076) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675210) (lf 7896161339924160348238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186360) (lf 7305757404690416893960) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 778263) (lf 963886881576763476) (lf 114361826410556) (lf 778263)) (node (lf 1614019) (lf 7600896320263237877800) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 81370236092436) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 2056415) (lf 6936804515414115024916) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335443) (lf 3227973) (lf 936849882931986468) (lf 1335443)) (node (lf 1400875) (lf 9298086833846011674640) (lf 127558113624156) (lf 1400875)) (node (lf 113813078204559) (lf 100060390408238) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726091) (lf 1044940129527726140) (lf 15906726091) (lf 15906726091))) (node (node (lf 94567664795780) (lf 3342701) (lf 7674647268860702900266) (lf 94567664795780)) (node (lf 4094058533) (lf 117653516156952) (lf 4094058533) (lf 4094058533)) (node (lf 46734814781461) (lf 113257214492744) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 666607514057605128) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330428900450345598996) (lf 107213658619944) (lf 7305793459875714990136) (lf 10330428900450345598996)) (node (lf 138001394393267) (lf 954848888547278876) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555767885) (lf 8265123246295321624660) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727732084845) (lf 111059801817096) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1318945) (lf 1117015863829921888) (lf 7674737355146901635140) (lf 1318945)) (node (lf 1026937276495052932) (lf 8265069178910537269288) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892515) (lf 101161445556260) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 7674728321559367811092) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1105927) (lf 3342667) (lf 945863679390810148) (lf 1105927)) (node (lf 33538124898341) (lf 85767007469592) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750412305) (lf 136347495530542) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016382146554406048989228) (lf 1098986074036666436) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956873) (lf 3539321) (lf 7674728333653995716650) (lf 9731956873)) (node (lf 11363716799950966112292) (lf 119854284357656) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 134704470204565) (lf 123152819290184) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 936823494652755976) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 94565516730412) (lf 8707773031077955321912) (lf 14698373275)) (node (lf 4094124061) (lf 9298113862040845713436) (lf 4094124061) (lf 4094124061)) (node (lf 123709890977949) (lf 9298276023513268551766) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719085) (lf 9003056017858387312648) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 319523) (lf 7600761199080276983824) (lf 120959433146436) (lf 319523)) (node (lf 44535120453701) (lf 819749693805674540) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852564517) (lf 129755190755364) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 8560226080294565445652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 990906273405468708) (lf 40133852274697)) (node (lf 385065) (lf 1134999473395925016) (lf 385065) (lf 385065)) (node (lf 15034097870) (lf 138546787516462) (lf 15034097870) (lf 15034097870)) (node (lf 7449731119) (lf 990902975072010314) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 954870333050617872) (lf 6936804531906789441586) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 756690506821730332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951382) (lf 116555749425228) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 8560054936911655288840) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914654638229) (lf 102265521045562) (lf 7305793462074738245692) (lf 103914654638229)) (node (lf 139100906021021) (lf 9150359772062875484200) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 860280996443275272) (lf 778331) (lf 778331)) (node (lf 1056891) (lf 7674593213570546450452) (lf 1056891) (lf 1056891))) (node (node (lf 1035920284480454790) (lf 774698308261478416) (lf 120959567364166) (lf 1035920284480454790)) (node (lf 99740291233317385855918146) (lf 9297996777246626889772) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638257863) (lf 14966669354) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 882796790993436708) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 882803388063301668) (lf 1106053)) (node (lf 7046897705) (lf 954842291477512208) (lf 134154378182736) (lf 7046897705)) (node (lf 59929625501773) (lf 8265096202707324796972) (lf 59929625501773) (lf 59929625501773)) (node (lf 136355080093924) (lf 1062950674377728056) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11476885643) (lf 3228003) (lf 101166210285606) (lf 11476885643)) (node (lf 133603213631667) (lf 1008906378532012056) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092909203) (lf 1008908578629353530) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315699) (lf 15570108511) (lf 16846315699) (lf 16846315699))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 9002947954557074407474) (lf 3691192343)) (node (lf 12416630952) (lf 837755297430192156) (lf 12416630952) (lf 12416630952)) (node (lf 9224371956382669815962) (lf 8265105228598277226574) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 8560136001704948105224) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319055) (lf 116561319690324) (lf 9002947960054632546364) (lf 1319055)) (node (lf 1613893) (lf 954855485617012776) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 882810540257738772) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 8707691946493453205524) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1062950674377408548) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 963849492611383312) (lf 134155988795496) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 102262098051118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250187) (lf 936856481008582724) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723147) (lf 3441009) (lf 9002812842170206535722) (lf 5301723147)) (node (lf 7852154917) (lf 136347495530520) (lf 7852154917) (lf 7852154917)) (node (lf 64327672045589) (lf 1008922871206674504) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205973) (lf 7674512142180183867400) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269787) (lf 107213926809644) (lf 8117450199120411656248) (lf 1269787)) (node (lf 102816351084699) (lf 85769423781916) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555702301) (lf 9298167936022699835476) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658419804) (lf 8117504215927661133832) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6509830173) (lf 138551552344176) (lf 9002902928456405270596) (lf 6509830173)) (node (lf 98531217821735768226848834) (lf 9298113868637915480104) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990851) (lf 111063492804644) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 8560172037099036901396) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 1062957271447273508) (lf 4765048839)) (node (lf 7315234853) (lf 1116978477548142616) (lf 7315234853) (lf 7315234853)) (node (lf 44535388905489) (lf 1117005965339246638) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639725) (lf 13289119814) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026940553) (lf 3416479) (lf 7453376411968333201450) (lf 14026940553)) (node (lf 31339772796967) (lf 1135030259721961496) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 138546787516488) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130775) (lf 1098953083654012936) (lf 16712130775) (lf 16712130775))) (node (node (lf 10478020867438799962132) (lf 10939334702) (lf 8707800052675719594040) (lf 10478020867438799962132)) (node (lf 68723570860061) (lf 981870488190664732) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218709) (lf 1117012562409291866) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653501) (lf 828743699055018004) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1400995) (lf 756683905322778640) (lf 9003002007648207601732) (lf 1400995)) (node (lf 44535120453641) (lf 927836086473179180) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 945847187588923430) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 8117513229723985657876) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92918464454791) (lf 3359067) (lf 14093533220) (lf 92918464454791)) (node (lf 7583686673) (lf 927836086473162776) (lf 7583686673) (lf 7583686673)) (node (lf 15034097808) (lf 1008906378532159542) (lf 15034097808) (lf 15034097808)) (node (lf 62129722695761) (lf 945870277333106768) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 89619862257680) (lf 8707691962986127622194) (lf 7748434236364146507923)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 117655261069388) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 7674647250169005228040) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12684861589) (lf 116561319460936) (lf 107764756545596) (lf 12684861589)) (node (lf 138551150198940) (lf 92363808948264) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 882780300131205128) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 8707628896098669903892) (lf 1007727) (lf 1007727))) (node (node (lf 2751782949) (lf 79169937850384) (lf 9003002008747719229510) (lf 2751782949)) (node (lf 129207314800843) (lf 963864884029227052) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781959) (lf 891817741525762098) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 1044926379994693668) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 11945787428) (lf 1597573)) (node (lf 128104447402121) (lf 79172354015248) (lf 8707908152260916215888) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 9150548925446248644652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136355080077480) (lf 936853738470637628) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 11611021451) (lf 3178857) (lf 8707745999584586399782) (lf 11611021451)) (node (lf 1089973376620322978) (lf 113254932742168) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929188018558074372242) (lf 119852807848008) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131123) (lf 16376127604) (lf 8121131123) (lf 8121131123))) (node (node (lf 14429642899) (lf 1008895937198424092) (lf 134152364916786) (lf 14429642899)) (node (lf 136351858475176) (lf 85767007830044) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057755) (lf 981897975981359182) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 107761266884616) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269903) (lf 1008923977362178134) (lf 127555966140476) (lf 1269903)) (node (lf 46734143692805) (lf 92366493515816) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892581) (lf 945837291984273428) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 7674692292762348781588) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 936852081955274788) (lf 4630683653)) (node (lf 1053944578930204834) (lf 981863891120898064) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1712209) (lf 123151745351726) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 13154902084) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 3309941) (lf 7231970447087142141994) (lf 9731956871)) (node (lf 7852236857) (lf 1008919572671741976) (lf 7852236857) (lf 7852236857)) (node (lf 134705007206611) (lf 981902372551442504) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863572) (lf 9002677715489687502856) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10537361555) (lf 954857689941966892) (lf 7674737348549831868472) (lf 10537361555)) (node (lf 7010609527555859234970) (lf 8043708243428550230044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 981902374027870294) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852565098911132447113276) (lf 115457848393736) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270353) (lf 954842291477086224) (lf 114362363281476) (lf 270353)) (node (lf 98531217821735768159698950) (lf 9150566937645734903848) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 115455096930340) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 8117459186528457113620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 1062958370958917668) (lf 13355786375)) (node (lf 15906218155) (lf 92363808899096) (lf 15906218155) (lf 15906218155)) (node (lf 62128917192777) (lf 1008922871206674478) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307833233580) (lf 1062958370959122502) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1204243) (lf 3383707) (lf 9002920928561263624234) (lf 1204243)) (node (lf 101717107957911) (lf 6862945485923151052828) (lf 101717107957911) (lf 101717107957911)) (node (lf 12617996332616565440534) (lf 981897974504865868) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577781975) (lf 91268592222216) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998020038606868) (lf 123156241842222) (lf 127555697705016) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 9298167905236374257692) (lf 4094009373) (lf 4094009373)) (node (lf 1135030266232520916) (lf 105013293342740) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104664395965) (lf 909808493555646484) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88858040197222780681601030) (lf 8264898028930557345808) (lf 111063962566726) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 1008900880973807660) (lf 57729259970569) (lf 57729259970569)) (node (lf 1099008067021611204) (lf 860288695306485802) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3391773) (lf 127553281785876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 756683911430455428) (lf 3244381) (lf 15838576676) (lf 756683911430455428)) (node (lf 7583670289) (lf 94565516541976) (lf 7583670289) (lf 7583670289)) (node (lf 102157552558725185994768402) (lf 954863184077553718) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184976) (lf 1062972121565462608) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5704458261) (lf 10939121688) (lf 103366038880306) (lf 5704458261)) (node (lf 3825655833) (lf 774704905331245084) (lf 3825655833) (lf 3825655833)) (node (lf 138003542139091) (lf 119854284357708) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283625) (lf 7231952413996934955016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8117414157133615939732) (lf 10939662408) (lf 9002893916859104002108) (lf 8117414157133615939732)) (node (lf 1564855) (lf 1008898681950552104) (lf 1564855) (lf 1564855)) (node (lf 70925010313297) (lf 945860934235734024) (lf 70925010313297) (lf 70925010313297)) (node (lf 14093889000144529899614) (lf 7231925398996240449556) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 3825541159) (lf 79172353769488) (lf 114362765934666) (lf 3825541159)) (node (lf 981897982089117834) (lf 1116987273641525292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1908841) (lf 11946156082) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 828755793682972708) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3522881) (lf 1098976173398310948) (lf 1597575)) (node (lf 127554691580040) (lf 8043708236831480463376) (lf 127557442535506) (lf 127554691580040)) (node (lf 131405666967751) (lf 9150593961442522431532) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255266859) (lf 12617244732) (lf 8255266859) (lf 8255266859))) (node (node (lf 11611119761) (lf 3178861) (lf 114360350015526) (lf 11611119761)) (node (lf 4094107699) (lf 136347495497752) (lf 4094107699) (lf 4094107699)) (node (lf 51132995625029) (lf 138546787221576) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121131093) (lf 1062970465587028060) (lf 8121131093) (lf 8121131093))) (node (node (lf 963870385950048390) (lf 1134996726765027356) (lf 7674692312553558081592) (lf 963870385950048390)) (node (lf 11585104750433446281242) (lf 1008892084880998428) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 51133398294557) (lf 1117005965339525198) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250171) (lf 7674737322161552801800) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564823) (lf 119859854573658) (lf 9003002003250161090620) (lf 1564823)) (node (lf 97926681115943859833552900) (lf 1008898681950797864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1062930883168428052) (lf 1876131) (lf 1876131)) (node (lf 1056893) (lf 8707709960891962720276) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 1098981670956531748) (lf 13221568645)) (node (lf 1417261) (lf 756690501989793816) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 116553870311470) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930605) (lf 1044942878508122180) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927820697673220230) (lf 3424633) (lf 8707709972986590625834) (lf 927820697673220230)) (node (lf 4093943829) (lf 116555749425176) (lf 4093943829) (lf 4093943829)) (node (lf 134704470319253) (lf 1008926169741606984) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 828737101985251336) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 1008900885470511148) (lf 7674755362948341383224) (lf 12550627475)) (node (lf 9224227823600260169882) (lf 8043735265026314502172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 105181121531399715726983196) (lf 9150593984532266614870) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067245757) (lf 134149546344456) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813469) (lf 79172353589264) (lf 9002947964452679057476) (lf 15100813469)) (node (lf 963883583311200390) (lf 9298167911833444024360) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7852630117) (lf 120959097602084) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 8117477200926966628372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 990902974870536228) (lf 13355901063)) (node (lf 3154468879) (lf 981877083783626776) (lf 3154468879) (lf 3154468879)) (node (lf 101553901350691461298487368) (lf 117655261069358) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1957999) (lf 945866978798223434) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 837759150552727568) (lf 127554758180906) (lf 10403094675)) (node (lf 135802102669463) (lf 7822176177757792567324) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1135020364117164108) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 7231889363602151653384) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 1008906383028650038) (lf 8707854095871248138296) (lf 121506572230805)) (node (lf 8389107757) (lf 774711497971826728) (lf 8389107757) (lf 8389107757)) (node (lf 1135028616763703452) (lf 129755190755423) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345000124) (lf 990873288056274964) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 127005875314855) (lf 774698305845559312) (lf 8560226107782356140102) (lf 127005875314855)) (node (lf 12101532530700077006856) (lf 819749697698054188) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 6912794663) (lf 936842187357421610) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 9003001981259928535060) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138699) (lf 3408225) (lf 1062977062656868388) (lf 1138699)) (node (lf 11216124825265393434640) (lf 116553870065688) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 120410953392339) (lf 9298167919530025418806) (lf 120410953392339) (lf 120410953392339)) (node (lf 7718199347) (lf 990907373118521426) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771907383428) (lf 119859854393368) (lf 107764085456946) (lf 85771907383428)) (node (lf 466969) (lf 85767007617052) (lf 466969) (lf 466969)) (node (lf 138003542139035) (lf 1117015860944044108) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315284712) (lf 8560117987306438590472) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 221207) (lf 954876381639639118) (lf 7674755365147364638780) (lf 221207)) (node (lf 565315) (lf 819747496258879528) (lf 565315) (lf 565315)) (node (lf 106390194929471084095471648) (lf 990866691188293640) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 97866467393556) (lf 2105567) (lf 2105567))) (node (node (lf 57727112241161) (lf 819734304535265296) (lf 127556905664586) (lf 57727112241161)) (node (lf 44535388921925) (lf 94565516804140) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 1062954527366152242) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359023) (lf 909820588183601188) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 1098971775351734308) (lf 286725)) (node (lf 57728185999397) (lf 1008885487811231760) (lf 120960238452816) (lf 57728185999397)) (node (lf 59929625469003) (lf 927836088755142700) (lf 59929625469003) (lf 59929625469003)) (node (lf 108807751488355205353373736) (lf 12819300408) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1663115) (lf 3539297) (lf 97867675353126) (lf 1663115)) (node (lf 63225610002451) (lf 100060658843672) (lf 63225610002451) (lf 63225610002451)) (node (lf 133604958691475) (lf 8043735281518988918842) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880275) (lf 14764728412) (lf 16577880275) (lf 16577880275))) (node (node (lf 116558702747780) (lf 756690501989851164) (lf 114361155321906) (lf 116558702747780)) (node (lf 8120639513) (lf 1134992876326207516) (lf 8120639513) (lf 8120639513)) (node (lf 8191345281055680184474) (lf 8043735292514105196622) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968632) (lf 7674692286165279014920) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10551960966120767406094) (lf 981901280086278228) (lf 8117504244514963456060) (lf 10551960966120767406094)) (node (lf 1630403) (lf 837761897184313384) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 860280997248581652) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 7231952420594004721684) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3260741) (lf 12348489764) (lf 1597587)) (node (lf 32438747504683) (lf 7896161305839299887120) (lf 129757136912476) (lf 32438747504683)) (node (lf 131405532717199) (lf 100060658843694) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726059) (lf 1062952873400983612) (lf 15906726059) (lf 15906726059))) (node (node (lf 94568470151306) (lf 3285391) (lf 97867943788586) (lf 94568470151306)) (node (lf 4094058517) (lf 119852807847960) (lf 4094058517) (lf 4094058517)) (node (lf 64327135158293) (lf 1135020364117164104) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 6567707497755597504520) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330428896601853558792) (lf 92369916395560) (lf 7453367412465659838520) (lf 10330428896601853558792)) (node (lf 103916399583387) (lf 963856087936237596) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057749) (lf 981901274516242516) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 8560199052099731406856) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2214830105) (lf 1117015865977405536) (lf 108864805060676) (lf 2214830105)) (node (lf 1630279) (lf 927833889731887144) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 105015977410596) (lf 1990891) (lf 1990891)) (node (lf 1056881) (lf 7748515297854340235284) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 13153894436) (lf 2617319431)) (node (lf 59926403964965) (lf 963856087935844376) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434513) (lf 138546787221550) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824881924623630434348) (lf 909835989198389318) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14026940559) (lf 3187075) (lf 107763548586026) (lf 14026940559)) (node (lf 11363716797751540088852) (lf 1117012562409111576) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1098999269653364932) (lf 1117015860944044104) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986667575) (lf 9127100424) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 107213927350316) (lf 114361557975096) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 8043744272225569259548) (lf 8389107771) (lf 8389107771)) (node (lf 139103053766869) (lf 1008926170815397978) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719069) (lf 747678904554389524) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 352291) (lf 7822122127965194256400) (lf 127556503011396) (lf 352291)) (node (lf 57729259987013) (lf 837764092583591980) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 129749620613156) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 8707800032884510294036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79790579942186610048679940) (lf 3539285) (lf 1044949469739221028) (lf 79790579942186610048679940)) (node (lf 7583686697) (lf 94561087356952) (lf 7583686697) (lf 7583686697)) (node (lf 14027440272) (lf 837769591349788726) (lf 14027440272) (lf 14027440272)) (node (lf 16040943823) (lf 1044946171204460618) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 981891930814890000) (lf 7674674294856513683506) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 9150341751067296202780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 1135023662652096588) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259515448) (lf 8707628889501600137224) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506840682645) (lf 1135009371618508858) (lf 7453367414664683094076) (lf 121506840682645)) (node (lf 139100905906333) (lf 9297933724652820332584) (lf 139100905906333) (lf 139100905906333)) (node (lf 778327) (lf 860285394489851912) (lf 778327) (lf 778327)) (node (lf 1056887) (lf 91269397528596) (lf 1056887) (lf 1056887))) (node (node (lf 8486322021408760414342) (lf 819734300642885648) (lf 127556637229126) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 94563100852268) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257831) (lf 860288695843356722) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 909818389160312868) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 891810587452260388) (lf 1138821)) (node (lf 7046766601) (lf 963849490866470928) (lf 8560280156475442823248) (lf 7046766601)) (node (lf 59929625468997) (lf 954857686519414828) (lf 59929625468997) (lf 59929625468997)) (node (lf 1117020816129425576) (lf 882810542942093372) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624369291) (lf 3309923) (lf 8560136018197622521894) (lf 13624369291)) (node (lf 133602945163411) (lf 100063074762776) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361344659) (lf 113254932774984) (lf 133605361344659) (lf 133605361344659)) (node (lf 16309182643) (lf 15839256684) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838675991) (lf 107212853280796) (lf 120958225186866) (lf 5838675991)) (node (lf 136351858475176) (lf 7822257242551085383708) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810525) (lf 963883577471844430) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 7305793433487435923464) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564833) (lf 1117009268907638868) (lf 115461338054716) (lf 1564833)) (node (lf 46734412161093) (lf 963862685005971496) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 882786897200971796) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 9002839851673342902292) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 1098979471933243428) (lf 2483101701)) (node (lf 102815948431499) (lf 9150548910053085855760) (lf 134156257230956) (lf 102815948431499)) (node (lf 8781650092566125297806) (lf 5100863534) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 1004417079266902084) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723143) (lf 3457393) (lf 7674674290458467172394) (lf 5301723143)) (node (lf 7852154901) (lf 138546787221528) (lf 7852154901) (lf 7852154901)) (node (lf 64327135043605) (lf 116555749425224) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 81372987424776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959660571) (lf 837764099630121004) (lf 8560172056890246201400) (lf 3959660571)) (node (lf 138001260109995) (lf 1116978477548535836) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 1117009263874408532) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 8560226073697495678984) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 2214797329) (lf 1135043458626453624) (lf 7674755369545411149892) (lf 2214797329)) (node (lf 98530627489893313900199942) (lf 963862686750916648) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 111057050353700) (lf 1990819) (lf 1990819)) (node (lf 17249018081) (lf 8707745989688981749780) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 1098986069003108388) (lf 9597689991)) (node (lf 7315365933) (lf 774711497837576216) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192781) (lf 1135020364117164078) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 13288333382) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14027071633) (lf 3506557) (lf 108863060230186) (lf 14027071633)) (node (lf 11437512781245968695318) (lf 136347495825432) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9003002017000365523092) (lf 1135043453861691464) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 6936723444023752441864) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164982626875818004) (lf 13086818350) (lf 9002947957855609290808) (lf 10478164982626875818004)) (node (lf 499757) (lf 9298140883638609985564) (lf 499757) (lf 499757)) (node (lf 123709890928797) (lf 1117015860944175200) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224522429) (lf 846758097832935444) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1466531) (lf 756683907067609104) (lf 8707908145663846449220) (lf 1466531)) (node (lf 57729259986953) (lf 954857684640055340) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 12819152934) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 8560235087493820203028) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92918464454789) (lf 3391835) (lf 990907372917112868) (lf 92918464454789)) (node (lf 368681) (lf 954857684640038936) (lf 368681) (lf 368681)) (node (lf 1728595) (lf 100063074910262) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 13959422032) (lf 7584194665) (lf 7584194665))) (node (node (lf 1220629) (lf 107212048302096) (lf 9002839868166017318962) (lf 1220629)) (node (lf 466999) (lf 774704902646890524) (lf 466999) (lf 466999)) (node (lf 104576584825608357357961242) (lf 1117010363385823308) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 97865662087176) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14832345237) (lf 119857706909768) (lf 8117450201319434911804) (lf 14832345237)) (node (lf 1135011022429847708) (lf 92364077383720) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1827031) (lf 891817738707189768) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 9002776801278559600660) (lf 1007711) (lf 1007711))) (node (node (lf 31338833174565) (lf 954842291477266448) (lf 8707908146763358076998) (lf 31338833174565)) (node (lf 120410416439435) (lf 981879282807144492) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781927) (lf 936853737799548978) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 1062940778772611108) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 990889780730806308) (lf 1138823)) (node (lf 128105521160329) (lf 1134986279256686608) (lf 9003056057440805912656) (lf 128105521160329)) (node (lf 114912858300615) (lf 8265123224305089069100) (lf 114912858300615) (lf 114912858300615)) (node (lf 1925227) (lf 936852082962071612) (lf 1925227) (lf 1925227))) (node (node (lf 11611119755) (lf 3211625) (lf 7453376409769309945894) (lf 11611119755)) (node (lf 1089971177395601554) (lf 116553870278680) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8929206032956583854226) (lf 123151745384520) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389566579) (lf 16375513183) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159239) (lf 1008913529384468508) (lf 9003001997752602951730) (lf 12282159239)) (node (lf 16644513960) (lf 927827290380369948) (lf 16644513960) (lf 16644513960)) (node (lf 53332555816989) (lf 9150566958536455831630) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315739) (lf 8560172030501967134728) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564827) (lf 117660831318102) (lf 129754989428796) (lf 1564827)) (node (lf 97926681115943860034904130) (lf 1134999473396187176) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 12819005460) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 103364025614356) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 12616957988) (lf 4630814725)) (node (lf 1053936882281627786) (lf 1008885488885170192) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535523156041) (lf 7516782638) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722712141) (lf 13154115652) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13892722831) (lf 3252619) (lf 7674692304856976687146) (lf 13892722831)) (node (lf 3825508373) (lf 113257214492696) (lf 3825508373) (lf 3825508373)) (node (lf 121510330785941) (lf 1008923970718318664) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117027414004498644) (lf 747672307484622856) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10537361547) (lf 954870334929666092) (lf 108863999754296) (lf 10537361547)) (node (lf 9224227824150620029098) (lf 8265069172313467502620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718491165) (lf 9150566962934502342742) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792886373586534460) (lf 120955406614536) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6509830161) (lf 963849490866044944) (lf 8117504248913009967172) (lf 6509830161)) (node (lf 127008023109831) (lf 9298140890235679752232) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852597349) (lf 1564708) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 9002902902068126203924) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 1098987168514752548) (lf 11208351879)) (node (lf 15906349229) (lf 92364077334552) (lf 15906349229) (lf 15906349229)) (node (lf 53331750363153) (lf 116555749425198) (lf 53331750363153) (lf 53331750363153)) (node (lf 138554371817644) (lf 1098987173548294214) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 5570207763) (lf 13087146019) (lf 114360618450986) (lf 5570207763)) (node (lf 135802102669491) (lf 756690504137375772) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856248672278) (lf 1008919572671742028) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 8560036922513145774088) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020239958036) (lf 10939662382) (lf 129754720993336) (lf 10478164998020239958036)) (node (lf 8389107757) (lf 1116978477548830748) (lf 8389107757) (lf 8389107757)) (node (lf 1008927827197329564) (lf 105015977697340) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 139104127525053) (lf 936830091722522644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88859811084653856798556166) (lf 756683909751963664) (lf 8707773038774536716358) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 94565516558380) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 860290894329774122) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 129752305074196) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92368171745412) (lf 3277149) (lf 16375513124) (lf 92368171745412)) (node (lf 335889) (lf 1116987273641295896) (lf 335889) (lf 335889)) (node (lf 102158438002440724053245970) (lf 8265105215404137693238) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 1098992671106433104) (lf 1990771) (lf 1990771))) (node (node (lf 5704491029) (lf 100066497314840) (lf 8560136024794692288562) (lf 5704491029)) (node (lf 8120639543) (lf 9297933718055750565916) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439131) (lf 1117012562409111628) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283577) (lf 7305739390291907379208) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 270363) (lf 13087146056) (lf 7674737350748855124028) (lf 270363)) (node (lf 499769) (lf 92366493302824) (lf 499769) (lf 499769)) (node (lf 12987084341976450695248) (lf 945830694914506760) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105595) (lf 7305712375291212873748) (lf 2105595) (lf 2105595))) (node (node (lf 2751782921) (lf 1116971880478523408) (lf 8117504252211544850506) (lf 2751782921)) (node (lf 1053955576127045770) (lf 927836086473424940) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500755017) (lf 14966734898) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195179) (lf 846770192460890148) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3547567) (lf 846777889042399268) (lf 1204363)) (node (lf 1044936279962468488) (lf 8265069165716397735952) (lf 129756465823826) (lf 1044936279962468488)) (node (lf 114912858267791) (lf 9298167914032467279916) (lf 114912858267791) (lf 114912858267791)) (node (lf 7181262891) (lf 14966816828) (lf 7181262891) (lf 7181262891))) (node (node (lf 11611119749) (lf 3195245) (lf 127554489745446) (lf 11611119749)) (node (lf 3825623077) (lf 138546787188760) (lf 3825623077) (lf 3825623077)) (node (lf 64327672045651) (lf 954876376337989704) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566549) (lf 1062977062656868447) (lf 8389566549) (lf 8389566549))) (node (node (lf 31337759285257) (lf 92369915854888) (lf 103366441533496) (lf 31337759285257)) (node (lf 11585104750433446215706) (lf 85769423749148) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 68725718605901) (lf 1135020364117442638) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 108860778528776) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564815) (lf 1117012567442522202) (lf 8707908141265799938108) (lf 1564815)) (node (lf 125358554259650) (lf 92366493548584) (lf 125358554259650) (lf 125358554259650)) (node (lf 1925351) (lf 105014769303588) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 9002857866071852417044) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1220741) (lf 3195211) (lf 891820483057057828) (lf 1220741)) (node (lf 3020251173) (lf 774704900767711256) (lf 3020251173) (lf 3020251173)) (node (lf 62127843434569) (lf 119852807847982) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722466349) (lf 1044942872669577284) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 3449251) (lf 9002857878166480322602) (lf 1187857)) (node (lf 7852236837) (lf 1117009263874179096) (lf 7852236837) (lf 7852236837)) (node (lf 134705007206597) (lf 119854284357704) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147507) (lf 846751500763168776) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111123) (lf 1008913530458210348) (lf 111063023042616) (lf 14698111123)) (node (lf 1548349) (lf 8265096193911231774748) (lf 1548349) (lf 1548349)) (node (lf 105181121517887267174711324) (lf 9298167937122211463254) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139105067180253) (lf 8560280116893024223240) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15100813457) (lf 1116971880478343184) (lf 115461874925636) (lf 15100813457)) (node (lf 1035941177349128326) (lf 1116985074618597416) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693637) (lf 120952655151140) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8707773011286746021908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3277139) (lf 1062960569982205988) (lf 13356032135)) (node (lf 11142328842320922066958) (lf 1008898681950502936) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 101553310987325458780586000) (lf 123152819290158) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211051) (lf 13557555274) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013707411) (lf 89619861930000) (lf 129753781469226) (lf 12013707411)) (node (lf 100617327796375) (lf 7895963154052764991516) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 963886874261880908) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 7453250292487068925960) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12684861595) (lf 1008913531129298998) (lf 9003002001051137835064) (lf 12684861595)) (node (lf 8389107741) (lf 6862963506918730334248) (lf 8389107741) (lf 8389107741)) (node (lf 1135030266232471708) (lf 666607518017028104) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872513899808129212) (lf 1044916484390027284) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127005875298439) (lf 7895981161854204739600) (lf 8707800060372300988486) (lf 127005875298439)) (node (lf 1663051) (lf 9150404810258172526636) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 945849386612178986) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3522847) (lf 8707908119275567382548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033517067) (lf 3440993) (lf 1099008059235991588) (lf 5033517067)) (node (lf 1466419) (lf 123151745138712) (lf 1466419) (lf 1466419)) (node (lf 133605092925651) (lf 102262098165818) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 1044950569250971730) (lf 16577896691) (lf 16577896691))) (node (node (lf 954848892909928580) (lf 123156241842200) (lf 8560172053591711318066) (lf 954848892909928580)) (node (lf 991289) (lf 954848888547033116) (lf 991289) (lf 991289)) (node (lf 138003407855819) (lf 1135030259721961548) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 8707691939896383438856) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 221199) (lf 963883580894396494) (lf 111063291478076) (lf 221199)) (node (lf 581699) (lf 7822239234749645635624) (lf 581699) (lf 581699)) (node (lf 12987084341976450596896) (lf 1044909887320743944) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105535) (lf 8560090972305744085012) (lf 2105535) (lf 2105535))) (node (node (lf 3825541157) (lf 837748703044780048) (lf 129755928952906) (lf 3825541157)) (node (lf 51132727140427) (lf 1116987273641558060) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500509225) (lf 1098983324385181746) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178801) (lf 936842186350477348) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p36710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479a981c3d50b720e6a980c7810eee1c1297fccf51a06145467d52fd8f321cc297dc3730d021a1419b52f9838e01fc11652f78b7e0e72414c87910511c862cb85990e414bd607b8150a5e717242f392c8885f15ac23180b7085d22ae46588cd11554bc63ce83788ec7027404b876300ae00a2977c37d081616fc1cc52ed8b7a1ca432452eb8fea1f82974c5c920994b9e96487ab0f254b9637986fb0f254b8e03f822a8c7f4b8c31e863f19fd4b8e5fd863b183d4b8697085c50b82474a970d04d0b7a413a96fc5b10d46194296ec0eb09311f0e3e18822a5b700c41cc52d9a36a103c90352d78052496c14782e6a5ab021c1fa52d3827604dc1fa52d18ade196c014813503451ff646a87fca59f158c2be814f259b21f4965c8cd0fa94b26388870f0b6102ae314866a814f029c00780aa83cb072c0f252c7810e0fda962c5cb0df2183a961c13109e14b0604383f8a57f1c5c2418508a57b17243128654a577206c441c88511054ae601f925300514ade386813306394ad62b5854f0b0d4ace2b683730e3e1e4a1d1c04307454ac6355875ca55f1a3c0758296a55b19fc2d886cb0d6d4aae04685a50b46167c11d813d00514aa60f892a783a24a9603487e30f8723243e152a3807e03f2950c0cd01450eae1d591550b964a8481343aba04e0eac950d15905860afc1568f8b223e43a494fc0df253b00fc383c16d01f91c0e38387790e054a6e3de87e4a53321a446a87caa52f08240e85295a1862082949c7570cad4a46101823f03a14a3e2c9889d118e2222946c203204d4a1e0669146a5070afc8ac48a187321924416c8250f7b22dc45047b584b642c234bc66f0c050eae2e7915707561ed481385d3225600dc2d9882d204e173c12691568757409c2e9912b006e0df42e791570b661a5c3de83ab07311ef681385cf22ae4a0c2e9912b006e16cc41487bd0fce20b610181d08d2f101434b47b58fce1ef441487e10f6a20b481385d3225600dc1be85cb22aa16cc2cd8597250e3e2c9468399080a103c205913f22a6451c0b7803f0146033477d83f70822105c89b85d900920ec2946c5d32256172c8aa859d0b3616547038e0b07a20f1c1ea9147226e3bec02a83bf0076107c014925301a201ca943c7e70f7a20a481385d3225600dc1be85cb22aa16cc943913f080a0e641e883c707aa451c89b8efb24f3015401c9278a50f174c895859b0b2e4a3494383f8a51b409c2e9912b006e0df42e591550b66166c2ca839d0736102c1e383d5228e44dc77d841700aa0efa943c4a50956454c2799150a503409c41ec2ad22b11ee636c811b05cd0eae1d58697810e44fa1d5d28d06fa16cc2ca807d0046005c9438821104a1ed43dc883d1112228494091550b92172c813915722b2070c94186190c920fa434b84110b260efc1d59136a5034a3494388210f6a20f41be859500fa008c00b83c7226e0efc20883e90c3e4a02946c037204d4a2e1e89154a50f0df42d9859500fa008c00b928722b2173c2e5915722aa409c30c83c7250644dc1df841107d220f43da87e1113a4a260e885fd0c894a1e1be85b3073a126c93b84a909463e2c8a99151250e44dc1e283c9228e49ec77d52878046166400f8497028612542ca8017001e381c70583bf09ba02e40d1816702094a1641e88c710414a0e1239281810a42c293fc017001e01ca93ec83d118e1f8293dc017001e49e60668072a4ef170c01a84af073949d62d68599074949ce36c811b09c949c61619158a4df1bbc37a8792a4db01041d15269821e1b0c09486eb020f1f4444288c282031c4c284407b820e0044080407980f6003403c458b8ad6162a325c38924d1191e2f3821305b2016c0f3458d8c961634323526ba4a603f2934c63101220fda933c5b10cd61a043c9525381ba036c0d1523b8ea6195a3b1c15902c6025c0d180db24751d863b087770ec548ee0e580a3005205640b1923a906b073c92947f38ae210ba3dfc7bf0fe51fc63f8887910694996463883ca1871ed441647f7870a1fda7fec61b0c323ff23fac8c70fe9001e00380030c3608aa42fc61b0c32430a3ddc7bb10bd225e2ec83b08f6f1edc44b52638b9a4982417c7b7105d49861c283a2a4bf172c2e6904e8fef174c26283a48fdb1fb446487f68fd7231c3f5525d91021f2645887c88cb7045408c80288caf196c2cb8656a4b7045c0898028a4b31c4c09d8508a4af037c14b46bb80da01bc01446b58d76166435a4a9185fe0bbc17e8a90a4ab19cc3389160a4a7037c3428296a4a304dc09d83f8a49f072c00e85a303d149361e383d51e3d448e169831083a3070c0e850ef8396168414681e891df43bc4779122a47f48fc926829d0562404a926d0f3053e40d2477c8ef207a0a7c87c524b8efe1ddc117833aa1df43bc15a829d05624072924c77f0eee04e419c48ef85460ae480548db91b6256413488eea247448c877d0ef05520afc80450efa05e0a9487749e984d609ec4f45123a03e43941569122a33f19c4339919e943f287c9209245248f325c22d8a00a48b115421f8cd6943f287c67d8a1508ae326250fca1f248733142288a08943f11242268437143d241617e82ff12094906225844f0876328a91fd0e7204a0a9488e48db84d609ec46d523d80ae48ee02d81a293ef09ac13d89f6a47301041d25237807e041291ac1b906f1) (ReplayFast.packedGroup 6 0x161a9d1c6d10f254e861f0939f8cca104a9cec71906724e6e3448792a7331edc3f153978c5e08ea9cac71d06754e4e097834502a54e46297879b08ed4e3e3c1833aa71b1c2c18f538b8c4e08d29c4c5d307494e1e0dc87a90afd4e163999383911a20529c0c86b09b14dfe0db806526fb15fc99d8128a6f701041d053798fd220aa9bbc5430b0d4dd61bc92e302514dce92d82e8a6e302c420a536f886a160a9b6c71f0a194dae04d809500514da601f80a2919f1c6409e8291067913c631d87990a6e04c438483e10e66233c27853678fae1f3c09248d18e661f6e3ed88d0a6cb02dc069536380a607929b0c5e703c94d7e2e8839ea6bb043c094535b837a15442c45359837a162a9abc13b0a154d562f883c0919f204446753538ea6134294dd29b0c914d460a2871f0a154d3e0798150a69b206c441857ea69715bc23e9258a693154496f5347a59a054a997d2bb08ed4c6604380a8a6071c4c28552f7837e161a979c1bf0b154b8e3e8881aa5bf06f42c352db88e213ba96bc5cd073d4b3e3dd8826a587223443e52b18a1e161a954c8290fb91fee3fd87dea5231ecc43d48d5809e01440d148798e1221e2469c0eb0d1e0a62466c00d00320412465c88d0e6d1d8e01f876291930dd496b48c78b9e4b7a450c37d114122fe0e59318916f06b496748b1805e4aa22bdc7a10af522be2b5932e914f00c4981489783964bca449c37d25ed22461be92da910b187c97148798aca4b0a438c37f112d207e3d592b08afb16ec9484229838e08a2116c1c7045908ae0e3822a87d70e041f544778ac615f21d6c37f07590ece1bf83b283b307140ec41d7838a075a0eac1c503a90fa61c083e887330df41cc439786fa0e5a1cec37d07390e0e1c18476875f0dfc1d743b186fe0ec21dac37f076911ce1c1847288f70e0c23d4475870611d2278c56509e1104e2b48412830f207c0c3481d903e2072404c81f10111f6644287d8909b22144264811910a21c23e8c8850fa11fa640887e88f8f20443e3485790f2215a430c87910c1223e45888ae909722c442545df917e177a432c8bf10c9201645f880490d722fc435483b917e20ea446c8cd119521be466886e90c72334431477591aa1dd23d9c8d50f6521b646a886c90d32354434484791aa211a405c8d5101521de453887690eb22dc43a4855916e2152420c8b71081200e45b880290a72324429480191922002444c8c71111002e463800a90b3231c42c477591a61dd22efc8930bbd164e44685929117222c2c948899112164a3efc8910b251f764478592830f1f7c0c347b38fba061a005c7b300151f560d685630afa21f446687d5025e0544465870b0e6221ec46a880b055e0c729a2c04309820e92277c56509dd135e2b384d689ab159c26a44d98ace136220ac56908294916225924487cf0e041f343e587020f9223cc38308f14d0e2b1857a8aef158c2bb45798ac615e2998c1b9266141161b99044820315b4080531d839a4c72837c37320dd4c6e1c5931aa5d3173497452f98c3e4be2969c38925a54b561c492d4a5bb1a3c96e52c187124b0293bc37d24ed4ad60de92b4a58f0e249635275808249d21d1c385074549b61c2926ca57f15b495f52598a964962219c571086508ce0e68232846f073411b4235839a08d291cc389247114162b6850487430e141d043a5870a0e921cfc385073d0fee1c483fa87eb0e241fa43f387120fca92bc1cf24ad10b62b8842c885715c421544318ae210c2172c37505c90ba61ba82e885d70dd417544918716124219ec37306790cde1b98336866b0dcc19a41e78396079a0f1c1cb03c507a60e581e88473073411c4293839e0a4a14bc1cf052d12661c5849889270e2c24941e1839607821e0c387078113a62b784e889cf15bc27344e58ade1392171c37505c50b9e1ba82e68537073c14d4295839e0a5214cc1cf053108ee0e6823a87870e1c1e143bf870e0efa1ddc38707750ef61c383bc87ef0e241fb43f987120fe224bc38b092d13862b784e089c715bc27145878ad6161a286c56d0a1914262b685088a0f15b4283450b8ada142a928c38924a116162b585848b0715ac2c145898ad6162298bc38b262d49ce2b79272a55f073c95747b986ea1ee29a0c04124c5191e0e586468fef010c3fb533f8b961aca99ec125267721fc3e7c8bf0f9d4ce60708104a66f00d41cd53358b421aca403c8bf100d4cce02b81a287370df41cd53318ac61ea42bd532f8a9a161a925c14124954cb63d4852901e64c94966932a9f973f2c25384a31f513f2e7e584af237d12561c58494a65706ac1a2812f02a1470625391c0a6531e842949325035a221c0a887db903e1f6a822c715066d3d667ac90451ea21284824457f8ac615fa993c87f117b22fc45e53258ac606b4294857aa647179c30752239fba47342529222a6431de43c08758892b1a3c24a531f87160e1426651919f3e46442529174892b03ac24a531d871218c42d8433986e60ce23fdc8110ff54c6e070849680e3005400e8070a6334c5402981e6a62f15b42b78490a62b17bc2f58792a627129478a506f8e2a0ce27acd06f1eb212747ae506f89561294837531187161252987c89b0f8b21e43e2530d8396179c0f1433b86e60cea985c3730e2a0cea984c7970d361cc2983c5b90c094c1698291c7079e469a982c3d50792)) (q (ReplayFast.packedGroup 6 0x222e1b9837510e30a5414985a1105700640f4428786e60dd414347df86e60dd43ef428986e60dd414487df9c8a521c6f547c784760962144d4a306e60dd41e382879bda521c72b428586e60dd475094871bf507260e48e8a8507021411d427582e609620e4c275050e38d47478283050a52fc0e4861b1aca518c108829f1ba907261418285039219f41444285806e0a14a518d711c8e0934a3183c703d652e2144c03729460dd43e381eb03c2078ca318289002e167c6b78d7521860fe41e3882109e60e642078d7a8f8f00dc14294a3049a07443f187b70cde180c1e38e4c83930a0c01b837d050a072444587df105e1fa414481eb0b2709340e84289a9460dd40f081e328c6011400b859f1ade35c41fb83c7082221c2141c03706fa0a140e484050c32093414187dd0fbe164c41487e90f7a4a241cc4285a9460dd42eb85d903d2014c6b7428386e60dd4142828318cd0a1e13a94a306ea36a46b08dab1b9237141e3946300a617640f581e90cde1684301889511321ef41438dad080a186462182610c890a1e1be81c9297e367c30d824311120a2432242758392528c1b9837504ea07ac10481e103c636a46d58dc91b8a011400b859f0b42175c1be803107aa08ec6cf861b050e36b41fb841110e2430c417882111162244144c67d0f8e36ca143c61b06fa07241b98375080a01fc1cc88211112002c144828718cd09d6a5482751b6d1f1e1ba840f1b7a12d42798087092e0fe400c83b38b3e07a213ace35005e17641e7804906fe0ecc453882b10461f1c3f487b700d2074413a8602876700bc1e7804906e6126c1d98e8f1d02074415582a5047a091c6c394891bad3a062ec83cf296d0ece2ec837f03920dcc1ba94bb2916021411e823b03a2185c2cf85a70fc207a4861888900320ecc33e84d326223a02a5fc373297b18c4048823aa97702141b98233047a52e60e894b78fc61edc34b54b59b9e52d42e983750b2a07a41b9859900320a6c6db8e95055a37caa5acdcf06e60dd41d19261001a00440f485a1053636dca59cd97055637caa58c9ed04d62852a57c59f07ed52b61b98375290d52ae3dd8832a953528c72654a78466374aa52c2351ba5528e1ba94a18be2017c0f4549f8c4a4b02a4ec0732937005c051549984b202a21d6c5d90759525e27992c0a92b01541e054938ba612fc1cf549186e60dd4a47c0eb0d1e0a6aa46c6250ca1522e1b9947a97bf0bd45ef538b86e64e2aa44c16d06d1521e3428294a90b007c081546586e6519403d548386ea0c42a40c5cb0d6d51fe0b79236a8fb1a0c3a886b8a8f702141195479879e176402483b2a60f0f1c2ec9306a8ef17941e043838cfa03641c15475897a51ce0708102a8e31dfc3c58700a8df519c187546d807a4982a35c75306d551a61ba830ca8cf1dfc3c586fca8cb1aac1b6546386ea014c0f0546186a64bc29bcd37903a14e6e346939aa8bf3e248a782c3204906a60d48152a8bb174c936545b8ef2139aa2cc46328af1dec2c55455a64e1bb2a29c1930a194e7e058939ea8a31b0c08784d8a89f051438f8508a89b1eac3558700a7d71e6c9f5544b8f5e1c02a24c0b3016a00a2a23c54f288b1ebc96f5443825e1c2c18e544186c64c2aa1fc6d705d550f628983e1087247daa1dc7af08ce162a168c6c702220b4226bc10f0d86135aa1cc53711a14b0e961873691a30d344685437a86e083c100902aa86f3bf41018ebca86b21fc44088bd111e50b637587710ce920262bf942d1012221aa15c65b09cd4ae604281cd257118fea15863f183550ce291851d1a5950c622a843d167150be2218b1ea68f4d1c9a1542d85f2043436282d0a85718fc6a8864119f550a62fd8bc2a84f046c27454258d861b9aa11c0e901ca068aa10c52b0a5a144c5a7541f88fa1382a0ec43308c9506e295852d0a4a2d12a0cc7a126fb06cc9be5417801a005c05454138362504aa0ac1bd0a9e1612a09c3530f3a504617e8378a81f0dcc09c81a2a81b04e419d53b1a1de4ec29e7c2370cce4f3aa04d4091a9d502e9f788eea75f0d949d754099a0210e468e5407827241baa02d06f28071a1435b46158262147497a46138c26165430a540188fa1392948c563021e4a442bf53f7a7ee04fc14953ff8b9e1aca9fec04703b14fde95793f7052908e63178238a7f703c40d38150a72306b422793908e671c243995367a6ce055a9fcc80f02a14fde3468508a7eb00ec03953f382260b8a425c84b11014fc6140831ca7df037c14953ed8236139a9f5d34325861cc29f4c38b0712141a9f3c01901f94f9634f80f71fb94e069c08848a7c704fc0d153e18eee1dec28593df832a1fca9eec7db02a5203e3ec880e91a304bc38588d102a54f6e3ed8730814300fc05047d58a5e1f529ecc1950a154f5e23e9272a73b0dcc9ce53d5a3323e5c257916ca7a7065406953d1807a0e829e7c6310fe54f362f683c0a797037c08153c9837e4f1e3d6858aa78b165c2d386b6a77708bc9dd53c390d621fa85bc247216d4f060a993bf8fb2206a9adc7ad26b54ef6434887b0afd4eee1458028a6931eb49a453b9826a04dc35d53b781264e3604c92d0844b0894097938ca76b04d409b8028a71b0d349c653b381c64ec616f8296a75f04e498553ad826a03e40ba53ab8afe4cec09553a98ef21e043af53a78f5a1c543af53a58f5a) (q (ReplayFast.packedGroup 6 0x293407a8b42aa6f14a47e9553588e214747e652138c6202442a583f89f873f0c83282c3242554ce33385b0aa631e0c3f9552f811e13ec1fc552d8ef61e0c3ac552b8f561bf29f1c56d27c54e4e0d59392a77b1e84a1244d78f4206cc9de84d6aa530f1c99b55278ade15b4296851719d154962b5856f0ada2c9c5a385131691548e12a80a4aa434b54731551f8d061262a8ec6852815546e34286b2a97352e459f551988762e92a8bd2eb25f1545606f8104aa27174c1cf551182da0282a87c6ab06e1189e31382552a1b021411b54a3893a100ca51550b897a531aa84c2d30529541e2e8926c9b9f16ec1018dceaa0b18644445503852e0cf2a80c2fd29ff0494971d2e306f153f634e8d30a9f7007c07e48b1808e22c2a7cc0df01f953de1ea8890a52f16ec94b54e18b76074267ec1710ad615b426194e0965f2cbc28b8cfca9eb014c03b54f3855a37daa78c56b0ada14742948cf2a9df13b460554ed8d0a037c14c54eb8ada15c496a54e9a64e1baaa73c10f03661e6c99e93429af716546bd54e59a6209ac62d54e38ada15c4048863107f553863aa8558a9bf1a1414c54dd8872110c55540af9542113c55b40ad815a02bc00554dba7061cbaa6cc56f0ada4b72a6bc517154d535601b93790739534e1758310a9a315bc2b68ce90a2a33c2a67c1b90f521c2428a835328c253369c18730a997096c0eb54c981c21262a63c56f0ada531a98bc683262d531e0708492a5bb0e2c96e54c58ada15c4a61c62507e5530602a83bca97f1e6c39b54bb89b20f3c37554b9968a145459e54b78e3e051419d4df18c3216fc6f854b58a561b9c9939342a967072c10d535580be4d52a18d3270dcd50bea18942f162d1a5e1078696a9570b4c87782969d7701340eb4ea79d4e0ab41578ea49d4f3a9c1618ebaa95317941df54a7a95611caa52c7130a09528e2768ce0a93b189c32a54918c620fe2a3ed39903a151be2aa855f02761432a35c2ad1f01509e9398296876317641e780490761079e16981e6a7fb176c9fe46058bb20f3c302540b85a60a5a9c5d22d058641ca987c08f01220cea983c6d9284d4a262cb8595082e0efc750c01707ed200e117814106691fbe0eb827d10061fba72bc03f020a393600f80a89c8f0dd40f5830c9bf34b3c1ce4dc983da07426e2c4f3263537063d183791b7b1a843734db386e651aa6d6c01f0149367e6db80d52965360e129948a981703646054c8786e605cc3aa836c981719f423c48b58ea2173c35c4861880a186432447dd854a37ca3c8c5cf28f91a8640e88c48cef165c2d386b081ab37a46fc94911b6636a41b9837505264fbc14a80d5003e360c2d086770b4e1664342823b1b92367c723879106da0dac0b982570d4236f43938dc48f2337246d98da91b0612943c383730f221dfc39186a106d205cc92c8dbd099e1d64a4f8dad09da321c629822718151a8625282571b8a186c430837d00d6071445a87dd0d42176c36e860d1b8121862528861105211e493b84eb080a4b046d64e479b92360c1608da69c6b1fac0eb4df99bd237e42e18da89bff005c0524dfd807252726fdc011003e028a6f8c39d105a19126f4cde91be137e6a568e949be3365ca5682c31d2937b62e4860c9bd30dcc1ba93ee9bab0dcc1414dd385863632301c069261e180a6e7c6730c05222e44587e09b431764301488ba4ca0fa23e1c68326210726262810280d7373ca5a81c91ba601ac3e183750bce07a400c800d1116372441a8da10e0e0a746d3488b86ea179c0f48019001a0ac414f888b0e0e37a26d5c16d015135862d3823a8f87374c6db82b71b2d01ae6e98375261a07ac10a94a31baa37b42e182b91b5635846c183c90062047c257806b0f860e6a6f6c2b91b5137566e98dd51c69379e0b780a29bab0dd42f381e90032005c022800d261a07ac1098215294637542e18de71bda375c05f869306e60dd4051816d281537b61e482b91b55379e15c8d609baf00c41cd87c300d1375624d81029ba70dd498682131c0d1fee30f87fb25f1361e1ba8a909af7167c32c41c9a96a07246bacd750b7616e46d44d759c7a171c6e041c9a96a07246e74d718b3e19426b7c5cf0d62169c3284d67821e50946b2c1070249319e31292c69133173c3a886b0839307840e4406b809201aa2c9c5cf0ca10a262d386b283c30dcc44581e11b5237ac14482a5055639147078d8d0ea605b41b641e183c236da143c68301c212f498841e186e6078414382a51d2a164c70d87df84ae0daa2c9c7531c350a1e44594a31bfe0a1c6fd859303d60824a318d668b271f7c01b859303a11f7e1b9823d2716374c122946b1bd1164e1e385cf0fce1f8c41487b707364c1c24d86dd0d6e1ad434187511be212746fc41e1806e222ca518693055a0ae46f38ded1bf60f1c0f081eb0b261f9c3f188290f6e0e6c34e93068b2707442be823d2716374a0f0c37528dd07260e4888b051207846e082ad1bf507866db888b29460dd415680371bda37f41e38c6703c207ac6b28592851336a4142c2ad1bd507260e482850512528c1b98375050e1f7c4458da11bfa00dc44c859f18ce07840f58d6503a208f412394a49acb07ac2ec94b698cf22642cf803706e6005c029823b1ace374c1048e81048e074244cc03706e60dd40f181e903d6005c0298d671d02074411e8247294d) (ReplayFast.packedGroup 6 0x4146ad483012b1141060fb8feaa07f10144484ff9a4b201ea7f7c10d26f93f9620e95c29d870034ae447fb8a9a119234ac6950ce2414234ad07d0ce641a20e2d5c70b9a22fc4ed85970b6616545ae82170c16084c7f7958b25d219acac48419083a56fc824903f1d86497c8208fe5038a1774a8681731ff20da418c86950ff53b0e1e484051d854ba633882ed067e165c2ca95931fd254343358fff016e096c0698bd5034a4d327f7c2130c16085c0f585cb017e165c2d9859525d23b2c83f8fef008e573c1e483d320aa41a4ae8c41d0cd5573e5fa869d1bad573620e95cb80be0efaae4c08302be02a2ae3d0750cde41caadbd07d2b6e3b2a828c66f20cd40fe81f840520a1571676683c920ad570e76390470792414aae0c0491bad56fe1358bcaa0470f2481155bd85ee29a25b2cb652b770c1c1d55593837e165c2ca9592ab7300b476055b7879e4152adac7a12b0956cead88c1aab371e0c3bd959aab6306c49a64a4f84f2293aad7c0e3034556b69168fd5055e4442ad5c17100f556a61358a66ab4f03c4ad2d33d0afd568e1d484d896bb09ac13c8b5cab4304a4084810d05d22f72acfc17d0299567617381090251566e34e869b181e5634611559983724d32acbc30114e90c261848a74ab2b1fd444250b58f1e1e340b6926a918342d4460559381a602dc33552bba6624aec91a534d8f524d3491a559193ca563e1348bd6ab1b15343ac558b84d62f22ac4c26b17b12d9613c8b64a6cf03c40d3936693b709ac13d89daab0f508c24c53e58ef61e2437e48bf917e4f9483a5585a9d215fa579c0f515e54f969f285cb20e54f963c1877b0eb640dc12793e518461ca483b53e58f061dec3ad9037049e4f9282ec26b17b5412682e9049080e410282ec405081e4172ac1c05529515606993857eaaff1bf4610557d96c655ee1328bd6aaf31e7c36286750dd622f44565573910242d64478674917f165c45f9075216a55caabbc2ff05fa2b3aabacbbf060e2982ab9c66f0b2e559c80f903b2a1a518aab8c6a92ad70d4c611556785fa29d2ab0c27304c2318a9f2c26b06a62f6a5f2c35306822f925afc2fd14ed22fe2cb88bf20ea2d7c85ac24f048654347fb4235846a42d25afc66f0bea165c9f2930f16be0872a31c783281a0d4457a4b5f8f0600e45af53e597fa165c9f285d3207640c4202840b206655bc81a53e58f061dec3ad9565206d4c3e2cc85970b2a518c169882b90560a5a81dc34117c540161358aea9fe31e0c0208b5faa1a2d7a7f3c0e3052d2d7e19d940d028202a245fcb5f0cde40140fc820f2ae622fc12782431fc655847fb48bf8b2e165481b88bf0ba63f9c2058fe526c63b027f3c5d30b2e0d045f1956b1fca3fa4202930f1fcd22fe3c1878d0ef61d6c61195650e523fc476688bf28c540162cb87830ef655c45b18b9f0eb6093c12185d320623fdc202840b046a40cc987903496bf559c81d859716be0904a86900496bf165c5af950d27c955a6066803901494c3e3c18419261e0fda9f2cfef200a096c5ae4b5fa07616642cb87832ac24014ab493e516be0c6c80d557384de2ff2ab8cb63173e19045e0556f88324b1a5b3c35316cd55b602a83beaacf07e410795671fdd55ae2cc85970f065584ab4d46306760b4c0738296aac3165c2ca9560aacf16549b18ecaaacb308c1a38be2aac71ca4611556183ca005c11b54638f060cdc19c808d046d22fe16988bea7cb16642ca82d303ce006414d476383961d8a3fdc3810ff54eae0d993aaa52306cc94848c98b5a2322450c5bf114137c62028df08d2f16d434b41e19aea0782740c5bf1d014ec602d93b0a6ff14d49f247d588ae4dfa1a5c34b0fa922fea3188bea3e317848f855298b7254a2430c5bf10c150ce28b9432a74302c49d0457b8ac615ea4b3c5c712cd1e4625a8790a34b045c8d25297805e4a5aa78c53329e14ff60fe93fca8870d34a2152598f5a22ba453c37d114d22160e38884a46b1ea491a50bb8ada49624b3c03707312476125823f217524364868967068a2472486c34706b22432aafc3cb07a240faaaec3cb20a5556e1b5837102720cf2a7bc5b929ed55660209318a86f50dc0ff820d1d914fb636c93ecaaaf17842f18792aaab1734a3653918a924e42aa9c6c5059d4e4623e954ea5871e9431d92c32721554600f8011019e05ac051554f82761422aa6c1bd0b09552e15b82bb1d9955262d1859b0c19551e02e83bcaa8b55141e983cd234d551678f83c51e29550e31483faa3e318842e485b0a3c3085c03c51dd8bd20efa8d4c0590345284e509845708aa112450a4a13a35228dc2258a12a35311642268cfaa34b076c1744f2f841650da790cf211efa0a947ad4f21857a0a9c80a4f1d837602d40d14f13a34a3c4c79783cf1e413c4e8d28f1d1e260f2c78b51a5a3523cbc8d28f20a3533c7478751a59e5e0f5c8d24f219e4246e2797c3d31e5d441688283c7078a485a882d1f107a247820ebc5db03ad3ede7db82ab058644327dbcfc9055a3dea7bbcf77055a0aac7db4f779eee0b0c8824f2f87aa0f248ee4f2187ae0f348d44f1d9e423cbc1e38f1c9e430f441e28f20aa834e6c14c553f8ae202dc0d1553d83620492a9dc1cb070e17c49645539835606d40d889b090bb21d442e4d3d9a7a103c20291809a7b45bc20391669687158c2b38d3c949b)))) (q (q (ReplayFast.packedGroup 6 0x1b8430f85df0cf21dd231bc5b303d600bc0e887e70f8a1f84adf95890f3e197431b8e7310720124add8066907349943fa9125234643047148839235939ce1e48f448c3b57c40bb81c50b2e1654ac990971e2e562c335950d1e56088c30595890f3e08640e985cd0b9617d40f581c30b66197401781d10fc23b6473991bb229a486486d867506fa0f2437088ad1152177c3ba861d0cf319e44444ed98b6607ac01781d10fc249943fa82230c1656243cf84110b9a172c2fa865d219a0e9c2118ed91c5a44a48de91af218a217c41cc6e100fe4be41ec83eb10721c343ba4ed983d6562476c826b060e299a76cd13d1db242ba866d1d9079246d284bd58b08aa42061358bd49dcf3b9c75a909304b6431a773c02f03a21f943de87e710520f2475a8ee704b64334869840510c257d45ff4ee7a12e420476cc61900fe222a75ac7830ef62f545e5863b2b322f6c19f875a910b3ad476c8ee71e523c8c3f6c25b1d761fb444250dd8bba0ed2850c40511253d1620291d49e7f051409e84969e4f22c48504f1785da165c2ca87832b2619aca8680b715d7034c0c481bb04d62bac5ea4bc985da09ac5e4488b806e101444581d0870347f486e83810b6600bc0e887e124ca070c30d807f07d2101420391c700820e848f380490016489426084b31faa035c90e4ef3816e497c7894bc9843a07ac2cb85952c025734ab7950d17922f2c779866f2c063c9c20284071e2e3cfc2e9804107423d1426082c31d65580e2d9802f03a21f843fa90dd110a47f2779c5b31e7600bc0e887e10fea580c4428ef2ac0748041e791d6ac03165c2ca87832b2619aca868bd5016e034c0c481bb15d72bac0dc934d067e0d1419d8bc6ab2b56540e855ff805e4a5c1e78049254957f608d82e8abf7165c2ca866aabf31f3c0934e359c6a1f82afbc01900e53ba67748edd2beb1a644494f319e6248541e791dea1570aac85555f38f061dec84dc3650ebd227601b909a800f227445287f50fd2001c0e85595ab2a1f82af8c2712be149760db857f24ba030a75dc5dd1d7557c64ed9590abdf062c2c555ed867e0ce245fc0e7117d55ee0d5835925e1515e1c791c890df21bc40a5455857a4eaa8f4d423092d426e9bc8966a12b3cec76cd1c9079247a275ad0951d6a3b62779d0d1079e438a0bbc26f02ed3ad61e4909a9d4f3a9c75a82ab1de52d760df877b0b0d15ee0df945682f31e0c3bd875b0ebe1a4c354850f184251542bd417782f22d74abd415582aa05dc0ab4b63806607420bccb5d16c504ae21a858a824f04ac0bc8126abd751542bf55e982fa0542af3c0eb09910d2e3cd834aabcb00041cc55e395260c1c64d55a1ab42554a7fac2431fe9578609e86baabbf2a441d555dd82e60dc2aedc7a326e9495692a914d0cde452aa7ecba729fa2ee2aecca6105ea2e0aadbd3051dc545868b08eff07aa44c29bac1b126e956863e084492b3b0984621558d855e3d2282bd0632aba41ca807d0571ea60abc80740a5810e0292abec03d00e5554e1399552aacf3b1c83183d3208d41066668cc5163e14bc95d426f84e609ba0e2c1c50b2e4102aa9c261186d41e60a2833ca0bf0104ae45049a092417c826840320f153f621c8b9e84df09bc1308b76a863017c0f24eb79d6e07e47645041aa1a3fea801d0411d8d09c613982709ff741d412190009d733ae4adb824320060f3c7fd4eb99d96090c75c4ecd9d4e3b32947d06904863ffa926c3790d421baa815d5991a55408e3c1877b2b19408634e80f51fb1369634d94310afd2d9634d94fc92833ce49268f14917f0c8c14c47fd859219aa3e0c26118bd1c960d986c5021a1e84392427184e209844fa47258afe21fc3e78807117a554c09282af0dcd01a63e080688dbf4c1479c45f7a41219bc90542c988c6564a12fc1bb08ca034a0e2c8bf038a0b2412f43098f120b16305870484bf2fcc184902300c60cfc3c48b651842097c10a8a750f4606c41838379102e1f3cad0425fa0460c245b28c2100c6086c0298a7503a61e8c4a08945067e16cc2ca865d0f1206c41838379205a36948158817102617dc3e788050ffa04a40c18bd703d2097cace861b058a40bc36f87750e4a19e4947864296cb1dec3c4860b0dfe174c3569567181e40841c78bfc86132d8c5b28c2106120eaa162c27f067e1a4c1624b658ef61e245b292e98ef61e2438250238b2a55f411182190c1617346108bf32b2e3af4810902307a657348124b658b961c02164c1c5117e4ba41648b64abaf1e5c34d86e685930cfc1648c210422018c53a87a305da1e0c3bd878903620de440b87cf100a04a40958109021a2f74175827f01ea03c41628c0f15ea1a4c34d8c230aa61d62164c2170591575683981f91fd5574e82d9075080a411aae7c7a12b3706cc2bf52e985da071445f833f16ca4ba42fa85cb0c16308453a87a30f061dec0d88379102e206c45e88830dda566c34d8c1b18464d0c2878758a5d322fc0e28b65043a4ba4ad9c2ed067e165c2ca878314ea448c3358bd704d2279405b95b301a654340c481bb067a0da2ad9c43508c656ca974c33f05930bb43bd878914ea1bf434986a90d5a308c607941301ea205c40282c8a4bf034c21681bb2ab12d960e2957c949f10e4ad841c5838a571c527860b20a2409a527ca4f0b961dec3c4870116c9408e81090231d79) (ReplayFast.packedGroup 6 0x22344618ed38e5e1dac3734bff8bf655e23fec4550ff91f260788a4c80cf019c0bb40c38f92030a42fc1890a1108d69c0841480cf2ffc0e280670b92173c3bd87890dfa2ffc11a8270870304f4ad78338846b08d403681b117fe09841c0806300ce17442cb85950cd630dc63186370f460c1c3e0885f0782317408792692bb61b84125955e90bf0c1c3d185970b2a19ac05b806d04c2018c3c7885f0d822c0a75ac1bb2a7d2ffe1c0823500ce2ffcac84129a53204a25ffc5c90b9e1dec3c4957f14ea2fcc03185d10b2e1dec75a8c1b037e18dc603865717fa161c2a68543181e30641f98bfe9d6b0c1c3d185cf0d7e4eac75a80f5181d3b46297835925753ad618387a303621e0c3bd857f2b62221c19f881d28261b046118af50aa61d72739c54d09a1217e0dd885e93b74d2432b43818702247613889da87030e0448e4bff871e0f848d84bc9822a125a575cfa91f660f1c7ea491d84e609ac48e817917a9247603385cf0b921dec3c486fd1239251688291bc923b019c31a865d2b16420448e9588916f05f445b49418a16141409f9310923b17ec0dc830891970d3cacc48b38a5a22ca45dc7a911674cbc91a48ad911a22ea404c1b3101122a63d2857e910b3ddc80748618a86142a42fc59d0b364eda36fd305128108d60bb95f10dbe08d42ca80670b2e19ac2e88fe500ce08d42e8956690733b1482183d520cd08d611a86dfaaa60b26ac58bf2846b0b242cb85950cd6019c2e4823f0ba21e0ca868235083a56da11ac23f0496172410e8223016e17442cb85951de6034c02f8189037607a4169833d06d208d448e83d51db50df6533826b14e90b262cb950d00ce172410e822305da165433582c90ba2173c36f8c1b107210d41be95989073165c2ca866b0592306c3d48a7505da02dc77980d300be06ec0f48af506160df4ad995990d820f4c1eb91708dbf1e3c3c1877b1072195c20e80cf0dbe17ecac4830b03d2003400b805b015254fcae481610eb920e617680b70f06425c57547fd8bf60c220e2c27304c22a02033c1c500ce08fc12685972a1a437a3f6c03f21691f1623192f28e1b1b1417c86ea86131e94ab9857e858b14c439b4179889e56fa033c1770ef61e24033806302f229d418482ed042e0b141858bdd021a1bf4354957118461e749ba46e18f524df2162c1792be22fcc3bd82c5086a1afc9798c1a8d8306c4078835125c6049a162c17900ce018c53a8309184207141628c1b070257c231bc1bf28b10b163d182ed05890c260bc83090c6e308235fc44917f90c263bd830902ed18de0bc95bb14e9187607381a282f305e4ac543dd919620520bcd5f1038a019c0bc83dd070306fc2cb85950ef60e022efc43f08aa30121f4c10702510f763d3826b05da018cad48bd508aa0b16a2a959882f305dc3bd8789058a05e21c0c66b0387118c2c54179a0a20eaa033d5f102ee165c2ca83e900ce0bb40bc81c30c160c2c10e8a7506fa2f7408683810ffa306a1c0c7a926e9070e03383e917e607140bb8c210702306c0e18bfc870357c42cb85950ff9070e1768449037256640e185f5043a0df619f930f2075070e3d0857f10fe22f417682bf0dd905e603382ed07d22fccaf881770b2e165433582c9183605e4305830b043a07a400b805f046e3bcc21a9599067e518c81d41798b2e16540bb81eb2be20fa40e285b3005e07443f2866b0f0602dc1648c1b17fa019c1768bf30892566419f81b90f5215fc43e92cb0386106420e84110f7a54340bc837d07ba0e048d583cf239d0f7619f85970f061dec2e98ff10eb655921c0c5b310be0d4c321437d87aa0f241c091ee82f3165c2ca817703d657c41f4866b0f0602dc1648c1b00ce0bb45f98c210892566419f81b90f5215fc43e92cb0386106420e887f117a17d42e6821302f21bb4ab188848387034ca86818903760cec57a8be30a5a4e4a033c3e92be205dc0e282230c1630843d185cb0bea2fcc2cb85950cd60b2460d81b917fa1124033857f10fe20ec1ee85df083218dcacb8efe80cf16cc0f5802f03a21f9c3e287e10446182c6108bf30b2e165433582c9183606e43d1821903a617342e585f5128a02fc0e1865d089215fc43f887b0bbe573420c80672a1a0df2033c1b90f4615fc43f883b07b2012403383072b0a449c89886bf0d8254121bec1c31ce60df22efc44914ea0c1c8a782bf2b610fa6ac585df0c3a10d40bb81c52be20fa43058bc887d318742cb85950cd6106420e95f10592104437085df05da10d40bb81eb038a16cc5e4950d0b961734109888507d23b447878f110fda3b721f4c03703a21f843f387e524ca20a43de8eb50e1a1864202886107d22ffc03f8ee88e1b3b4c12d8ede8dc307142d9817703d6177c176861d086a57c42cb85950cd61044164841d08321b8410e85cb0b9a182ca868ee711091b86af881c502ee177c30e843504262f222efc5df2b1519e61a892ba8bbf165c30e956f0b2a07140bb82192b9a088c30585cd0b9617d4af88435017e1974335950d2b121044164879f2b7e177c33c86751e523c644598403110615dc84046798c6e3bd415c8f1a8c6f101479245dfab121e7c0e981eb038616cc32e802f03a21f843fa92650c6e19d445688a906fa390c89891d32366432c370807f0c3e4be43ba870d07d50df61be83c921a244ec72a91f323ae)) (q (ReplayFast.packedGroup 6 0x42c4f2810b2b1d218623f84e482f31e5c0bc410b821656a2396c79f0d3618ec46086e489e3064c0804179835a2d82085c91d0ef6042c0bc81bf0e5a511cadf85870b1640142a6854108c641745e6835f09e22f4a396c1790e5a4d24ac595bf00ce0e7c9db900500f603cc1c78fa88e5b019c8d0905d276e22e4ac541798e5a042c03387830ef621840bc85530d564fe20bcd05d210206cc0bc87a50afe3a8e4438bff903a504a45cd5bf073e18eca2b48658b5219aa430c2fd10c24edc07a9081036605dc39681790f4a15fc43f88650f9e042c03387830ef60494086922f0616562cadf9381073e14941c784b11f0e44b434981710eb521869db908103661cb40bc87a50afe21f4446878320ba1a7c430833f17ca50dca0648618a4e2184a5f472da1021cb480287a502ee042c3c488b902f24b8c917830b289922e680280f103661e9482e852f06be4d0c43e92cb02a91cb68029081276e0bf439648618c7656fa3bac07b1f2d1cb63d2932510fa4b2c29480f30366474c0be814e826f4cec9a1410b923a1dec08585a10b4e19ac3e2958905fe562484081b30eea05e477f887d111a21fc45e806702164e04adf8137100a1cb482e48058f061dec2a986a70eb11cb631d872c826f562484093eb245e06cc0bb877502f23bfc43f88bd123a06ec3cf810b0b42169c33580b70b5e16b43c78789276e427c402811b2a7e04dc09a86bb01a610742734775a7825622085c10b2b122f7c91793eb21022ffc9a4877b2b12042c5ef922f27d642045ff92b52b12042c5ef922f27d642045ff95bf20ba18ec03393810d8a1e7c32e86b1276e1a6429888611d4648cc45c87750a8a1c245e9c26b17a52ffe033958902162f7c91793eb210240145ff905d2702069c362810d0f3e03c41888f8f20461a4c7874bff8cba56fc5ff958aa7d705e4392522f84d62f125ffc63b08962ffa8d0c6210ca5042e3bd810b23424ad49174bcd84d62f32917d081036656243cf91a102f215fc43f88bd02160bfc917855327d54fe69c08758a7d706cc9f593f92a5948beac480670d66417434d86e90cde4fac91751a180ce1dec085891d28b24e04adf81bf115e4014ac483710d66417434d835f0c764682a2cd58927824202a2ac1cb039e0b929f5c65d27d550de315950ca78340140d382ff27824fe6349879f2b1605e42fd95eaa64f4c9c37453eb8c6a1ff4ac553c18f3e40140d382ff16c24174078806727260cfc5ea852d2b7d4e4e3c1877b27252d861af8b60a20b0bac6b3c8d324e52f560d3934310fe21f43e792cb17a357a40924b618a5e1a6c882934296bb06cc078815102fa3bca085c10b2b124edc402879f05fe03d434e81b11acd20161358bd0858f510c1a6812f27f1042e0859081276e019c35b82c700f620142a2931b24e520165ae891c858f4084ac4427f8bc21832133cb6104ce2f52085c91d017e05dc0f59589276e05e49e087b904fe06cc3d2857f10fe22f440282ff01ea1a749d595a50dd20b1c08585fb25494f060bb93b72b12019c35b80f50d3a247417681eb03661e9405f80670afe4eacad2887f021622f437485fb0cde4a949c0907ea54b00bc95292969f1f4edcac482ff0d6e01ec7c753b784d62f3a9c9c75b2703188432a533d8cd254ca7c7c69d1f1d21863cb86990dcd0f7e1ef886118314cbe7d48fb307923aba987c2fd25314c167eb866f1fa9041e083953ca53306c494c52e3821a06cc17895a6a53303c41a894fea51f4f041bc528d89ca138408c83bea4d30e2c1c384e097bf0c1c5ef525f82360bac9399235839e0e2c34785b0927f24f449f85b0a43b05840545219807201da8f9c2c120ed475e1579014a3a706cc079933d26492f8e0c481bb15ea4cb42948be325760a34af651d1a51a455284fc10f09ae509425395a495e710dc5fe4a6fa13e575251fcaf314de03dc51f509f8406427a8d9cf511eaa10147b0509f83da427a8d6c6830d6d1bb62868c188dd31bb43b386e8a3571d5435a51a38d861baa797cf2f286d3fee1d491a68f373fec94745778f3615da89dc0bd034522ce0dc8351116515de2958576a20b21fc43e88bd111a1b9c86fc76b2611436619f92ba9793139c5e484e0a1a7022411b50d1999e1a7465950c5a41246d41e391d8a12f14340c984e89ff709348624235a12e3fea088c0b1022208d21eec79706ae06c41ee90c0a1971a6c34f8c58a18b436c11f9068a1830d5c18392f08d8f22f444686c69da70c1cad846c78d363b4a11ac3a90d8e08d2431c531071e03d434f8863024942d640382ce9d733ae484bc23f049a437a828c3532575403e0868ff09daf080c0f68ed69fe31e6c9be46e38dc648227f6d14b226a0f1c8944fe5ab9a55b410e4fb7a20a47441e591ac97d32fc45f4843917cd3dde10090729e8b1e5c29581b327d61daca5a480190021f8a794c20f03ee08047f64f1b9e26572c10e42c58f2e1a6416248638962218c3e64f1985fa0d3cad84f178f5206c4295932f28253c462a593568e5b1e8434d852b0dce1dac3964f0f9aca1b9a1adc0f106b61e5c34d86410a6e05543ed87369dff1e842bf4ef3a67a15e245bc0f106021e8445b95a49dd343641ea90c49dcf046c1754edfab5a22141e78ea69db703c407a8b4095e703c45794ecd9f6e41ac7ab82af20253a9e7538ecc9db31a6c3cb87cd0fa2) (q (ReplayFast.packedGroup 6 0x5c00681db24b601827f2c5e91fc9563e17f8cca962733345898a9aab17534c1104c2584d63092541c26b150556161358a788f931f2407b8abeaaff56646308a7f16021e8c078939eaaf308742ea81cb267955ce3d192b09f733ee47e384051f4955c602f91dcaacb2aac1358a7a94ff2b241358a7eaac7414c76383cf20e550ae831920b23b2427479591b50b820f2445848c9a34a23226ded26928552c4e3ce92b0851f073c2d8828f26d52a7e1a0835106a62c4a54ec18b1b790d6e54e835b153d557e0d881ab03722922663ca99198e2c7465b87a32a67043c94c42f98d0a0be2a5fc66b296a52fa61acc35198954163d187a719952bee58f826b15f553fe8fa91b52406528c90354e9995e09ac6184c2f993209ac617415786a23edc9df8156a97f17ac10e4c39987209ac66554bb8b9209fa582cb0504d62d5a580cb0116a152d63c787830f1a1decaab827f0b2e19aa580c26b16014f4e29b852319e54e7e0d583511f6e4efc0a64b598f061e242d68691090e00a257cc35106822be2588c35106822c42432c5a310c92c1e5ac826b06a20d4c5834b5986a20d4c5ac48058f1e1e0c3c6877b10094e4e19e836ca68756646a753298c520fda630cd4f04d6318261ac26b1869499e1a8890ea43b020c04081a2a183039c191829297c701641df4bd3810648725e8c62b046d2e6e2968b9a949f02340d14805a62a07a2376c1590151019e0858067038915462d7849686b705e4521435583124f4a033c10b04c2019a17cd23509990b1617c86ec80cf2f4c5f1810b00ce1e3c3c6877b0f12318c4ab895906aa2c0c9c08c43058a0d6c3e0935b0aa2118ca9692b50d6e16842d3926686b70c1c4ac89570f061dec1ad8c57100a154c99e875f18960cfc527435b860e149495d8343185a50dc9d742c597a6310c1aa8b0318c6042c3bd8c650c8206c41ab90c110362054441888d058a315c1ad92b50f810d6e3cb852b26850d565e98c6317c6042c1ad8c6517a2310c3bd83551eda1f048e9c1bf115d3db6183852d25752f465e98c630216315c62187a3060e2f421adcbd318c6042c1ad8c429e1f0c1c9174d65860e40ea5f1c27102152f5e35386908fb71c2429181310fb52f4e139810a93db113c4f64bd186aa03cc2998bd095e71b0c08786eb9aca1baa376c7970dd922e67ea80f101ea2cfa424c0f126091bb60d380f30d323c3a35fc43f0896337226ac24d047e3db21efd1d302fa03cc99443db8a522f5212fceff0d8653a20e1c3510c29042e0858bd717a6019c3bd8a7503862fcc45c825f09aa251c4a186690cce16c435286bf05fa1ea40d8857f110e2074a09959918460cfc9c9425f8ef6301c12f8c1b037e161c2c58bfd0a9a150421a8c231832504c9d0884d1035097e60380b10ad206c45f9865d0f1215cc21e87a9109615fc609887b108e4dc41d384e727da1384084819b17ba11f43d982f518321b84098806304be2bd20e1c10b14ea2f5c3c1877b11722fcc0e183df07b613563e28c1a87b72f7417a810d181e06c43d48bfd08920f6a1efcbdd05ea04346078bf3180e135460d80b10ad206c407a81250f961f3c42387b3102e04b4a098c2317fa10dc9d083df273d13566038bdd05ea04346078bf303621ea421e83db81ea56920e1c10b14ea22e40bb8bd300ce1dec5f18c1b037e070c0858bd3181e05dc18581bf296a304c5f981b117ae197460386ed00c62bcc1d4810f26e221243e7883b10d6048c1ed84a509a91bb60858bd3181e05dc18581bf296a304c5f98c0707522f5c0588789234a477408781b10f061974a5d85e101561bb457993708ddb159c424884f10d6061c26a812d08de11c437654bb8216019c17e8bf31dee44e41ea839f224952d63bd878927da57f42c594638bd257325f1c30b181e29d45f981b1128e250c5eb877b0cba1e243d48be318261c0438285e11096301c33385b10d46308c17e9050909710f41d4884b0afd2f8e1858c0f128e250c3c787830f1a1dec3c495fd0f724c54a318667016e16c491a8685260e1bfcae682fd042a2f8c06954638f120c2c8d291dd27d951662f086109097212c9b8545780360efaa02cecd1d4e0f3444253f981be51fa7dbc1ab06a20de24a2cfb712894fae0e58218a78306dc222857ea677080476a50518a4e414284fc2ff0cf12f4e5e9810b14e92f4e5e9810b18412f4e5e9877b213e4ad41808bd3213e042c033958f13ca1dec9c08bfd181e1e0c9848c230aa24d6c3ac84630d6e4c962d085a70cd54c260d887a328c214c41a988c1102a1dac4469308a13f2f4c17f909ea56303c41a88bd0a13f042c3bd958f15ea1e8c4f281bf213d48be08786c303621e8c1ac92f126ea205c43588bd2975427e078835125622f460d38bd106f140ee07981b106b214d49788bd1902e206c3e787d917a11f6e0a887db26113c3e08686c51e1d2f4e0858a7502162f4c6105023831613925e9c10b1836408c5e982ff0216019c3c1877b1286251c5fe93812076154c402875f067e293c99e8c06a077303c29292bb067e40ec3ad81392809417624490baa0470bfc085902295db0d441a08aeca0472bd41a88b6125752f4e0858c1b05fe2f4a7c7c52b17f92f4e0858bd29f0f0b9c172811703c92f4e611835317a536f60cd80d297a71a6c7a28bfc96c314b45fe48c1860e504c34d8dbc9173) (ReplayFast.packedGroup 6 0x15e63f6806706b602743bd92f3153a0f7c05f81eb0f1209fc9a094b5120a16cc2ce8411084635442bc8b0721b2222c83145798f12019c1ad8a9d0fda09fc2ce94b51aa2108c20885b3120a4d043bd92f307be07acab38579111535461c382ed1522086417391a526aa4dac07584e48af3019c1c3809d0f1243342bc8d5109ca03ac8d54d51a22248bc2248c6114fe354469d522f99da340c5558d01245e2cb2445c23d1e5646d490591f5241a00bc30c84051116074403f87e521ae1ef412992ed23091fb6033835b013a1dec97983df0fda17dc78f8179999a2c7c6628ccb15360c040bc47ed8f120d6c54e84e700ce02743bd92f307be02fc9a08905117230d458387ed21b2578c227958ea1b3019c13f85b3047a4334820821321b11fb6831920d05721fb28d5c27f296a16741dc936aa22311542258c4184d6310278fd11123560f5c1e58f1ea3573ce41e691e6a2233cac8ec83cf241117de2fb86730ce248aa86cc6711e4f3cec7939074969b14b42898b4ca19b088c1d5827e9093471479b83c923c90d6e033878f0f1a0d6c1c28b5d013a026c06380cf28ba49b41d08fe50b3a57ec111841d1092132ca11936b2b220c42424c35b00ce49b4afd8463012a165cab7809d07be1e0c2ad8849028a19e41b682589aa32d449178d509093157c2ad84b30a190d6e033835b04fe5524a5a80b7083a033c4244e81ab86221475383c9239621f615690fc9093025404d859d0f1e1e343c488491d020eaa424c09501361e3c3c687890426433418845798426534a1adc43507be019c3bd857925ee027404d80c7019e119420e8fe50dbe21f41ad8afb160e21249a14fe58f1e1e349354cc78dbe1fb66638b072b3115e606380cf0af2118c7f287ec9d032a448d2925b1d020b9a866d59324b60bac740c61d26d51fb61ef8067012a026c04e80bf0dbe4c94afd86b326522c1c3f6919522fe45b48cb84050cde32623f6d329264a019c3c7878d0f121fb4a5f91ab0b5615042668dbd2b0d2f568ca916d07aa3c222bcc465083a1e2403383df013a157c2ad941f0dbe21f4033809d0a1e15e21adc35b153115e657d8b070af12c4e888866f222519e6315823a8af3331c589835b0aeb03c45ea43df80ce1e0c3bd87890af2026c54e809525e60f7c1c2945d24c20e84a96875b0b2a165cafd854706c602dc1fc857508590f7e3bd80670af24bcc04e8a9d017e08f43c787830f1a1e241ef955704fe5524a5a89052a5a1d6c1b1857509ce19e4acb88b9aa8a43347954679aa5a143c1d582132856551486c8cc68aeb16742cc848b07824d5400c82190532534a245c09d09ca0ee49b5848109150f7e3bd80670af24bcc04a809d06aa2a740f5823d0f061e2433c8667016e55c410e822303960bb418881db07be10b42738f1307124b0457d8cc726d614242478485267a16cc2ba88b90a5214b464845759e5646d4904920b23b2418c740929687bf019c2bc877b0f0655c43af821d04460c440ed82ed03960cfc54e8355013a0254979867903d608f43c4838708464d549b5850b09ca038424087fb0b660f7c57d8575117230d45acc5170a5232aa45cd071244e4714205889c8aeb46d49038fc109562d621efd58b2b660f7c5808a7f18c21e8c36083d711710f7e22484550aea2cb46808aab07be3392ad9cf2b236a0f54904558ba40e3cdc1eb9224aae3019c2bc8a9d06aa027404a877b25e619e405b87892ae210b42738f13071221f42878667198e43643aa958b039e1a1499e83ab22460872ac5c0670f060ce43e350d98f061dec86c875aaae355c49aa821caae30e1c04e878909ca0ee43fd859d0baa1abc9b5848b8916155a3fdc6670cd21e2491a958b03964cf4246936a8cf31e0c3c493290ff6139c7898afb10fa331c33c850f0a2e14b42858c949be3047c7e046799e2619e46634b599e5646d4904920b23ea00c43378df08ff755c410e45798ef61e0c2bc8759120a21f43fd49058b9609fa3fdc77b0f0615e43af833f00ce1fec04e8463086a1e3c067821d04460c4416c89048af3019c04e857916ba21f45ac4b5d8b9a09fa5acc0670ff602742bc838508c610d43c787830ef6026c04a80cf24da51742ce875b04460cfc188925b120b54fc096957e8af31fec23180b700ce1e3c3c1878d0ef61e242bc82ed152224148d2945510fa09fc2e5875b01360254067936b0fda496ca1193e3099a155a43ec2ed044515e628787fb083a118c05b843500ce1e3c3c4887d0aae15e413f95490b3a0eac10983112b26026c04a80cf26d6496c9f145798af249a4270848b09ce4fb408c831129664daa43ec7fb083a118c05b843500ce1e3c3c1878d0ef61e242a3809b012a033c43e827f0b9616642ce875b1b7a1fb4ac384cc90fb143c3c1877b0f122d643ad84b509c215e636f8afb198e06b42bc887d25960d445ae4b598eaa1fb498f821d044655e40e583112246076c5ac55b1803e0a625aed34316ba56125eac7a517a94d0e9a18c99198a1e8445947fb8ef61fecad7d2f708c956a62f483baab2702d408b80608ff757ecac987fb073d569e17e8a8395062b3aacbd58f05fa5612ac9c06710ca52d4ac991dd017e027404a8465265252fc2a6862b00f609648d5c6df03d608f48d5821d0446448c61795ad110a3a9c02492a52ba5564e05a8fe52b220c4411155918036))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8403284570faa060c92e480993da27d21efc9f904d628ea1c0c1790ef627c41c0935907bd0e063bd806711b6025c04f85e10f1e1e34a5a860d1bda11b421085990b3a06f496f816102e6068c12c838124b6202251cc3c923d5219613d886493e305e44d589f104d227c40bc89b305da09ec5818c370f46019436049f182f227c44d5488b8356222a504c9f513861e9c4fbc0f1253205f60be939e93e305e44d983df05da1deca5a89f106224fb420e85830a1e27dc1359573139527de4fa89c30f4e4ac24f8c17913660bb44f889f7021e09ac4e587a3253127c64fa89c313e21e9ca9949eb93d628221efd4bb07bd28de51b89f393ee27c23fec9f30ff928de1348a3693e709ec4f94a3784f631723fec7fd146d27de1358a2c93e709a462f49eb84d627aa4d9c9b313ee09a463149b393ee28e24d5c9ab04f609ac4d949bd9f6e272a4d5c9bd04d22a02445c35123551ff613589f2882346d4905840523e90f7e10b85e102f2019c0f594b516ba2414306846d0b660f7c4d584110ff90f7e109821705da08f40f5888b186a29fc227827b07bd222e20891111172559c211888a9dff03842634c6191a653b42644a7f98c219c453f4df1802600840514d519e5637c48a34c61a36a482c83185bf113930968318fc105864832582c00d29352a0e6fd829894ff3cec0608f2693572824432c269186d202614b90cc8ffb22e4ab384231426222a3fdc7830f12425a31bc3c71b41122e1e38884851f44dc8aa83c7225505e6033809d02f2122c3108067051e06fc3fd863710ca331c33585eb101119763a892f6851f0a3c24586350cba29fc54181b90ffa2a6cabb8aab0892507cacc47fd8ffa5612147c28f037e122c0bc80670ff626ac1088637160926ae310863713552c166638865101301bc04a80c524b63542147c067013a0a3a3fdc179091652ec03683111fc90a3e58281791012122ca5d862100da018c033878f0f061e343bd87892aee30943278eff2082318458895db02120b9c1749315019a1fec147504180da3f9277fc311042231845888063012a032c06680c50ff6354408495da9aa31e3c3c6878905d62f5c0d14c6186c63182612c179101255dc58287a300c62c1c612924d1aa23b4a630c783012a033431387fb28822f5c19b4b05901205e45ab8d4f00c6427a404c067013a1fb4245817900c61974582879f0c6a49340dc87fd10124f8c57d4b0598c2410458248098ffa202477f558b8f1e1e34071861caaff032497954d382825782a5fc7a706f1507e1a88a4aa7c703c4afc887ea49b1b04580510d85ce0844175509faaee1ea436050418f4a1b026a8c4491a063b4459649aba96a19ac2f5821a891705e406687fb00ce0254036848b1356064c5eb8d510f120b9c7f2c805043535460bc8067012a03343fd89ab17ae064c3c4821129a52f5e0e780e70d7526ae0bc806f00ce025406687fb09161e3c062878d0196068c4d58bd6998f16942d5866a97af52cc10d925b06b526ae3c78179018a1e3406581a300ce025406687fb17ae122c037806305da042419f831124b617dc48195db135532ee939831097af09641c081cd0d75122e24594b496b31e8c1bc47fb870e4932245c6670cd205e406280cd0196019c04a806f00da1e3c3c6878904fe085caa4859d0d76508c24593e3258210b427283c08917167492d95de87031e3c3c1878d04b20e0433c42d1a21a0a9483541a5a06a43cc156918c82f3019c0bc82570f06189c168835506761dec9798a9d0136027431086350f1e19743c494bf2a7e0694a5d8223043a0bb40e58bd724d2139c27284230772122c6a8880526d6142c16987fb01c212043278b5916222f548204b5999762d6461a91112b652d663fe8afb16b2427a65dcf21283d2f5e0bc80672976087412b87830c4e0b441aa833b0ef64bcc04e93551e3e30d457d8bd71932332c54d8c7f068a3db25ebc17905a2019c31094bf016e52ec10e9355085a527c92681cb04461dec9798355153a027465d83112246193c0ed933d26d62f5c247807b01d932ee32885c9043a4d5478f8cbb186a20262278c2e85a305e4033862704ae025404d809d0c421e3c3c1878d0f1210d406380cf297e19a4231841d1bda088c10e82ed0396074c6de82d110120b6416981a3066e04b4588957e9013331c327926d0dbe30d46658a9b18de1ea44044cc78ca2174436f8c25986a2bec7688ccc85a3019c10e81d304460bb412b86211976193c93686df186a2becac287a5037222a443f880705a230941698fe51e4203c47cb4cbb85da19442e88cc685a320241688cbaaaf309ac62a4b4d969a4bfaab8d18b0cde4622a0fcc61283e113c622c26b18895516866942b85a60872a0fd59918c14d0e83f901b9ec20abc80d52eda77656c433c52a78d0a0a5a926c38910ca293605b842c8f931f24526522f8b8e22c28d5c7a32499436605a806097af1e0c3c4848717ad43363c18253067219e2793d0752392171c7934f1ba2ae19bc8aa46978bb21a5a589d5c7260a0aac58947ed85fe569a2bcc049005e4a9a1efcf2b2416418c8a385c11162084c84e435b80b620120bcc06706b602743bd92f307be1fb42bc85f702f21e2404d8a9d1aa217a41c3821d1e36072c02f935526d6139424684810d6a55e26a8c38724c20e842ce821d00be4d549b5848109c9) (ReplayFast.packedGroup 6 0xd4c64049eba39628e479e486590ca27aa4e6c27b04d62732b00c7af0b0d547e268951f099132061a08c80abfb1a7c28d919c915b22b439755f98d061242afac2190bce1832af6c8b92bd7179430654578b4a515a03ac075009e015421855e980aa01d2af0c49b071e4dec8da55df80860e82a66c3530f3a5334a0955d78c46194aaeac5530ec1574e6b387b8aba31ddc3c086fcab9b1ebc2c555bb8bca1842301c0490cde16d410785d9079e180a568cad104d62b92a20c3872b7524a6a208928a69f33241ac8b1c9fdb3fb49a7912f078a44e25bcc26b16f14ec607193b0a0b3171c82c4e4d82de3932487c7ad121d4e4631a939090c31b4443053718cca4dc2788c7131e21572e36c95fca86317c4a18556f8c5255baa03c365280d56f601c80cd2b79571e20e91dcab7b4d6c0544b6f84f209ac5b755bb8bd216c2adbc82d072d56c62009126ab4f06fc2c4559f8022006403b499d8bc21734308499797ee2fec2218bfc88e3265c4ce84711319561631483f2a48b2e545c9844f1711346eac292451a3610f466c401b8026006c03b558fa32a0f448b6558b8bc219aa779c1b301de3bca61bc5c90ca92db65b6827904ca30daac2d2451a3633eaac0c265188555ce1e283d122f5346e9228449086e346aaa2c5d128d954660c9850890eb21d441254fd8a4214b4692549b811e14040a35367a6ce526a5ccd4fd1732113ca8c553784ca09e462b54cf84ca312aa4dcb17163e10ec58a544184ca09e462f52b594c209ac5284b7d94ae0bd45be4b99973a110c5cc4f298bd2574276bd2b519313ade7948ed71d6d507e5b8826b1755423e7e59076a0b316fc2dc907c9d9f16ec2e085c7239d3afe834840520b1393601f84b7267107f60088e4c83e307c47868ebf03e63b3a0f8c1f1207207f47f141f183e2082484754198bc22e1e2e4861096eb2e1c1a28ae492532ee41358b749243248413c826512b12486494826b12412f8e54e835501a654fc5f14b6d96da09ac5ca540d97122e5421d8b8aa65b3bec81381f1211947a68f48c96a1933be44b48971089e25d277ccef9089211544bd4ef992f2112c4d14ee98cce4b045264ee5887e2e624b9d1291df20f548a5496188723292487c54d0b1123e64b088f912e625b4996890e9dc33eb41e98eb29dbb3ba476e8ee507a23b82774cee907ae43229f1d3e31e1a3c0c1e88f06a7c74f8c1eb83d522d14f8e8b883d323113ede0e78fb693fb1a3c4fe53bd80663aaa9c8c5bf25c14d9e9b3844b087e2c8a9b3cb2d086e2ce2637c51719c12f7e66582f718dd29de5ef95bd14ed4d3e7f683d107964492999d42309254bb6009802101514ade3c485e9251a56a28f4d24119891e363c7878d23d13f367e684a31f5522762e3889ca56b110c64750c987a643228c0c0f32a6d459e8c0840907fe459a8c0d18107fa45ba94cc0eb099949763c1813d2b160cf2926c0cd25e5203ea00855a891b1234272461586924adc40786149b4b1e846d2522d8f4256049de50e59f16409c15590e8a1bf18a420c83f293df09ec4f749cb8a8e1d624e1c9c3139543762a292dea13f0d447cb46a18d42575a0ecc04d03b10fa608783e92849425e29a934e844b202c11247d58316161a22bc7d508ad41762a29356a08300e405147db86be1f6a0abc0f102ad407e11182d904393c9e087936698cb1a6c3cb81b505fe5184350942498bb48b41e391ca91db0e9c9834179a1be575a032c06502f223b43fe934902f21dec47689ab18ca01943fe89b306024ad462e4c6591da05e403287fd135626fc3bd89b307be319450a9309256a28aa632c9b307be28242fd89ea941b0af47e44a098d361ba4462cbff118923b60bc89ab136623b418087a3212d27ce1a48f96937b09ec4de49ef84d231924dec26918ad23b60bc89b3137e26ac3d18a092a7226f2371d1470dc64832440ca2b04d627ba404c6210ca10e067c290e50556407a0c1c21b00a627c2061c7a10afe5064440818301850196793817913560e04180806487030e0440494b302f2236c4d58f2700ce1e0c3c489f3013e025c4df8a0d06ce23b48d288c924b60ba417381dd25da09643108fe58c9e16c2476c38111d927ce0bc89ab03663c9c3d089bf1fc923b6111821b00a62012404c17913563c9c176806500ce41040bc89ab1e4e0e04188878305da28341b381b311b61e843bd88ed06822d6476992bb102e202428788bd13ce09ac3af875d142a193c34984390a2650945108a3513e6417499e48ed86ce025c04f878f0f061e343bd90dd11da427c4ff50dd86ce025c04f878f0f061e343bd826b13d2236484fc139281a433412a954527761d7c0b588d4941b1e841ef869b118241441a994cf0d863d1450889f327222832820c2ed1e4e05e44d580652081425e13d826913ee2c0a3eac27b0fa941060bc8f2705da26ac0d987a11fcb28244dec26b137a272c40d80f125320d443ec959e9f6f562c014435b8f1e1e341ad933303d122ce3d488b29e4f05e44d94c6381be4a8a12fc7a104bd317613d82691886315c9848c6494ff37ec95149c384d6270a4fec0eb092d27b62a18758937f0bf417f89be870305e41c085e1136626ac18089ec8d8b1b1417b91aa93f3013486e49f1807201ca4f6c3ab0c190196032886488af115c4fe49e784d623b23eac2691851115e13589e680cb)) (q (ReplayFast.packedGroup 6 0xe001859108ba38da2c8c66d07a2102cb108db888c315a42b28d6288bf15a42b385631a2234343d785828007000c22ec0c107460f9e74b889b1b710e662568d98872f18942d840038b2238dc7488e9708be000c73083970812021c1cc825707ce36fc15f8e2287cf1894a4b8893057e36d21ccc5b70ad2158c25192cf2c9a00ac01b803510b636fc6c2885302de19cc23080a2872f3a5c0018e610c4a0e6401b85b70ad2158c339845d10a6208c1cb8d5b0946525c6da43999d2e16dc2b485630731000e2db85690ac60ff400183998732187c411400387fa15a42b2856300060f9c41f861f8ce6214c22e445f8182117c1fe861e88bf030474b85690ac610d432b872708be02fc32a8625014e15942b1935b1e2233ca393c5b70ad21594428885324ca208c1cc800307ce187e32a86251cc10fae2b4856500fe187c1f54461817e11822e6c59f0ca9164606083d107ae38dca368d7881833a5c06085d10b223a442e687271d19215e3d685828e4f0f5c42b8727113e39e424d84b31cc23a1c2008873ac7e21ccb23489fa7a235e2393c04107421c9c6dc485787ae0f2c9bd8db910ae1c9e39384c111370b0c6cc48578b2a165c960937b1cf211f46bc94951c9d1c9e743840d0e4d16460608e970b223712303c7af2c2916462d985971c2619b40208db90406093470c885310ae227c44d86071b9e1a6c2c886429c3315a42b1845d08c2103420080bf1d0e398404392c1292e028c2a48e790a8a05bc69584a71b31384e2e88e909b8b03042e68e8c90ab1514aa6469d8c364a6a060c0c11c6d0f962b485650ac619cc22e885110ae499444d83e50b22373a060ce9701821a7442a4d8188123a726b9c5690ac6102c336845c90ab21542048e869ab7259c1cb84a91b7d21566ad88551b711a7634e8db89ac720c4861884110420f9c00183988d3b03042fa8e971ab6165c2d980370baa4b3c42a83fd0d3a0afc449c2571c26525c70c469d8cae21541fe80370b6615a42b18893017e19cc101846110a6215c411889b07361a7430348938b6600dc9678599112639740538dad0a96154c24b48938b2e525c96090bb014d2156339962081833a5c6ad85991b8a3a342e48e511042215493280c11b02358c205963f006e224c6b98d7709e64c6c1618d5e8183208c42985b30ad2158c01892cf1c92102c060845e9ca316cc728803111224b3c9778e9a9ca336046b1803725dd2156413887710aa36046be840b0952591a42ac8551c9712a474348558b66392c20580c110a9392e2d98031259e3926b248e9b018258d26e2ce971ab6395420585990b6615a42b39633008a01546e283971042209c861926510b221dc1d7963f2c9a591c7258e491ca2592c93b531b896e4c6a6e2ce5508161664251964f1042499493b963f1b89593e20589671b7158ceb1993f524ed371624d84a91d0e39e46e28e60ac9712dc6e252779caa102c2b485632c96361493b882310a619c422e56478aca158cb23564b9caa102c33896209cab16ccb248037259e3a6c4b3882124ca430c74685c91d063954b2582c31b39592e2ce859b0ad2159401d80e1005201f41f380871cd139562b48567008a01541d78e549d37102474d52cf89464b3ab24d64b1b8558ce05f964f0952128cb19840b2c6a36e2b19c0bf0b6615a42b196491d3658cc1cc4e9b87fa3a6ab27c0bf0b662154204840b07fa592474d92cf87364b3cb264e9b8b2e593c2e48e9b1cce525c73f564f9d3a39a4a4b8e82ac9b15942b3867b08e5592601b96492c9717246e348558ad2158c22f8855072d592601b8dc29ab7356cb22ce372c870f44746485d819654fa393c5650ace19ec24f872710ba11ca393c5650ac61c9c24f8538a673021c0144d5b9c6e17242ce859b0b3216cc2ca856107a60f14b2096451af2393c6ad8db92b06015401b88931cf25824b21839d24ee126c2548d9926363a1c01d80e109ee00a405c81a302ce4ce2b21c5952c1201546ad859d0b3615942b0856310424994b1f8e61084a0b0c6cc803b01c200a404783ef034633cc0df8072912715942b384a30cf6590c44956478e4e14e2b22c5c91d21590e9678472ac83102c74840818102021c3f9563f8ad2159430c83e4875b15a42b383acac7b4b3cb1dc5650ace035c23a4873a4ca21cab1cc0e1005158de02483aeac6b15a42b189672c67215422f56218ad2158cb104dc98b8e3722b18c4172c514f0e45493c309b111de3d28476917706e445d562f8d461aa499e562d86ea1b3c3c9549181225242b15c4dd2a7d58a602f96289b5b00446d6523da47a07a2b13d62705860ab47ba56298be20efa194c6d509cd08e61948238ac4f3d44157900ca1a34e6c14a4cb1a1a21a7c34d8cb09f7f3f6c7d784031f7d589612980a6ac471a2c3438792ac43259c42a845c8c2b0a0430a485590aa2092b0fc6810cfe1e4ab0ec7150679382e960871d0c620cea703ce0b1c0e068ab0dc6cb0d9216c27f2c64d1fc958668a89159094644aa882c6cf02364412b0bc54d0b05585636686fcac27066c21856118d5654aaac6c7ab0eb13fceac68ff2ac1f00841fc560d8d4654aab05c06b1b6e07cc7455281a50243a2b04c4dd00ba0f02b03c6cd09cd1b0617e86c0939b27345bb826913ad22064de8880ab530eecad496058bda1e4ab01d5570c193206afa86129473) (q (ReplayFast.packedGroup 6 0x3472512ca270d8a1eb43d78e970ad228941358c4e989b10042058e2a944b15a434c826b1899288e512869914452cee64f8d090896334255cc541280228c60c58584944f10d4060859113921de49348a2d0d8a1ebc5134a2d8b4216941db8d94944f1834b2849c98d8a03042b485671392289c3bd87af0f5a34446a28d4119de114c31d8b3b145d289e362843525e6159c51b4a1b9b22384c7154a0f8ace28c46a18cf093931b142c880c11d2e15a42b384351c32272434c8a0f0b06162c2a1818d1a260e643f94a0f9d2e272434c8e190d8a164406085690ace1eb46898cf11ac610bc1ccc39918e1272621a86c50b2215a42b389c91a0a15042c281bf1a1e286c2298cd293931b142c880c10ace10d451385411a0e160caa6858527c206fca4689c9141e33b422c8c929393159c4e4844d08a632e24e4c567146228b44e4863b0a6e3a72513c5910d8a386421a80c10ace337c55c87ad1a42348c229863b144e2cee217948d1d212ae62b3818102f61da42c193590a1e150c59d8d2315720d64183928e9c331b7436285911d2e159c21a877b0b064bcc2a185411c3239246b1c6dd0d32358c6a1c4531a850e6624d83a500860e6474384f31cff36642538e78994304fc0144c719c6e128c2548e7909e63a1a4b1c00f29f51b1606085690ac61b14651896319c251b472783cd1af1258e4b180031941258e2b185690d8a328c06083bf2ada31c2362c5910182158c21a86c507163614244896312e24cf46ca83b70b620fb43f980b71c1b281c6628453192d365699e842b08620fb40cd83290b61258e36285911b0a11f40608963073e338671b83c51c9d258e36285911b0a122423e838b0182158c1db8ce107da0e7c2d8896312f133866c286c50b2211f4060839f2ca210d46c286c509b6030471b83d31af2330c3f980b70ac61ff2661c77b28b209fc10b87008d8b1b146c24ca18bca3a32638c00d24c231b671b83d31af124560c9819b2a621432362c591086a2acc36287890f06108ca2984e48d8b10d455983b7070e164406085630d8a066c3f9891509f21c5c009897112f24984263896393120e3c71b491580063a3421a8ab30d8a137c2b0819d0f2616440cd87f307de0fb408a83b9076e0e1c93980c10ac623a40148915153231b464b860d198a4b9c37d8cc9291a0bd46504915818215840ce879324da23a406085610ac6245497386fb0ca2284c449809b18e22aa431f82f51c192456060860c91d3158c4284893ac8238da362c43515660edc1c385910182158c27287810da232d43f983ed0b6225c4b28843515660edc06084e50da24c742c883ef07da1e0465a86cd0f160e1c93980031d2e158c411801312f226944ae9261089a23a4362813b09f6131c4c488931b291b160e7856102f6158c0d1833d0376258c48a83450d8932d60ca84250a1916462b1859126352ace27184e103361e24218496f84fe3a322c8c5910f77159c2b2861f9a6a33a42258cb48b234f7c4b7800301823a5c21a87bb0936330c44f861f076e18342c8489fab9a1b3481147bba7be10d44b78e970ede15a42b2817b0ed2585c272818b0b0a5734287889f0a9e1eec59a8ab31a2e346468a8cd5060e0d6431d938506f11eeeb0b843512de13940c5858b0ef657340cd926909c24f7c00180c11d2e0edc3f9860d1cfe59343dd8827291a3a7c96085ab07e2196c015926d0006594c9778e3e913f15946938ce10896227ab0bc4350ef2592ab09d3bf06f1583eb0785b0a7bf10d42b287ad2c91341e3d69616943b287413d8d14998715a42b28cc3031606340de84e72c0e1e242188d071a2e2acc59a80f30dd5330eae6858b0ef21dec3d684e72c2658ca650c63b1c1925beb1a936d27be0e2c00180c10ad215942b384352c9e1dec3d787ad146a594c65a8ca112de32fc6618c9508fe10bc218863b076e18342d886251d3d594e06085690aca10d4b28860d0bca10c466a844b1a2959460018e8cac9f4db421a964b8aca59269798a34ac6b159421a8e9726da4f7cb248a35946a32fcb1a8c94946b592c51a844b1421592e226845919e959262b092f3037e1dec3bf87af0f5a1614a1196330aba124c24b842f0862169c26e9251034558ce2b485650c3e341a9efc5690aca4f7cb198ca1192a02dcb1ac453140958ce2b485650896116466a80b714214f7e2b485651a2a32fc67a80b7089a28d29ecc39f1c6d4db62b1931b8aca356a77cc0b7146611346794d959df238cc2578d949df3128c77c459189361642967c19b09d149de0ca850c9df3129c6c74e9b885610b43c193d89ccb1414283878327bd39560a2936c9ca711f42a394a49ca325c4474844d12f1392651384531a4138666778cf10d32337a30fc5690aca187a709c4011c85364620484a307fa12bc7328d911c9a39723fdc7fb08551c5e38b871b0b6131166228d008dd70c1c3b9817b030a1da43754dcf9ca60f1471f4dc5816e10c26dfc5c3259d36162b38cb78ac633ac65b844b1a75358e5188699145d356e65e8d4799e6112c6a34d0d84fe18342f2843099b7023c1fc4cab8f12108c274489f9956330c34c8cc091370f4c6bf48939126208c32d80ff09d2037c2f286910b61224e009802501fd214677c89709047178c36885b08e4f337434c8cda8c3f345c34c8d188b2339fc1cf84a31c7d117602080870145) (ReplayFast.packedGroup 6 0x158c21a84271cca3a6c1c5868308fa136c1db8989195a237c27487f291bf000c333944111d21bae2e59644884f226c30f80c1000615842b186eb032a067c21384252c3e13a43c086d50a1211f44c4897919c51bae1f6889b0c3e000c2b1843511be1bac3c087830d0221441c480030ac616c41cb85d30b9625a44d246eb8ac2000c44d89b9086a237c1f683890c3e03042b18a0313f616c42e986eb129a338a4fdc61f0182158c009859d13f5280e2b08003113626e421a88df0c3e03042b185cf072e004c4fdc98924c21baa4dcc6830a12064c0cb8cab2c3d1bae44d861f000615842b1847d0a12064c0cb8cab2c3e1e4c36684c901de1bac2e785cb129a2696b228c968dd7226c21a88df07da0e2430f85630b6225c44d296450bea1bac47f48e38e2e16c41f6850a9137361430fd36f0c3e226c2a087ba9137187c060856719be34842258ca88c3f187c05f936f0aca226c2a08a349137187c06089bc8c3f4dbc0018565086a187c25a84bf0a8249cc97989fb1372281417a964518da4784704461f8182000c2b28561086a162c979818b031a063c51488e30ba6172cb228a0282af15942b383071581030621a889b0b06055c44d80c10aca159c2a1861e8e4f1c9c74849c999e2359455249b78d021a0caa7489b9136055e0ab86dd0936264e35a8002928318ec748489b8ace158c06085651a6610d400181570dba126c4a0889b19d6152c5a4875101ee01ec4b3c0031b3a102ca498d8e913715942b185671a661c4c4c98995093615843af889b0b9e0fb46758967169214cc71189b7289e0d2464549b7893646b24b3c7130ebe173c09d90bb0d060a1c2d8933d02ea06340c79605086125062b285630ace34cc3898003086a1d543a9889b19d628644a6489b92821a0c73243e58abe513a0d4c1450e3e0ce20abc1570182159c2b18ac30182055c5a185650ac6159c699800303522d2407a83e51a7e42ec1438d5511350f961a987230ace055c2b180c100062d0c07a81a916921594699849b07ca1ae4340868312ce553c4048ceb1a7618ec6ce81711c4d0f9600185670ac6174c2e785cb1a760f947218d9d1c4e0a1c0b88e83093a3a724b3c5610d021a0cb0f954f1aaa05c46ab489b8ace158c4c989950aca34cc2b087132c5e58b43c98c770de20bc46c441a981e605242b38563132626542b28d3309361dbc2b0818102f61da444d8d3f0e2658bc03d82fd1aaa3624378879282af03042b2817b0ed2159c21a858326b24bcc28781a915822d1c17e81568353143c06080030d261dbc0c087690ace150c5078967148e26dc1ac93db0351259e00186930ede533244dc69308530d644b3412b8bca5252060c4290aca158c0958cbd0852030409585650ac63be2095c0c1031a04aa41fc9c9113638fa214c0c1031a10d42c58428858b32746348a93162a0b1464d44298182067c2b080030852587c05b8563086a13a427f842b0712394441f8d9492f30e24001843512f2365250dc0031d0e102471b8a198ba648e227fc78109b632d2274c0b7033e066c2b084350f2613a41c383b7084a158c72887170d8a284c64b44e989d213fc21544298182066c3c4842909cd27261e883d71ad925e61cb85d3129b25344bc49698ac225344b4879309f225e671d840b1d3925a66ac840b1ab9259e29a93db212d2536204840d1c8523a62e983a5002616c246fc669076e10c2429cdcf07a20f2c7144399889633da060c0c12c9d0e5e1c485cf072d030624d80030ac2158c21a83990fe610c41c483ed076e20fc1cf80c110a63a4447085b1263a072c46f8ddb1b9623a412d895491d3160c279889f1131237e2b18435071e25c4979894d04d2237a470d61f0d0623a2429c399107e03042058852818310d421883b70fe60fb41c480030ac2158c47080c10b62288c474c67f033a1392470c3890d0613cc2d8858312f1214e24d93d8907f000c2e98e370006173c74885cb0816590c64c83e58cda3a321ccc0030ac610d424483990ba6173c2e583e509e6108c2c18ce1198a325c3938d811c851c9e205866d1c7d0e66001843509121a0c3c492690cce19a41cc85b087cb000c2e985cb0d8a0f9471b96430e4e58fc7338daf0cda5882393d265104220fc4298d7312ce370a1f2c6c50006172c2e785d31cd2390c74f8dc707a20f92362c0030b9e174c2c8cc4d1cd20ff472144898f122acc272842312290e6621a88e925e64d646f840c18ac610d44bc897b12d24bcc22c88e0800710d474b80c10006164436289c9144a160c2c585430a82062c0c6872714320e641cf87f3085a3a343c486690cce20241c384e51436330c2448c6d12d216c250cc7270d8a10d4512858b031e06340c585910b06150497989c90182158450c88e391ca238c5168a230f124cf424484e494471c5c3c987f30da20fb42d84a198d8a10d451285910b0615044de47278d8a164421a8a250b061504979856914321b1421a8a250b16063c2c885830a82150c9ac92f31392030474b85690ac21c9c366944b05da227c27a879310120e7c50d85691542337481d8b2294373a5c06085910d8a10d45128583144e286a393ca230e4e114c34c4a2789e631c49a28e7e9433342450c845319a1289621a85910d8a27243bc8ab9144e15a45128d0904d63122512c5691d2e1b143d787ad144e289434ccd1f0d32)))) (q (q (ReplayFast.packedGroup 6 0x117e06092d48853030400185690aca1d4466a92d50b210b160de8b350a1e0d6416243978ad203042b2843502ae16140df8a1c85ef10d40ab80c100061a4c3b78569030205ec3b4885105ee173c1cb84ff031210a441f894d08be11f4429442982ae030400186930ede15a40c0817b0ed210a227fc39700060bdc21a815710a20304349876f0ad206040bd87690b0a10a62a088530b2e030496386c4872f10d4060856902ae21541cb8b1685ef10d40ab8855072e0304001876f0ad206040bd87690ace0bdc2d087fb162e10d40ab88510182000c349876f0ad206040bd876908be11f464f8ca708522a5222fc43502ae214406080030d261dbc2b4818102f61da42b38d1315620d642148d050a82117c18388611a1d0bde21a815710aa214406080030ede15a40c0817b0ed2159c17b86810d061584599867f0a8213fa33fcd131a0a1a4c4494561800619fc34186810b4e03042728193258e143217bc43502ae214406080030d261dbc2b4818102f61da42b38727037a1fec17b897f1306244447d847d085225f217bc4350ace1da40bd81810ad21dbc00180c102ae1fec1c587270312214438b85b10ac2150423e82f7129a334a428c7ad0a86160a2b0c4350ace1da40bd81810ad21dbc00180c102ae1fec393818f0d26158435887af0b0613cc42888530b2218843c986cd1a0a344c449c4291561214e66e8aa108523342428c157037a06fc0608569138a2c8c2298b388ff71c9c0de81890d261fec41f85410d62227c6828d13156210a4599483f8a121ddc2c147fb8a860402393c58b0b0a57343a385410d61050e0a18ca089d300e499c41578ac615a40608ca3072e055c93643998b4e1ae21cbc0c118da5914ac18ce085ef1c5c1cb850a858b4f7439841578006172c2e98595018215a42b18ca310a655b441f40c1818213a400185cb0b9e174c1628563198a1c9c64b40c181821de417b9269086a0b141cc81570ef6158c51688510b620fb43f980b71426383217bc567196e0b161cc80c10f5a159c16282f70ff633b467888930a82151466f89c9164d224e00186930ede05ec3b48567086a55345528b27060e0d64430c67129b62d623fdc39901821eb43bb8003086a1fec2a093e10b0a0fb40c485930a1212e44a647fb81821eb43d7899285ef0b141cc80c10f5a1ebc0ab80030ace10d46a08d4519de114c31d8a2f037e16142a088991d210b161cc80c10f5a1ebc0ab8779000610d455c86b11ade13a41628ccb1936250466742c58006055c06087ad0f5e10d41cc877915721ac42748d6f2a261a4c3b7818102f61da417b82c52a9a25343fd42c589d2000c2e58d6f0d261dbc0c0817b0ed2143c2a287fb0d8a13cc93982c519661eec58c47fb962a3274549842919211eee1ac877285ef000c0ab80c10f5a1ebc21a83990ef22ae435884e90006172c6b795132bc61b144a684f30a8a49cc16282f718d51bae10a8612873315942b18399197a0e642b285631a8d187e2e5860c87331eec2b2861f197e03043d683990dba055c3bc8003086a13a435886eb19c259141db860c8dd712e425f8a3109c9187e001861f0b961baa30fc00302ae03043d683990dba1aca1ccc0c126da0e642b287af05fa2b1a1ccc3990182000c2b285631a921bdc7044399818215943d783991a99109e0df858487330e646604185860e0bdc54541578182109c3d687af030a187c0ab47738e624e0c5ac41578ace159469a8d371a72000c34987730ed22b040ab86eb0bea231437246eb8ce63a3230fc0c1030a000c341877b0ef210d4272819b0fe6169c96044278ac606142b2843501821dec65e85a719e6113451980b725821fca0c2c0030d0603043bd8777086a187c0c2944f0a12553c0c48193084e286c37580c10eee000c34181850a12064c3bc85670ac6139467546eb818210d43bb80030d06061427fc50903121612213c4350b0a000c35385670ac6218469f8ceb169214dc1af836d1c45061606080030b4e158c0c28541098612fc2a4842716562aa40788d98884f000c3a385931125061606080030e8e061421384fe8c3f10ac65a87f289ff159c2b18d3b1a7e16642d38ceb0ca22502213c0c100061d1c3d786b4830b030400187470d0616642d0877b0eee1de421a8185196a1fcca899273084e1ebc2a2948d0c1a59141628c910e4e32ba162c0032a26591474882c5081638da213c0032a261d1c2d785ad0b4e16843bf877b0eee15842b186b5118e49bcb228cc51992250464b4185a59e10c2060c003086a030430f889b084e0614341867f09fe1bac48a84e48dd7000c2cc85650ac2158c6928cbd097e1a9447096450bea25ba27fc003030a1a0c44d8561086a23842118ab2830b000c0c285cf09d21bac213861f0182158c6568c97098615244b38489963a03c454c4185886a226c37587fb084e187c06080030ac206143b4856309fe07340e7898908fa12fc2a3854927ae12244ae8e5112e202dc63687f300c613ec27c833d11fe243417a93748ff70e2c1c483870ff513fe99e8a2d1b2a1c5c2d883ed0fe6067c27f87928dd7109c44d861f0182000c2b285610ac610d44cd8d25133212d425f8ab3076e32f4b2284e9267a16c437587810f161b34b0146eb89ca066c0ce87f30c5a1e4a213c61f0aca158c2138d5a89d3000c2e986ea884f226c30f80c10006) (q (ReplayFast.packedGroup 6 0x28963d58704944705bcaa642898b2e0a2250ec2691605286e07592729433101489e424385de090a507d04720da12947ad4a05a4e65282501c48113f704544b349f58d06125a1f8c0b907e127667679059209a16d482549c98d461aa42d849c5823652824ddc03726f20e6a1e1d19f2ae10c4e36686d90625090e17e8a8e845718bc19c41d78bda1b341e140098486096c30d81d7001208aa4dccc4304d22852178c2f1135526b6adb858c934b1b3c1754999898656aa4c9cf5f054e40624c4c27904ca09dc4fa4983a28e102c8ab47b58f6a42324bfd14b07fa450a4bed18507fa45fa4bcc08504b10fc61f887f292e31d442c9420d841a07fc8394129821e04a4a28496f8f5e1b3438249698f561d6c3c0952a92cf1b34272460f8756183c8aa495d8f5e1f124a6c6d91dcd1906320904e928b1c7419e42c7858e190a4a0d4a728f123ee25a88fa89f318b427c83f88117022c20d83f4922b16842cc860c92231304aef490da512105c930800d001e52bc1df48ff882e0efa47dc68309e6125a470c2ad057e0b0c7b948d191a20aac15e90f891a33e7c1528f82869b4674257916e844b14dc468834d0c6a1f4c1128258869b04bc1a681528733165c1cc48dfa412085c8a347df841257fa3eec27904f6276234ed2250cde489a2dec403080e4722003c18f0efe01ac3ee8e1b0fbe3a3c4708db70b82360c6f082470b7a3a1434e85871d16582c12d866f000e317c322852b0c851a7634e934103a916f63ee8e1b02e616f23efcdb70fba386c1b988df0ea61f7a46fc8df1d2923861b9861b0c323784a5e8e5e8b7b0dcc3ee8e1b06da1d5474a87571d1e16f41b4823d0e461a740ea806b1b0637846db861b03da096c00386430cde4d0474547dd91c21f746cb82a7295a37ca470c7dd1b2e0b0474a47dd9b6e0dcc1ba93ef0fb91a7634e8e8f071a23ec4708d9e91f736dc6f48df3054a386a474c5c90ca123861b9825729111a761b9837511c23a5434e94871be51a766db838d1b3e23a46f08247006e238474a85bf033a0dcc0cf818f032e0a9414f8e1b1c0e05b4643836d1c8e3a1439181d1081e1a72474cd831c360a946db48e19b6e237e1b9837505860ab46cb93ef1be523162b793a29137166432848998b9e1952449c4bf271115eea0383390e321ae2217c0870af610ba430c1bb02e9215601d9638830f04340c340af815e2b24554843b156902bea6e80ae90a70c5c174431d8ed60c7241fc5b907aa375a3fdc5950b421ae23ddc2330112293a3cac6cf0e091dbe17f82fd15591b1e8b891690796459234cc6090c1616c231ecb6f2b022e7a2c5c5a50b3a18322a8c63d19e90d1e04e88552a9a153c0de858b0ef202641a392690efe1decae6856b0aa2046c34c85ab0b5e4b045e4842f0622560ca5981768aa349a427284e700aa154406281a28d6356fc5fe4699818a024c0b088d527191546074855127691906b13910105563ec230ec5e51bd911c68959151094a3e2a1eec09d02ed0d5e1818ace868f02640de858b0efe1dec3ca954d0a9e143c42a95cd26b6018c2b593d1013a0314049817302c2195c99988d503460d1c0848dc5243211c4320802924b6038c1ab82170d6a23ba1abc6570bee1ac41ab83dd0c390d5e54d8bdf199a0d5c9ba43dda18a563c21b824f16761a6468f8d1d07ba2ada358cc0f17e6301c5fe84372bc119060e685a50b3a18342fb8235128511c632b859b0b5a552435886c70bee26b423889470c82487a393c5ab0b3a1942363cc2f0bee25145b28d008d7f167c2cb860c8c3b187486286bf2b1e0d5c68146bfa18a563c1ab86be8c3b2fdc5fe843f21890d1e1de83c1085e167c1fc428586ea044c30e82298d9e0b9a083c7a3021e041c8d141d580d61eec3b78d6b03ee011c06a8deb050a39043938dd90c361b1c1a3823d1b52170401781d10fc21fd43f58229050207523ddc0d51bd61c9c36382851c820dcc1ba8e3d0cde30b41408c288edf1dbc39386c706e61fec10b87bb16d51fee6d480d51bd60a7c70147bb8e4e03546f586c706ea0a045b4476f80d607b46d447279b06035470787271b510d1ea4582851c820dcc1ba8dd90d8e090c5e38bc5068e4fbc3dd4347868e383c1ba8bc506e62f1c6c6876f0f770a046f5476f8f0e0dcc3bf8375291e52b47188e4506d60da425387590aa62f3a1a3c373178e1e1c3bf833f068e0c6c5ed8deb295a1d6a142c2851b520354393c2a51bd50a1670782571c1e36a46d98e451ba60dcc1ba93ef05091b1e035825b1bb11b167eb91c9094a487a0dac1b1036a26ea088c66502211ab67f2875a8c93186c324467f964a339c2978ce285e30bc422b4591889e30122b0c03f1b5511de22784768a8b1e7417f92f1102e1b1c40a44ff875645648a884a3094e44ac9a28f8a88bf010405144298b76082494b93990c090e5e71a81d085ef04ec0de854502e90b16a03813902ea06b601f93ca830b1b3427041818d5a1a942d84157835a4d1a060c5e50775000e0ab8003086a03040c0818510a2174c2c2858303121ebc41f868309721ac20c2c0c10006055c0c085412a25060600180c129260e5a060c43502ae030400186930ede15a42b2818102f61da42b382f71a160e5c2148d19058a573468b81850182000c2b4856519aa35bc22f8590830b143c3499415096a49cc59a81850f75) (ReplayFast.packedGroup 6 0x33446d4071801616b40138023070a00541c4807f12d617140f980c3238a47ec20283fd244e481c066956904ae09548c982b1054a0af48a9910f1fa601c414c829702060c2c9d78b788187263400585ad0b3616a42d180c3013a033449d83470a2624fa061c98d0016018c1c2838b024614ac28985251342239c4c38451036e131c355899f11fa0c040614123931a048c47588e72692147c4784123931a048c49b81af25be0c6c3bc87af0b7a49a44c7899118ca26120d7c9a90a3e266a091c98d0016018c1c2838907164d244cd851911ca131c26486930d5603bc4d38071120207ac4af81af02460c043e888c30dd216ec4dd91b109da46fa0f9c5c502de25ac03f85ad070a0e2431c82bd10923ea47dd85c7080a3f5c45a8751093607cc4dd46398b8a05cc287896b00160e143fc916d019a2d244bb45c5804e0e1400a838b0c72171431c8027002a04145fb896c90930afc15e8fd88c7325ac31c859b0b5a1adc35c800b0046005405180a9019a249c93387f906c623e231cc96b0016008c00a86390146033493387f8907b260c89547f9870a0e244be916c8c730e2c1c28639099216b42cd87550d66002c011801507120e2c05180cd124e1c1e2ad8e5506d918e6013801501f9171607e84cc8b7b0e141c5854f098d0c6e2d6859b0d66511c35c42c7907a43a20f9c1eb057a0ac400e859b0b463c8498f8f8b2a36079c37c8f6703e63f520ecc385002a43f4a7c8fa880ff25ac1c5838920b60e14823800b004616a4201840507fa41c483a90632ad2033412b825503b240dc8008f5b141e00d416392f90ff220a41cd82c100fe41da163c38920b60e14823840520ea0ff4831800b004655a412a900104ae40dc2d6802706320c6c14c901483b3008c00a8de680ff16fc2dc907520e61d44474400b801625ac1c2807f070e321a03fc00b070a0e1c03f86df12d501fe1c281d9208e01fc2d68027058e44ac37c830b23960a5c43e42c7870a076482382c7070a07641bdc2b71f510b1e0ec838506ee45b401380150e0d01fe1c281d91e2a01fc100904680ff2494005c8db109208f42cd85a3070e0e144a786df0c2207ac0ec8f15234e01241c591bf071246c41bd85c511ae18e484a85bd0c32027448d81ab06a245b412995c3218e00bc2e0807f03a21f843f287f500161ef497c80d901ae0b1a31cc849070e0e144a786df2a92076412b95c322da0ddc89586f9057e472a2e2c849047a0e1c1c2894f0dbe55242cd85a30c2207641358639212a570c12b916d06ee44ac37c892d0b8a472a31cc849047a166c2d18387070a253c36f861103d6076478a8389236218e4496912b06ee45b412995c3218e00bcaca492d83d60e1c1c286df03b23c548d380490426570c849802f0bba0e5a424c387070a253c2cd81d9071246c401185a9002a195484a85bd109202a40b9916d049e251c135892c92ef0e2c81b918f2326171c0b789bb094a3e5a0ecc1d9129f253c135897683b331ac1c383850b3616a4ae18c4d18e230a463683c91daa07643f587e11b9208f41268655212931b66388c29070a0e1cae185c7189a0e248ea8c8b18ee31b2645c387070a321eaa486de98ef0e141c395c30dbe16b4013859b0b461be48f582ad22060a5c185861098e30e141c386df0b36168c63882130c21191630c84050c8931c61c283872b86171c626838918e20f2410091d518db44dc15b82b9053e0ac47d991eb220645e4a768321063231b48674c71870a0e1cae185c7189a0e247928efb03fe0adc15c829f05623abc79e8eef1e1253b419083191dc631b611f951703a131ae00e85a3059607a41c383850b5a0b2c01382972b8631b477786df0b36168c63582ad18e23cf2636c387079216b41658027052e440c1c286df0b36168c6368c6b055a47ac638c6f90c1931b6165924e98d70e1c63583c9220644dc166909898d73bbc77d82cd1da9317e3fa92f8989f13343aa84c8989b00c401b8ec6989316fc81f4c29a00607b499d49af8b8e07424cfc50f0a56144c4d78917133d30163c087770e0107662ee81d897ef0e141c58bdf9f96472c7ec84a524412e7637f89958f021d6a470c8e111a1257e1c3838b021a043c4af930713292e2e83d82ab222d2de62d6859b070a0e2c35984c696df10148fb498ba0f6405c1519028922f0e241c594a49227244c29a852f1315244e4898527122d2d260f58070968f064c0c581749687486c8e284a32451263609d93e8926f14c428c89a091cb239404e898d04e624da472c8e504f6263259ec2bf20292ceea6f88d301ce0402561cac317392ce629a8b2a966b453c83582b123191c86281814706ce1c82599d04f22660adc7d84b27964e0afc4684b27964e3d8c1548f4a964f0a9c160901c962f06e417e934c959f1d2c39f8792901f203c2af4ac7ac46125a561cad91da22e82560c5ed0db2525255cc05524312ad62218b8a956746d490684af1f812ac65bc8bbe955b144c296852516792a962f686cd29292a86a188a6e8c83589c3204927837e573248fc92704d6247a54cc7dd17812a565bd826b17812a3e31086230f252a2e90e913a949f16546b84a478b8e26ea51dc6d924bd28d67ec8f5b055a3df2519c2b90562466213bc277147528c676d80f7149528be5a08d2b1da234c2516d3b50376068c049925a94531b3ca264a278d9e))) (q (ReplayFast.packedGroup 6 0x23f63d188fc91f3021447c48c98b5e232246bc13d11ad252601b89ae836b06e40da49478d92583211cc08504710fc633383f09287000c6c9493f800638b249dc0031ce124de0018ddc926b000c6d8492f80063962492c0031cd9248e0018e6e85f3168417c48b7836622da490cd1b23d1246e7748dc491fb0c1ca9948f9a19a50da445c2ff1115232636988c891831e7446048dd86024c22392c2fd25610d6e10492a486870c1caed431d8a6653f2113c5eb06b5070e0d581c282af0c0439240ff82ae098c07f809d1215055e0ab81cd003a24841138ff704c603fc04e859d0b56195448d4261803a098449a4263803a09a44f3801c82af055c0e781cd063a411446e834304c600721a1c157039e073418e9045068523761a0892e82af055c04e80fe915f02dc3f941578682073c0e6831d208a007413488dc81ff24946f892ed063a055c3d681cd11f20964979892d037e1eb42b580250b3a072c2d2801308c603349318cc70c1a086437988af25ee03fc6cf8ace91f324dc48f92ed039a09644918157063a1eb40e5821d019a569c3a888f911f9248e49b8157063a1eb40e781cd208a072c491924d0439248e1a28922926f07ac0ab831d0f5a072c496924d1d6d24b62ce85a50c2124ae132801c88ef4b3423b4925924a00720abc01d02ae09ac4d14157924200740ab8345124b09ac48c41578f520074135891912f604bc29681569243073c0e6831d208a007413589649237093485e431d863a245e130801c9227148c9fd431d863a242e00e826b128523f600e81cb039a23f247cc8f9003a072c0e682ad1fee096c7f14901839e072c185802291fb424412d90be91f300740e781cb039a428c12d908291eb000c70b431d839a0c720fdc1fb1fd523c6b0e836891cf404c81282a11ead239624c84ca8687250c1a18964803b0074495827312ad23662ce85ab0ca9007600e88d912150076472801d11d6239c4a548eb839e07341b1904491cf255c3d388e711a304bc9cf414d8e261d7200ec01d12b62364485835911e2206c40987d9101623ac4a987d112960db4a21814d01de0abc46848eb8262148c0f988f4829b0d640d5812f0299239e17e88f4803b255c473895b0d2616bc0e7859d03961acc35c8353003a25543d79447121623c440988151016223447589530fa215044a5858728860a040c589a5129123ae29180c2803b256c1a9869311d6242c00e894b0e1623c440a888d25fa14ac4a848f1a82623d200ec1cf039a0d8400e48eb92b60d4c29792c312a1239e4ab88d9121623ac1b1894b025e239a475c8d91216073c0e69045129604bc4ab88e791ce1e9c47a81ab01e205349658815282123664ab809d04f62362473c1cf039a0cfc822834112950c763938258859f0c7416748e581e223d2468c1cf11a240f23e8c1450fa1236e0df925890d3126c1d583a508e11cde005837502361b64886953f01062f5a39ac6cf0619105639b87650e690ea61d4884710d210543b895a291af0a2c19e487d86720cd4317950c90f305bc04393689097332458e85231979116e22d844f13b917ce36585f2901b0d4c59847f98a3a14d42948d4a8fa3073c0e6871f06791c264c489cc8dd30d4c1a88b448ccb0f3c892448b8c82122cad6423984a608e231ccef7078e3bf21f0c3c907aa44e2005c3e1001517163c1875c8b7b1b3c17445ad8f021d722d4cd3d230645cc201919a8b4706ccad2459b8b7254a42ec92a888f73d247b482ad1edd0f86130827312b10e2e332884a87130c1cabd4387a16a20321c2c4cd0ab90dde232846d016e10ca0f9c35927f64efca0941b787c221e20a8c1ab02620542061c7090f3a1cc203fc6cf289501de0cc879280e300dc2e384031bf253ba013c1ff03ea3faa011c6cf05c9007609c8334802b45e41e391948017002c00e801500e206dc011892100e6002c1c38027042e44dc1e29286804f002c1c28387019a0c6a011c1b70186002c00e8015070e01cc03b81eb03e6008c82985c7006e26bc3f3882907160e1c8f1800b004e03348ec83fd073a126c252947f1f65008e005801500e2007403b8389042a07ac0db80230b520f1403f909d20c601342ee85c7006e0e5c12d90d7046e094c1bb918483e70ddc0f9407f80fe002a1c4c00b002a01c400e8073036e0e141c3847b078a0e2223dc1b7070e01c4005838523ce0f441c4c0cd21890c6e86283c507a2479a0f9c1b7018601c40058023002a0e1c1c491d522fe0f148fa8173254107662b3856508f506de1c29047018606dc0ec91cb054a0aac8b689991f5107661c281b7055a411a0dbc385208e030c87e81b723960b0c7d482bf22da05c40ec41b7870a030c0db8fa9208e002c2d68027003a166c00a829703e6546c15b912b061601da0f9c385208e030c3aa82bd22d906de01381af898651fa061c00b003a005406180728247171ca6a40c380e2002c1c283870186411c82983c5019a418a061c0c300e2009c1c2801507120e2c09191b1237e13b40d781b7099203f44c6809d127506de1c4838b130e245c9f4898d0a0a26440c487770b0e244a0d7c38b070a46fc0138015093612840818fa88247002c00a801d00ee07ac1c3838b0b8e00dc0e887e71052048c1ce849d23c60f1406692028247002c1c48403081203348fa40c380e2002c1c28387238a47941e2920700ff) (q (ReplayFast.packedGroup 6 0x3006038961e97ef01c4ad44b2f80e248f2594c0712c592c8e0388f1c95e301c4aab4aaf80e24e6a553c071281d257e038895e954701c4a114a4580e24e7246ac07111a9285e03893148ec701c43b14a1180e24b924acc07112b11e4e038926e8f0b01c4935477d80e2494a2fec0710f25068e03881a28ae306ac1a29613265515be03896232b0d15b64c887008ad701c40ac926a8a7f01c45a483be8a2b01c4315895289db5084594444580a608549b043f38b42166430843018fc61edc6d041718b421ada038c3011bee0fcc6cd80df088a01c4744817125450fce1f98e99058636ea1f9c3f3088b11140388e890a2a130c70f84ed1b75145618080711d1236ec28a8d9b27f237da28ac2bd1c3d13b615e8d9a888b3a6470f82bf1b75110e37c831686030c041528dba860332a418043ff935603d444043f380e23a243aa856b0ada05cc2ad43019c3e0c046cd435d801a4f9a180c0711d1233f46dd82ad1d310a1e17d82fd14a9091e01d80fc8373179c30841a1803e12620ccc5fb0bfa2b9a0c8c1b117ed04ce37c86b480e315b41ff8a1100e20fcc0388247013a26aa038c56d0ae21e14099877d0a1e06843af94c30eba06440cc81b918de4c5c162935f02ea53b403841b98a1e0ffc508813303421e143be875d0d261d7c2b68571298615ac0c88199103e06e41ae81751646321c6458301165d06e62b7856d0ae233a466a8cf5088614fa0d0c1331422091c1ff850f032206642b685711652534404e817501de2a9c0d9810f050e04943e7881710fe504c9c38cdd088a285a099ca11048e0ffc0d081910ada15c419f8a4506ce53440dc87a90266335428a83791036220c553810f26ea56649e08063086a13b228ac247148a0d9c143c56d07fe284417e8aa68267091c522836707fe15b42b592ff048e29141b0836707fe284428a8c85026615c466e856d29a20a1c22187a901624a445534a4594220ffc2b68a450a2e2cb41358afc948b33d41358c3e942315ac1ff8827988233ea29fc6930d560c0467b44ed81a628421f9d4d714890d76a858e6309da39ea143cc470a2a30fa123caaf01de0ffc2b58c93048e0ffc2b68517194d091e55780ef07fe15ac2b6824725fe0a1c60087a9154e0ffca68810f0ae20d7466e84431e310d760d9835d2a010a1e2b5827317f5091e3918af1155e0ffc287856f0ada15c4551849b195632d414386ab1b7638e473d80370b8e0e7441388770a7e13b473194c529c60fcc74982471bc932d62878aaf15e21e143be816d0eb932ae07c87850efa1fdc3ac875d1d3236ec6518365053253ca551caaf196a2abc28783ff195603bc3c2877d0ade15b43ae833f154614446534aa399ca337c55187a5021e06cca8040719b7638e46fb8e7b00e2398a65ad4c71cf615b42b887f71c72528ca904cab81de15ac649cbfb19f615ac55481b10ade33ac08787a7069e54022d1c10f0b452bc61ff8af104e62cb2180c1b3060248b2594ccb3166214545944aaf9b3632ac6494aa7955e14545534cb38a2e14bc67c4caba9b237dc654c2ab1b75324e6498e7b07fe15b42768ca799ea09cc5fc4c0197f214546004c8b88862cb428b8cf498df0ffc2b68c8b164b2c942948c6e964b2ca42888b249947169c2cc865496470ffc2b5856d0ae2335466b851716450ffe1ff8c93a9d6398a1ffd4eb0ad615c41ff840308ca324ca838e2e95f309ac57c4ca18ba2195264fc00d1bfd324e649840d080e396a649ce6b07fe39d2645c56b0ada322c59f8b2b0a322d2a645c56b0ada53c418e8ce2990f549ca924c7786e615ac3d687150fe128261808a0898e3150cad34c6da0360b0ca354c6b8a5622ea324d43127d90456324811509c531962e586f92a3531361618f7091ef0bbc47b4c298d9a1c025fbc10f2a01244e098891297af072c10e86f904312de62e586b8969301748d44091812218c411b4b4582720d944304b27a93e0fe4316875e945b40f4157900a93cf02ec01449dd889e22ca4e6c09f012e196a4e5c7550d063cfc83744f188fa50042a384f090df21bcabd4825810a548a368c24d08162272324c4e127da1b4414b4247848e170441287bd0c921c8c144447981ae11e24e4cf3b23920f4c90540618b4a179c2f28061005126ee195836c935f1c4c3ad46ed81061bb24d4d2c71ca91cce3cc863b0e65269e2a085870316500225dc04301c212ec08149a58bce085430847f18bd258121dac5dd009a096c1da87f11d751a8617f86a128c1002e0058a2c9347002c4e449a180163f9242ac00b10a91a6600586988303002c0c044e9801613a2356c00b0d59267e005960e91c7002c471471780161c5a411c00b1045050e00581429337002c9c6499980164ed24c8c00b2c35263e0059372931b002cb17498780163eda4c2c00b2775260e00594d292fb002c9dc4977801656424b6c00b267925ae00591f092cb002ca24495f80164ae24adc00b26d51d8e0058762912f002c44b495980164b9a463c00b118d255e00592d092ab002c956481380164b22403c00b24b5196e005865a8d77002c35d4029801600a22d8c00b0b610b3e40b8813100e202c1674953801649bc3178180925758aca54426197be098203bc19700ed0be62cc82f880e3127403841b78a3e06da48fc92b123d254619f8b26885f118c217494f8e26272a4a5c0371b91) (ReplayFast.packedGroup 6 0x8f410d8a71047d245ea41891700ce1354138823d1b2e08d2718cac901e22d426cbc0c5019600e46cb8085034638be40383109c5b033406593c69c4f00e404384e90cb62a8c2724a7183a601ac06280cb0072365ca8680851c4d0b760718d1283c31c7c83c4067847a57c4a8384d5019a01b411e806704820714aa982dd0cae1d343a0821b03c20bf42fe8a171fda2b040f442ddaaa6541c26a806f047a019c1208a710e9a1d4c3a0831106ea17f456082dd05ae324c245423f9c5a42cc11f902c9c5b09347fa4e298d9607a2703c0071c0d388e2e782890ca5387e62080a89b4304f40d180e3067931a600b8da08fb703c43ed4a318f724d520abcc691526055c64d44259db628c455e405d80ba10940d146718f361a543388673047e438a70bc0710781384e7068c41028d2f8e0e9806b0e821d34ae48e1889ab388caa9827104de090411e84d50082572410e82231c3e384c16981dd203e074c0358241047a383470b8eb92c3a2f8c0dd83689c2f08f4111830b00ce087404888af2c523c7a26ac26f1c46087411182712aa6387c709824103a601ac11e830b00ce0b6c5ad82d303b6407c0e586df26aa58a405b8e29019e3834b188c411336355c1b48df720920c9c70b84d49c5308f441c8081279e08fc76e4e13848208f47094e1f847a528436f95071c3e3ae2713c59f1b01388eaa9827104de090411e821d0446074c0358e23203e0774169836b06e204e40dd816d1c1a2f8c789945d2809388e11e955304de087432b94a11d721b7c70fd50d0082165c9304e138e821d347094e1b8f020c941754e19942e2cba70bc23f049a42aa709c1d300d60b6c18580670bf9383e32b823496b71d0c5ad4e0d819e031c0d14e079bc217f2701d02f20120abc7a64dffab322e4a6ddd02d1b763e326fcc7ab165137de0fe92a297872ba45328bc3177a3db45d04115a55e04526f9c4ab196d340665b84af2445231646286d50b6128d651a8d0123ae41da6f8c71d0b6137ae07a869f1fb137a6551931096b71d3c2fe4b5396b6149c5a94de7895e12b48e24de59f6a3eac1e48eb09bc31b5c36985b09bbb1c5c285c1430a1537660c093e49ba718b42fe4dcf849a27226e4d45d0e05371e3d785889b87109c68d90c49b770aac8764db38de21bdc2fe4db1a0e6411c1e39052904b00e44124daf9d8e41cc1ea90469b574d5436f4da98c823a9c1ea95ac9b43007c08e4d9da16208fc8134d858e821d342fe4ce799ce45b26adcd5b1b0a3c141e28f029b0b0f341e9916489bf3614784405d80ba137a0cfc18f033e034a6cdc0d3033e2f8a6cbc19313061eea363c6c72ae646241e391769b2b196caa34d9381fe260c19d4d8d9b1a3c346c98f069b1b36348bd83cd231136366c68d9387960f5c7824d9193221bfa6c6c3cf22ed19665478acf0cb108ce042887d046536266a386529b0b047c7cb4d5da2ce35748b44d8385ea31ca6c0c1d300d6068c4038b2e9ae71eac3ad4d718f521c926b7c18d02e935b63c087770dfd20e641c8d6d1d820f5c8254d6d87a20f4c7644d6b82d605840d14d659a763d5a6b1c11d034535768b38d5c85230a442d84d199a3246326aed187080645f26add1771e0e0f248b44d598c1a351e4c88958849f1eac380424b8e8a3002120cd47049e090412590749aaf09ccace4d5584224d8a120cd470482092c31390009a8f40dc125cd470c4e093412591969a8f092c6a34d4d85a652826a4c2bb2079351e11f90b89a8b17343064d43942e07a2538c23d0cad29b606f8028938f271c07a80f71361271e4da80f1138d29ae30480ff03020dcc4c1871d0a2a0cea534c8130eb1299e905824d20c504465348a6714d629b40888a709a83050c2844d3f846218ca282c7170a0934f615b82bb20ed34e669c805100e534ee15b82bb20d534e62de82e90bc61832690cd21139d23de17e88f69a6f1b349464d35830215b2699d02703da4232691d063241a0ab48834d219252099413c8b6d087a312a68cc2c31f29345e16191989a272abc14b4b37887e2cda688c62d07f5140e281807686670ccc11d4d0b8e2e15ba682c56f0995340651a82c319fb0aac88a4cf799ee0adc14f8f7a99ef3e2415590e699e30aac15b90e899df0504675c13d00511b461e982010da1137e26f93cc99cf3c241e49178974b16142c1818b28b52ad6591941681db044c0764a2d88aa4e1a4ebc1bb154d23864708a2d1e9d01d66e28074939f275c5d289cf1726371455a4ba588aa10fc4ea8dc51749275e5ca8bb913ae10f46e28ba699c3208c6de43ed87da1c6c93b843287b703d417e87a906a20f6a66fc5c92b75337619088d299af1eb49bb4cd389b613d427b8cd18bfa01c4ae34ccf80b6015c0d14cc5832a4b4c92886670861330e075868f2815330625a95f88b2350fc0898498887710ec2c84cbd8b864cda65cc03b0f0932de65b8cb91fa212a47d34cb9893a127c7d84cb79f9a3f7265ad43129420c2c3dc4cab811a068a654c3f707ea18b42844897912e23a2653c1a313321e12649c0cb018a15ac0d14c8b8f1217b4643c8af077d2d2625f92d680e301c45a447f180e21fc24a9c07112a5321603890d0951701c45454a8f80e22a3a563c071158d2b3e0388ace801701c400547bb80e21eea142c071050931be0389540988f01c4b014c4180e2487261fc0712c45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bb257bc34f15ed0b760ce82dc9a67515c6ca48978c46225a659c52d1965272e25a89ca8e67147c3994107860e041a17cc5a705f109f6033827c83eb07d46d1468d8d1a3a3a1f6c66707d931c63d68c709297019c4a54a1783a6285a671c79f28691c8607487208af704e42bd4c9d83625402162c36505891fbe03387ee930b073c4c2410b80ce042a52bc2fd14ad326e895913f07fa451a64acce30a622d52604cb3119c62cfa05ec0bd03452866604840b143130268a283fd22990a460428253050600a409e829096e347148e584ad1f512c5678c8ee8881b47248da840d23892a4e6998c088a93133426885490931274669d945e860727441348b7085e70c0c17947db993a326c58a8a93192a069c3ed4f259e1245e48ca87df206d3c8e1739455100d37ce7bb8f389b87370c0e582e2894312846f991c29e333c64204840d22613c762af855b09ee13323b9c7970ee5263ea2a898e989f0d8c4698c4e957f0bfc17e8abe905b4d041114643905a190a78cd14d2252103c8a44c09907a3022786d1cd23da0f247a04f05987e1392781c5d328d908be117833c951b0bf41778a8c950b0bbc17e8a849dfb338c5aa8531167d3be600389589def10148a0429181fe0a4419d4ee9a2ba44b420591489cc7039c0d14b939cc622ec5c94b7f96fe2962543ca8720c60a7c8834a87971a0a7c88183c521f90bce1798a8683eb07d40354ee7800e3002771c30305e62a226d1cda300d53b7609e8e0c86b32b5c1ac8b969dab007c0a095029a5b2b5c4598b9299c714cc29b8d2c957704f44ad4a4995762922566ccff165640ec6714abb959a4dfc55d4ecfa2fe465c202916c9d93332464b8b1d269e55ec29b93bf02a93b0e7908f97206e0aac87a49af8ec226bc2ab4ec18f2e1a6c3724ebb99922c749bf8cac852308c414883389d73196c2724e9fa44a41c48f287df1e6d358e0038d629a03488c68091c1196d2cc62b9941b166139065518ac6966319fc2938529166130763668a24871706cc3d4838a96bf0bfc5af4c158ea603fa604d147226e44ac81383c511392fd672095ca97b31114ae5812a87170c1c5fa8bd9183a30241c58c149d3b034406481a29ceb39d473348c5918a17f274dcf11182d3a660d8854586a6151274ac9912c213a4e4c8895f0e7217f26d1c1ed1b453a3e19282949c4f1de43bf8e26811f023c1fa4e8b801a333c5e995c90ec13a26049809900513a1610782031d8d3a061928c6e9cff02644cc49d786e2275c1b54671a1a619c22aac4f50aa939ee77d8201204d39d61a88aee9ce33004a404e6f800e1e4a736c7830ebd2bde1a9835115ed39ae784919507ae4612478c4af094e45aa102c8f106e107be10281ef1da939a60e981e3142f01ac50b4e67ab322fc2732c59f258134161ba8d050c9319244a64e63972e2e4c2978ad69cbf050c28345138a2614b457043cb8a560f2a72dc49517bd396619d813d1a260cda72ac375100e00a40d180e705d5336e0a18cda8e6b1cd437e4b8194be0bd45c04b7f85ea2dfa6b1c8d51ac533ce9af8d9e964b2ab46798ce30a3a2caa556caad16492e6e5cd8ad90a4a2b725cdc52917350f2e29b8ae28637431418d91a70796471a247c48f0201394608783429c930dcc0d14b4f81fe268c3ad45118a222d3a4b9c9731c920f5c1e9912e9c933bd41e88efc9c8f1df455184cc9c8b477c8dd83c724290f3679883cd23de0f5c79143cd87960f347a14245a1b609148c542499ffe092481a4e178cb6201c70b4e43a9523b0c29f4e41ac524fb271fc2ff14c5385e2f186da9be358a445c411d8d9a0472425c4ed1095359636c83109a8b032c6a24d3b9aca34ec15c8fc89b87378417342719bc20baa033c06704e11bb637682189b3b201c18644d58b9213526bdcaf1258909be45f81a280cf019c1374d57800e17f20abc157192d3516062877d0d7532d607a80f71481299e2e185c7272241fa48bc5cb0e7a311a38cc33d0e3237c2359c5cb18021aca3e0c8850c823a9c74095c08ddb179c5974327980230fc2664241951e19520e2c5c91bda35ec3a68741188d019e0338327038a189c2e48241047a195c9c08741000e284448b8d9c864f019c11e8239038908fe01f86ec847317246a241c5847203340658d57038a554cae687c10892299a0e2c239038a019c10b823d2ac21afca868307047d093620191fe847338fcaa982390f5e019c9a08241047a093497b87c5295205cca0b42399c7e554c03393410c12090411e8dc3049a001c11a80cf08ca107411c947b14220c9c1908219196a385a3cdd50d0f3538fe11e8067046a38f635f950c9a17342c2fe424dab86093484a4e398f121dec380485590aa367c5514e358e321c7434c4a1b94361ee26e7d52d12b10ca62f283289b87373cab34d978e320cf25c6d047078a414a033c06704dd29c652a8b9315ae46045c6495f93221bf248bc2fd038919c646b896489ab2a3c329406780ce135413880cb019a573448b8067048208f4381923b122e52cc13884d5019a08f410d8a710ce2365a48bc91700ce09c426a80c5019601b44af47c184e61f024afc241047a001c11a8239286e257ca3d83211b6628d26cbd5a10f35266e049899a922f090411e827100ce195c3a987572a0e554c26a80cd2a564f945528dc51b85019e48b827100ce071417e94b309aa) (ReplayFast.packedGroup 6 0x3a4a4d507589224c948264f779eee41b614a932519093dde19d8e59032a4c945194e49899a4abc21e42d19eee0b4259ece49055341b41548b3ca0db445415290769c93466487a82ad206d32467248296963332bc6568c9113ba2c6224fc49f237d2b363f885b0941b2834566506b887a2e4e9578bde941b283483582c11ead2a2e0b581611515143638b850c86b30d645c94b3996622ce467f502d803251da522ca45207e40b282dc8130eb5022603881a3011200a2655c089195540b6522902c9d43037c637466587760ef42cf8ea083af075c3824639844205da1f0c66507c218e2738c0071ce13bd677d8ef52255356e0338b5e8fb715042a687db06ae356a5b3c41b03450d3e1a78b6681771fcc29380bb07813c060b793689deb0f2489b4665a25e199477a440d881a1024205922685ff0bf417f4acb8e2a0da217fc2ff15953bde82d8f01081e3bda830c0f902b201c4014505ba26245742019144a0b31d5c9a950538d4e1abc2d8480f899a13744074f05813e025c4c74f01a25a101c89348239882028a194c3290b62208c7824ea99e020b0c754504d987e1242825c253067140fe11885b0a07b017c4c7503b83c2156a321c5bf0c860e6a23fc47f0999297e17d8a5e9433286489895b1225140e63a886569f2b17441d141478032051a73dc43308cd17b6b1485ec9467340414b495394663e52105c1cd12a63b1a0ffce7b03fe082c73d4f3995e216c20f7c1ef265917b6ae583bb2a8e17b41744f15ab6640e479c83d11e2940e61eb83d3238d40be20291faa05b4e542d8480f899a134426d880ea0470044930501d8bfa1fc436d4147802e051c667501b9bc20b9280cc62b0c5e1e4a80bc77d246d404e15f911ca02305b46fb4fe385623e5a4acc29f057244520fdc10b12b107be0f781fa9d8f1bd4377895918022de20ffc1ff1d8d07ee0fd8ec69f6f039c19d4a33946640dc15a90769f2b409c941911e9ed3340414c4f55852e4abc4fd4d21857a0a9c809452792da10aa288c7f90a4e144268cce1507a23892529cd191f5111ee23d8a5305560b0c8564d19a08e0aac87e4c93a21e3f4c1559070966f0d4459b4c07a0ea3f5c155911292a3254472a4b99a1e60aac7ca4a0d857e2832566cd1920692aa65668aa8967f2a3c474431d863a2cfa0a1c143011d2e068de82ad21f52d4616a83230345254600f8fe3034523866b085e916ad203615f82a5220110f64a888e086af0d4440641f59b4640e203ac7450e72381a00dd21900aa01e4066803900361e3c03a837516da18f401381f51e6229447024027a8d2006e90c805100f200e46498357003655546e48357004e006a179cc1b087a301a013c2ed24320154aaa8079019a249c5b6817728ba027405f803927ca01d44948d2115a218f429688bb1092415a00dc35700f20334493807906ae05dc7b483f3243201540289607013a032c46a80c5019a00e4a7a959f00362db47aa85bd1f6e0bcc5cc8b51004e0e3caec8b8108aa46d25cccf890b962e627dbc3f307562e627aac07906ae3da41f9921900aa0144b0380cb11aa0314acf86f91eaa3e262688fb709993da67b4807886af3e24936831700f2184ca8380cd075617dc1ab4f8980f2184c7b4d21900aa03347b44b999d1e2b447fb863d05fa03c45cc8f8896a30bb42de8b50a01b05a40af81a2a00f0dd468093f2a007165499a500185324c946374ff7a56a09e41328a809cc710e46034d0181c6398a65bc2410cad329e395907a895b072c16c8ca68943340465b84ad09413fd639c8a17118d1e563d787949fe70c5c18687af0d9e1bf27f5c30d0e053d567688de917bd297e17e92b486970d2c52f4a539fe6401a1a5ca3d14a60d2c5324f4784b63d1a329c5cf151e1ce432942af9eaa418415790109fcb019c1018a469fc70bac0a094de9fa3040c7e6c0070ef9140e2818e409f9704c40f94fc9a54e1a14724c0e701c6392414a4fb789ee12627d9cdd307f117ae2f58b569f6326349f2489d913a418a37fc7ab0dfd3e9e34286b8952f2a5c0788b189f371ae47c6d3251801374e3148dd29bb318a43348dd89a233444aa18b289dcb3b945cf4f838512164a5becd1b16f93dde15482bf202504de09381b3026d3dcea6094950cd222ba7b8c3990b2538fe17d82fd1c7d3dbe39e95d09ed30c6c5b64f5f81c2091a7a6c6a912b1227644e91b49e87037c94c4f418c5e18ac6d94f3b8ea2388a5a6c6f716993cde32b87ab04821bf25b5c26b16d52c862968b209e63112c21b8ba69e333b5c4744d918f563642774c417295e55b2771c7ab0eb9294652895d89ac3251c4d04b03a6520fdc1fa871b1b652b46581827915a12e664948b9904f210e4a67429b865a358414d4357aaea0c141ab4ed78b3e165c3084ed1aa6e507a4e7c435139d3a4e5fe845b17f5325ea4881a929792dfe3c1869112d92df676b8c9696d312749104a5184d62da417a8a5096f709ac5bd4b519dc62dfa59bd42f163a2cdc5a842f385e62df25abc7ab1d2517fe2e486110b3e30da0ccc19916ae17fc572420d841a4742747c96d08612c0e5688265160533ee5968cfb1da2340a120c5cf0e8a09022e6c5950b99226e2d3889a9cb7126c72d4da39b460af41528f7e9b4743dc1558f9a9b2b40347a882a720612d363788a8f03011c862b98b4c86570cac3904aed869e)) (q (ReplayFast.packedGroup 6 0x127c7ab84b726b627bc37c830b1a0e164225bc0611426127c1a282ed17421be418584b71356115c3fe850f021a3bcc5064ba1868a018424f89ef8b9257b224fc70908da0d1424f89ef0f5e2e4e37988e9166f001c54749ef893e12141a24499898e2c6424c449f868a11b424f86f9061612dc9a4854d0b2301ec4408b931469127e1a2846d0c9a172430685e30bca52ec3d68213198a127c59b89711741127e188837527da164456784c7093d0d160308f15068a1c221efc9ef07bd0d1603086df068a001c131821d1a9a2d3459e434580c20d143d6864d0c9e098c10e86df1a973ca4a50953b1c0d348678a806099ff3e947e283d51d590d16030846d1e2901861a2806116a723a431185c910122d4a347cb0727a9018603093490d1d30ee85183108d1f01843d683450b921a3c30894190bc630ec3478708998b1eb466b8713031e2bc2347c0610c9a0d1412b80ff10ca06fc66286f90d3249643474cc590ca0d1403085c90c1a52ec2f187ad18774bdc604c007159d2e860c78586973325dc72a4061868a172403088e91012188c5a9c6bf1493001c50848eb82c64182458ccff0a42352a294c55f00f61ad4598867f0a52408452444858d7e23a2211c4230cd50676063941c827b1bec309406196da21941a28213033a0d8c47583730c9a172412a809501364c2c0c9819506aa04f44ad806121b23ca46ac419d90ca02741a2821310ca02fc11e819d04ae03fc25b94bb1bda12142f28355153a067c6e290d918ce256c9818b37163222c259bc5c90e721d146234b199dfe1342458c31d23262cdc5a944b78df21bec3048c3a890b119443280c704ae03fc04d8095068a52ec6f685e50866527c25b81010bc617942d080c7019e026c04a82131b7a1ba4242895b2b260c42374c0071bd112de0c9813f00c106761a288650b921d5c3a8873f0e9603fc04d819d033e311c57886f3061612dc1768b1900f61ba49ea419d868a21942e487570ea21cfc3a5809b012a03fc0f580bf0c9a08f4063819d0de60c2c34c86090d1e12de72484b729f21a42347d4e900f62f7c347843c833b17246f68c47033a01ac0ea8d9f1b6e01840708a470b8e22c479e84a31e692d4e84e90631e5648bc8da4a079c0e0c424f3c431198a35ba29ac0071b090a9629a8f5917320af41528f7a936b2cbc10e453593ce34845d0452996a614a429a8d528fb742449218453089e281a248c49117bd152672385488dcf1e84373434584ae0d122f5cabd04f626d21a2c7db068a17ac393821d28d22d323edcd75043a0d1675b83451fe609540e9806b0bd61c9c1a2823d03d621940df809b013a293c5838f210616076c169895b1e4a3ec47238195018e02dc29f842702ce1f6c633880d981220341fe90329f6301ec21e4f25893601ec9ea4f21837e074c0358311165e1ebcae881950ad61f147bb843c92bf1ebc4af4eb783a601ac2f58da78e4e2d326bacff3068917ae2f583451aea1d4c7f94d758bd60d143d680ff062e0c347f98d6106ea1d4439c8db30cd22d9c2c145918b424b742c845eb868a1eb42f5875725ee21922f5c34501fe08742f581d300d61eb4327831103ba0b6c4099098893f127c4404d69806200d47524b7d86ba07a21a2c2550689233610e830b294105760ae88cc92c324845be844f12c121c604b809f00510d661698870868b0d1404e8864868b0bb412b83451ad2087475b924506b135a612b80ff068a074c0358b4d11362c1c6b48d74969b226c5278b4d1ee135d617693d5087a2c647a1940a9ad3226c527803f06ba53e40f481e506164ffc59e4aada546121e53f80db01ba38321a2c34505da35a412b80ff0bd6448c432848700f63c822f5c1d300d6193432785ea868b08f412b8865017e0d14176848700f62ab46b4c21d1d6e4914696cd2d17112ab624380bf0c9a193c12b80ff047a2ab483c8b6d1ad217ae2f58d609ad303fc188806500ea10f25b5cfb100c92ab67928519940a4d52243c64d0c9e095c07f8e9506220c5c6f0821d03b6448c0ee895b1342414c2438690868b01ac6ba8da7116235a218ecaad0a320c72132cad1068a2dac5ba826518592dae13c8b6a95f30d046154ad586822b52374caf916210b6616d8310817b333c16c80bc8d171ba454f868b09411a464d088130d2142e60f4830b03c909c61448271062142d60e9806aa16708741858b2ea15b087418b50ababa20cf2851c00f0206201c06f82eaa13301942fe433185aa0b5c198807703452d365a693fea12f0dcc54f4f5799be22e21acc359160e07c24f3cfa5148e3d5a05cc0b913cd42565478f290bf9424e52391b4961b0d0458650919426491c64c480d948e203460445c58ef61712406ca47101916b63bc85ac96cf56bc23342d1942e26820d2d52f16cd059e16881a482bb059c0ae81a2801f003ca4250838bc62b3a79fc1d5148e369a666d1b9240a128c90b4c3b81fe193c409875c981340c487882ad22e92e868b48a4720690cc60d183311ed12da640382ea968730ec1358ccc88430a4c64282951a02108499241e78032079a592d42917812b6656c85350a662e8256ccae90a622b6224fcb43164a12a424f4b2596d2472a18ecaad063a2c92345d4b713fa0cdc19a868b1e7d0d361a68f988a332c9428c85331695146e5aa851b169519fe604867ea0f327f4a5b88d281d3) (q (ReplayFast.packedGroup 6 0x384a495c92b28ed002e1ba800a922f1d2448b4a21839636022b5c1890ad514560e685148b37021c593437f86fe166a356c0ff0d591e2e5c690628cc31e0c740451b8f562d3a02ec78b00b91446a5c85110a35197e32f86611111145e5da8517177523be3ea94f911dd27963ea925711dd03ee07d80f90051278e14b8fb7052911462288e9288b70a5c14a80e7261505363d68543029911464f1845b08a227924f1c9e308a6306a369c5a10da63e1a50ed1b920ce3334523476383a601ac3b147d593861f5450e8d491e9d287615a82b31ec527be4f78b35056a0ae481a4a139e5e4c8c0f74a0781fa007c79149ef966a404c81247d5856e0ac415c8f9e85c70b9417187790fa9270e8ac911f05823e2a4bacd010525233e467884923e63d6a458d3d3116124867e082bd20c523861ba82d7151d233e7cb8d17206d21763f9842d0cd20f023eec4cb11a628d23edcb8b1fb91c864e1827b1439197634690c11c31138ea838060896f492c01444b3896e12cc5d244b789c2138c3bc95ee8917284c3ed42778fba09dc5e041d5a24628d20cfc8cf06d9018603080270253085c00d403b9b0a293a013c0270036018200ac01522d9009e01d809d004e067c094836d06e6369a094c03b004e01840cf80ff019a2d347b881d5212e36dc712849b1a323f9201dc19f0cba009e12b803b004e0c6c094809d00c204a40cf8b0701fe01b4245885d0879122e07f81eb047a01ec24d8f3f0e4104a601d802706362192093ca7904d62a6a01dc061019a21940948061004e067c46f803b024e0c2c25b83610526122a25bc89b052e10f2093c311007601844328129004e067c245837511be12dc490403b80c2237c094819f0c6a00ec0818127288e11b2093c0ef00c60bb41ef89ab1366049c1a98ed88d1f05940ad88d4896f04e423681bd11aa27c2094c43500c2009c0cf806305da2384094830b11be219425b836d06e64f9422b83df1356122c0868d131fe21ebc3fe44b780c223840cf868e825321940308027033e018c176831127da12dc62e81288d1f1a3c72488809243226c14c48e186ba4fd246fc0112bed11362258437089a288242ec0cb018a256c6cf8d00901f0b5c19285fc8e4f02e42184721812a35122f9c4550e4117a65c09042825328dc4d981291355164e1b98292804f009c0cf86210b264f9446f452980aa571a013c0610be601540cf80270b9e14a4527948d190d14a603080cd0be5009e03080270be601bc0cf8a3b0a52519c02a8a4f0e4e0efc1e088af0c4a336c42e45298be6018451d8055033e293c39383bf0782027405b88af11c214a44078f5f197514a6294855f245248948e285e9240d217604a865b10b923860df8e2725e519761318007169917ce24680608bd30f446584439a126418a094c1b102510a9644089ab204226ca0cfc65d054a067c327806108720c6c46f85f3128e4f942328c1512d910e63c787890c9a193c2f4843911c235544f7465d8cba0a940cf806112422a9400388e08cbb0a940cf80610cba2486066831a8cbb018432e8007004e0a941888ac11b0a2cfa32ec061019a0a9221cc5e929290a960cf8061054a4d246fe42a588da123418d419f90ca10e4152819f0be71eac32e93e4833f10e443282a500c2009c108819f0be61eac6b092f70eae03fa152c86500c2009c21c8211033e0074490806d00de07ac326864f047a251c9f28e9512da1d4c3a88465013a025406580c512b6215403d898712c20a92490c01d0be6358246fc06100ca006a21cc061004e019421c44e9817213a4216443988721eb4326864f10ca4bdc3ab873f01fe281a21cc19f10ca018411e82ed004e07ac1088c2f1476371421c91d911be418c8da909d0bb200dc2dd804d072e096c12a90d68873248421c92411949007600e826b12e92d4e1318dfb09d1067e030819f154a2d4c3c788e18c9a193ca958c1511c12d4e4328061033e2a94a9596110e7236cc04e807b1b3d28ee066806093df28ec18843458422006a0cfc061068a27bc432948304ae1eb4326864f01fe067c97b434580c22ae41a289ef10ca095c59fc06f00aa193432780ff012a256c06580c510aa2cfc003819e967f015459f8c8b1d723dca59fd49f19b604024f7c0651571123602a89f0868b0184161c0cd08d9067e39f874b118a1fc4a4a40d586e63b72030c34500c203541aa8a9d033e095412b809d01fe0b0c7ab89ef0df21bec379830b0c1222e459f89a126162d4ca3b848d12b52d4e00c835d052628d24f7c0d500c227bc161449f8f5a569a161cd2101ab095c06a42a985863c3206ac2a916a60aa45c9806101aa1be424f40d58de61bec37c80ff0b920d142f28813013a42546cf80d5254603843484b93868a03fc15485c90372184c30685e50bc6025404d80cf018e2e641884abb9dde43f41e491028b231eb497b449f99ce570c15f89ea8553095c1a2809d0552018424f88cd0dbd0aa612b82a8893f2b441a88bd485530c5c1a280c7019e026c04a82a9149e03fc030821d1b02087404e80ff17aa0c4454f81db15750aa615486df00c10aa6326864f05521d043a6849f0396087448f42a9862e1934794806117aa03fc327821d2942353403a82a88373084c0dc44b793661a6c1ef434584ae0d1224fcf291a96381c10e830e868b0d1424f8ba10df62e4a24fc34500c2) (ReplayFast.packedGroup 6 0xec2f7414792c2253c48d402b805607540a3935b013a06ec10e8355153a54fc6ac935b06ca0d646a9414783aa02740dd802b043a051c4da94a10b2a49b4690414788f607540dd821d013a195c05f8173055e0c2c466814724da0d6c66182d18942133c65842af83aa05cc10e802b03760d5454e809d2a7e448c2138d5283ab180c168830b03aa505c10e87ab055d0b466b0860303aa0b441b487150f560c2c10e8a17146a251c415483f810a4f3a168c21d00560d540ea860306220b4c16d8369040a1c540428bd1012217f445787ad1aa50756301821d039620fc0ea95d10f56251c1688d72907f08743018363146a448c4a395088fbf25847664603946a087401586032246249c9f28d4d1b8a258450646418b2a1664415460386e228d401581eb047a026c10e8cc322460db449393e51a9a37144b086411e2a180a320d2610742165c26589a90ab518166ba836c8c072acc21c45b397e6113c5f844fb8b6613ea2f7d2bb17e116ce224844b183513ee5fd845517f900ee5f3852d17e100ae01d802b08f70c2c6b0402b843a00ac23d94a11a4100ae23d803b005617446508ca3293a188c27d942b13c513ee01d843c88f7138c015403b805611ec0678657043a00ec16d810b1b0900ee01d800d14f111ee12b802a807720140f485ef007509be16a8d0120020a34137435b80ce3a9c32080310c05051e2ca85d520be2cba022d07d20aa3b2c024883e805708740a384632c520114015830b06b6511c04c83a11a410d6ea0b87af055f57446a1402b808a051c067821d03960c4480f81db1c1a310473f821d2246118cb1480a9005631b2022c0c703aa0c2c06781470f5e087437e86c919224bdcae884631a863864022808f087a031c18580cf0f5e1bf43648c9127ca574436e809d047a08742319629039607ac05f82530c66257c2d985d526f649641b683191d4e56b476f888508f60d6c30282af18be22520cfc253033d051e46780cf018e08740e5814709f6017c9aa899b06e2384c0a3821d067e390a27dc147067e10d43ef95d10616033c063821d09f60dc44eb815f1c7913ee3d584fa8fbf1f7c10e44fb819e389c0498e8b18f9051e06780c7043a026c04a8147192a2a8c28c414784a6027411e80cf018e08740e580bf03aa0c2cae893e5033a051c1b68cb31b42256c02d8ccf028a2e6474f414786c61eacac68d431c3213ec0a341d583aa087263ec1e9100a350c2cf8c7d0339390e21a87dfa2461f7a71ed01f043a42cc70c859f0b421eaca868fe72ab5389e1b4941706e21c546a14cb3813a0db4129855b169a05149d88e0c95532aa46594e2597b609ac6114d61843a448c21e427d8cde09f2400c80104f931b605f80670c051f7e0338d612b5a19bc63646039d4e56b444287df0c064d0a709c6cd2a5515262688d6b0cb6152257ac06715e937ce7208bdf196137a67b482ea9b4f12846584da39e2a019c2fb8bf286fb019c1be46b180ce1ac26c0c065101d35d685583109963019c6584d6f82162d6a6b0ca7518363b4c6104cb3a57632ca6acc067087628326a9c06708763b326a5c6131dae24b42e494191e32264456749b586aa26d26a4c96100ce399a690c0670dbe0b2268dc77b0f061d6a372c76b0dc91eee2cb8e8e8457434c11587ba9a331c543d6875a9a2f2c1c8378b0c9a271fc41e04b0d86a22c32675c5a1117e50fa666c91529012b9e75f90428a2f145c5734cb3960203dc65943338e2a35ca046c08d00ee18bc1994cc5a6be018265dd599195932ceabc902a8ddb1bb41114af5a00a2bd25f4cbe91ce932c69db8c0e994b543411985a71921327e39c8745203931b6636911b20fe0aac7f04a6794ce4b8264ac1cb00be00a219ac2050669321eafd945882e316540b84c7d8e260fe263cc5c908ca4af49c0843298bb03fc4098ee28b2734042c94c15813a05cc80689d70efe1e1c3ac4be39e0e2f8c107918897c745a4783918b22ee16fcae04bbd9e2a51dc45c4bbb97763bc41e88eea97770f5c1e990fe976b3ccc76282ad1dd92e967ff825b1fd10936207824c95732ae418d4ba19c7a0872519c6bf07f201940ce4993a6aa030410e459394664c942c948e799ee239a0facda3132607d2047c4fb011d2c2eb0887790f024ea4261875a8ca71e043bb86528a470bbc63e8b0b0a4631e22dbce851be516d62dd85b70b6a41fa5ccca3b06c613b24cbcb950c762e5a21dc9970876398c60d429b8346340414d495186ea25425c9c23104b12e360b68a7e9717098c40380bd05d52e0620784051f79120600f84811d7104569f68114959b001c5664b55892a4c44089910c969f173c5a741a183420fe22c9c5931a252d4e6548506959b2a3c566415b82b603f25a7cca30d6d2d3681d836c96974d2403d4b3f807e040a4e9c9d304f62eca595ca1703d1198654f919287970f2c59f8ae889db19842768b2b16aa147c5a54803866a200c6754aa98cfe2cc464a8aa8864f001c1934b3f8a5a2ef207cc0f90ec524864909184956b19346a344b7851612da214d1db1e5a4194214920e8ad72ad464f4515832e15aa0fcc59f0a2900260fc800892c3346c4b048b1960a2d4a330ccb311610a6e046829a891f1ddc330413f827e123a59ac62b21a529b60e78a6c871715cc1c54291839a0a42593c5e51c8529e612b8be290ab009442a4a3b819e)))) (q (q (ReplayFast.packedGroup 6 0x1aea23dc77b1cd9111e44e8427a5b2482a1dbc5e511fd0d9655188fa8553150423e89a70b0e1e0442f41fb8bfa0b5c6424167993228042238c8e828f0edc2734047a6d23c0496f4045814e276c236402b8056059c02280470616051c0dd809d02de056432b85cd18ba2cbc305821c828f00fc4b184e30151011e12b9010808b059c01581eb008a084c30586fb074607ec1aa8a9d124e00fc023814703762c8c049953f14da11ea0a3c03f0c1618244b180a929f20aa412c4047807e249c53380bf02da4a7c94e896300f60d740548a031632126c11e825328ee2ef40238147169907ee0158167008a182c37d86f30c1207ec07f83a3007e031c0678aad013a024c0b781591c1a1df432d8b3f098e042c68541fb805603f60b68aac808b03f40228365013a368a07ec167008a0d940dd830b136a1654936404586ca059c01580fd00f601145858045007e4a8c06e94f9124e03bc17684270a1e07ec78a8a9f1d920f0c3d48a9b08731c9458f442780f6038658c92a2808b258c01f80a9047a4a8c07094f900f6249c24d830b03d602fc129821d29423c4c21387230f56253c48d83f512c217a450e8bb51fca011401886951ffa190a213c963007e02a495180dd29f2109a07ec16706ca00ac03d892709825744ac684bb008603f406e850909da53e44b1830b0152109c19c8660884f094c3024421aba256321b2c365037600ac01f80c70a2a024c0b6877d01fe00a4667821c86cb2ab401542618f42098216dc1bf121d08ce2fe82db1a8508ae29b851f1635059e015803f06ca03fc0b38213084e0d5454e822b09c637dc2b58657012605bc07d85ad187508ae0b38427153a0d54015836501fe00fc1158df70ad606ec049816f14da3a24a9f8761046621f40708ca9046a4d045f28d5d0d6108ae015809d02ce00fca7c821306ba01ec11e8427153a07ac9a0831109360bac4a687790f124bcc210416786ca00ac213822b087237dc11f8657037605bc24f8a9d043a54fc891803b02cd10e6271822b884e0d9407f802b007e10e46fb823f0376024c0b78a9d01a615aca9f896514da03ec070822b10fa2d4c3b0823517ca1d841e18c0f183257f461144398056109c1b2803f013a53e411e81eb043a096421c835511f2325c457847b92c2059a21cc07b093600fca7c8355017e06fc1ad92f3121e58a4325877706720a0c54f8597078636341d18c99101a2f8a213c36501fe00ac01f80c7019e2ab428a81a3012638ba1f2c4fb0b662f9a1b2c02b02da2ab41b240478bd22ed45238dd7008e3fa21b2c16d1bee094c12b823d2546036c06e807b09360d7494f81eb06220d941f2821308f60bac4a6878926421304210d477177a37144b0843887cb05b494f92a301ba37dc129825701c2087403d8365067e146478f85f7185e30d458f8a9b1eda332a1b5cbbb1dda44241ea90fa86cb06fc979890f0eee4e4a16ecaf501e20df2154c6fb01fe23e45088a450c5e0a0a137c0b7107d09863d28c2083f741bc0d4855a805700ac46741c580ce420460d403b80ce10ea015c02b04de0aa416e803b0c12182c18586f30df607ec1aa8a9d038a06ec1b2953f20da1f7a0e2c02b04de0b7401d86090c161bcc0e241fba682031c06781c502e607ec63c8741212907ee268958d1b9e54b43898e4104c1071697681fa807700ac13782a926820cfc176836b06aa2a7401d81bb2a7e2c9c45c8d48807709bc0158213174209bc1b4802b06d60d5418881c505ba0aa49a0833f2c3a0b5c1f28235084200ec577442189f62acc65843e59ade13421b5c311005609bc0e2858b04260aa40638ba106d60264049880718290dae10980cf018e0c44a0b836916a2253410281e128ee020c51942dd84de00ac109836b06e2026404982dd0616162c35f880713ae386c33842dd84de0dc40dd802b26825774268836b02720aa419f82ed0622182437d82dd153a366ca9f96071172258451a8e5b19750b761b8836b0272383451a810b05b90aa69a081bf05520f949e487ad19ae031c0858df287cb0dacaee83710272109ca228099012638342c58e2e855339ccaee84d084df12840158253013a0cfc176826f0b260c2c37986fb08420d8c2f7855f055228d49578bdf0cfe3f0c517911125763aea154c5ef0abe033c51a90c1255e1a341f28bdf19a213b4a748de50552570a2f7c4d1099a4abc5a644218056164c37d86f30616182c304826f0942095c04e833f05da0db42108a9d146a073c9578c4f0526373c5ef84e50032143c5de92bb1959108606784211469164e015858b04de084c129809501360c44403859306c6386c3d885ef06aa360419e45ef8056084c12980950136162c18888070b26386c46b8965019e2d4451a4593812a026c015858b0622201c48a826f0b2617bc51a82d711a60a64272801928ee180e0328dc48bdf25846124593818e033c7b48a3484df00ac0df835b04de0c2c37d8927018e164c51a426f894200ac109835b296a162c0df825714ce027404a809b03d602fc18888070bde0db49e487ad24b2335c0638e0d147639041378ceb00322f7c1df87c08bdf0d6c0df80950136201c12982131c36235c4ad89652b262d444a6899289434d04015447b84a60274188836d1c360cf446b81cf12b50d6e0df80b708c6034a157c77725e5075620391b082fb05f464e403b85da) (q (ReplayFast.packedGroup 6 0x9c3b0877f06ce05bc4e1477f8efe0274178477f804e01dc1b380ff0efe154caea93a90d5638fc8d28f05013e025c07c8f232bce00a23efc09d15151dfe03a8a27157e1dfc3b7838f2b2d1f0681792268eff01dc1b3916d0562411a39ac4e501fe2732223c09d08d9009e04e8735088e01dc03a802703051df604e848a8e6b006c223c07500ee009c11184468ce31eac7fa8d90888f4d2404e846d091601dc03a8027228e3c541434077aa0e51741b3844680eb0d9c03a8077088f1d840b788ce859b03fc3d586090c16416a0c7cb690621055e99395ce80ef172c03a867106ce03fc03b87ab0c121aac3a088130ebe4b5c0b782591b3e406203bc09d00ee154c6664077a692122c23693410b96183403a867103d608f403b82170bca22e4223407780ea4d24245846d2682172c30685e50bce178c782807706ce01d42e5860d0bc6179c78286bf04b2237c14192a7280d01de45c8a91162a055a03ac67106ce03fc9a4864f0c9a1cd43a887450e720274236848b2a0e01843a08ded2976311c2f1807500ee063c1b9806b1c0a05d4a768def059a115a3a0c6a30d311cd604e8367269211b4245950700c227ba34ac9e7258d1a463bc89948ce30274384465f8e8e1cec6008f3889232f2424845d98e2a426a2e2c59f0b2e4f1453444799f7e2e047d584071f45104e7bc84051ee90f8e2b3856519d10ec61888977062d0e7643a839c8483086c00d40d78f121e3c2e2824108f502b606b802d0bb2430c42c865f11120ec423c83e3015a104a235d43b08d5181630295f08cb700ac85a821c8c87196c0158735062d18162e785c90c0a190c32dc37528ce0c42321c0cd0c0a173c2e4802b062e0c343678f368c0b173c2e487030c0918be0a281e12762068a302c06716be0eaa2fec58109a10cc61988c9083cf16642ca81e7281517ce11181768bdf4abca2793f68bd3359c4a645d7954e37a22d9c13125b516b60e9806b03963d3208ecb290239162e0b790168ac313d472045238c4a2262274c06d00350b4600d80d2855f05bc556426f818e14547064025a6923fe2009c013004a040a0fcc2fb14ad008600d806f04de182c9308020833f067c1358d831555067e61382f514f50086066819f2b06006c13782af042a01bc10b82d109d21bbc2918d9f03f203fc4808cc70f261cf41b88257004107e600d8217042a0abc13782d109d21bbc2918d9f0dea032c062819f0c161824036806f03f23b1c2b086a3134625ac6e990190b161d546ee89610f1a53fa2c5c259021515866cf8f9a83f3006c10b8215055e09bc16884e90dde148c6cf86f501960314304806d03021aac0fc8a8f0ac2543c1b6895b0e3a36822b0c0c5003609bc10a84e90d4a1aac10b82af05a21bbc2918d9f0196067cac18a6b04b208d47b48be505922a1c1c045238196031400d806d00de258c951807b19723d7c4c780250d56130c3c3858b212e35047108e011c2a212c2f9852289d30b440cf801b055e085c4b084e9019603144e8929f197236dc73b82ad1bdd13a64b089ee85a3067c00d82af042e258427489ef013a024c2b0817305a2164e033890a85a3031404e80930196006c03686bb10aa0b42274c26f0dde067c157801b042a085c062809d0126006c037898f12c2032c7e4923f0ac2239a0cfc01b04de182c304806d00de02dc06584e90dde164c00f802510aa3ae40958431033e0a4604e810a833f009405b8e8f0d021a8c2d38025118e07f4148819f04b1164e00d806d0b261aec4ad810b0101164e07f929d0036073c15782172192239a010c021015223dc11e8a928b17367c0b6946489d309bc00d821728e2006c10b826f0c1213a42c9806f00da032c2c580290b56182c71c8c051b8a22bc0958aa50e021eac2d6892b0a024b022d6c0ff0b5e16ac0e684e503260cf42d681732a9e267a2d6c36d01fd164e0e786bb0b1738e404044e9803602dc03680cb003e2154137806f0c1600942748dc513f604aa274c789130e2dfa1c5ccb106fa03cc57a426f819a09bcaaa858b0d7e0abc00d8215042e07ac1c585c91bda52ec32885d70bc617946e2896109d2164c6c38ace8b2737144b0801b00da01bc00392c7018a032c4ad8aa30efa397c26494fe89d308f48459129204a44d402680370b8e0e5c12d8255215d0e2e137823d2aaa006c10a8217071613a4ac18a9289d30e2c00d8217016e0eac686438b84de162c00d8215042e006c03680c50196256c8038a9084df033435f8c37055e0e2c3cd896104de08d21c5c6b10d7e006c10b9555186e033441e80cb018a0abc2c5801b042a01b40378217038a0df453b95cb200e2f64274838a855f03341574509800e4062157c927055e006caaa8095010e085c35f8c3700ce2d7c50c86b0855f006c15786bb124e162a157c01b055e01bc1a380a889f746ec8d78407236d12862078b6e855f16b406281bf279213ec2508259013a0db41578da089f7009406281bf003601b4a8385c910aa142404e84fb0c9a1eb416d849f12e21cfc03d8cf31a022bc462389910d2113ee27d88e88a1356f432b44a1837e006c10b81cd0942031400f806d00de164c2cf85a10c1237543be8d010a124aac11d825320de4cfc3ea45938b2616b63bf92f28b27006c06281bf039a12842848253042e1df4493860d0b961f52284d50d09f7249c35f44a1810a) (ReplayFast.packedGroup 6 0x1c36696150e02008401549d7819a088a4dcc0070f5e25bc6148f8d16f126d61858bf49353221453d81b118861e9c00e806717960bf44d483791036220c5168827037e027457e8725135b143cb0049a986a2269e04e8afc933f001c5788a170441199620b86648feb001c030866c8f27001c2e5875112e2202431187931f05128625091f9080648420adc09102b500263fa87eb0011266e2548fd88af30f242bc42b3a1be10642a18464846f001c11b429d85620a741598f4a88031004397499586c634624c9c6f9120925a64bc9040859322e416446e58dca50324afcf1500392556789801c928f088c10e8d4d04091d7636f801c8cb31cec3a38a1685871eac161860b0de60b343048c5d2682018400393810cb10b0e3d59615003a251c3ae854d058625a4aa286c7292a01842e64947803a1eac3ae854d1cd6190c236475d8f5657443ae492b800e36ca2bdc6850af507de02485dd03ee532a47fcb25172d23c6478919091d72dc46f384ab24510f5e67f8ee119fe0f5c47f486587a62242372cf311dc909161229068890f2b0417544018eca1b920d7c16f090e06ba082d1fd080a471c8fe8401020a4822260c0a312f2029a082c8650082001c4758fd509820412475c86529264e2a432d1fd080e489242ac5530a9627f2412c1930316066c68082d526160a4a3c3c0cd113104160b7848702091dfe4fd94268e630334385c51527e907ce260807a832f065c0f94645800e35120e4c0ff0efd010e02181c8855f001c1574515800e14522d9c5bf0c89147628e85b286e70dcc6d044a188161282240c011090108ae3d6822a8dab0334412422f8616006a0a3c6d5028d05060a0822e891f1e1c247468b84ae4a4a138d51b04e119768598222895b0cfc345437586ea12b205ec375017902ee4b680ba8cb7172c7634503803e2152277c0211a7111be0f58a12887300fc47540138026428a20ac8cd0445075ea5481d681130734044420b86e639620f9c1890a05074e0038aac838703fc82d41838b96082a098c1830445049e1858a2881bb1aacac6406b837e1504b00401d90ca007461c806b1686037403382c9185e14dc04e8afa81bb049ca098815111a205c45e8353060e05e2035c06b10ca019c164809d15f60074a828725024d01ae287886500ce0b2404e8afb185e14b42c88c34803b2194093801d00d61eac06e8c3511b64d2461794e915f614cc07981312a2601ec1a882fd03864bdc3aa85430e763e447c28f9d1b1636cc202898d2b0a3e4a0e1c7530ea23e62098c86500d6037461a88db0f56007403382c90262193c326935f13220184380413190ca01ac06e8c3526922bec61788db29d214cc0df87ab024e01ec0f9822b197e04c40e181d30fa61d9443684ef08de4dec5ef422b8e2627b20f9c7a704d6074c0988cd71865074e0d8835105fa584c97a40dd90ca019c164809d15f603742968c2e81bb35c4093406b80d630d45a1879d024e019c1648c2f0a563c5c227877d087101ae5a183530e16219403382c90cb600846178b6d0c121ebc0df8b43024e06c403586930b0e57342878219013a026c04a80c7144204b4a09881b102a1f64446815303a61052035c70b10ca196c0108c2f16da182c30487af037e0864432812705fa2d0c00e806705922db404e809b012a23bc12b825306da01ac38c81e1025a037411581f31b76074e31d8b1e80d7074c035865d05c20a2c8d280288e17219432d802116da1c2c451465b9256196c385c8651686049ca098815111a0d4c3d781bf0f3a1a4c37885870f8a143c61784150e62030c31d870b197e31fc2a092b307321fec335465b90ca2db449581bf0cb60334ae6492b90ca2db4111806d04361ebc38287951c5108de6558236921f0084120490b80560c32480c35306a22ba22efc96d115d0bce2ef82f291ff3acc1e88eaa91f71e9c3ce8d0291ef525c27985a70116125caa88aa291cf0b4c64b4045819a0112180d2bf11c500f601e83008c6f00dc2dd8067040653849cc863691af07ac00d48c7882e319a452c8a50a6e14ac58e48a596423322451c007005522762e494bb0c1a420c527489993e237f402780511ad5015e0e9806b160a015c02d8d6a912b4954611488982de1d82442d4b104f626e243ac0871dd121a637c831087670ecc11d485f80423a7485a82408f1f4d2474d44d581362da2215c78f0ef61e2426a415b88562cd421640dd81ba056a425c02b062d09ce0158222815f02bc1838273281120fe07f8d0105320cc4677938e86632abc198480da5d22d5a3bfccef26151bfe18d956d1e290e8e26383a3099519ce2578cbc8cdb173caeb91a11b66388a180c05500e508262dd8209252e0f3c180461b8d9e1bfa2c6c0670ce62fca28ac35d009e003428a816311a9111e30d861921a90dfe93f9510838f009c3bf880d088e01d48aa80772256455c0038367013e025c2c6883d081e10148a9913f0a961d1c0b0816b02de3304909808b2ade0fd41fc84171802382c7b48f8b22a221a48588617226e43a433e81c706fd163603b877f2256009c8ab807522aa08f4391866f0b1a228c45288290fd253dc77d801b03d62524813444780ee44ac8ab85bf00ea45541d5836701fe08f43918c1d013e025c223883f107a451c24d83d10cda26b2223d349088d20fe9e286b712aa1a0c75c480d86ce))) (q (ReplayFast.packedGroup 6 0x158c6088e53182d055eaf88539019e3a5c32b856302ae49640e24157818e033c2b4868b02ae118c0338c0282af158c0ab468b89ae12bc6cc4539aa0e24bc49f8e970a7212a425184af1276249472689428a73189c49b83eb108621dc74b86570e4614e449d868b119323d415f89348a7315942b184030a711e3e2b285630f1d20261e383ac8fbf1794010846d19be37b410b8aa5289501262b4856700920f241d74637880a58fa1dac66f0c6d07b62b4856703da0ed2126c16b02c21fe43ef41d5849a07548e447c18f8247122acd5c5209d08a6010950700c2086412b8095013a026c44b82290c4e52842f38ded01fe17244048aa303d2523402d855906aa067453e87af04162a7a2acd5071422143645c801c8453179c6f680ff00c21724464880703b61b3c4b585b1134208a40148b371cde189425b88d301ce3d0c3d7850d0ab1202671c86211346202253ed11f0042339c5424a2d850a25dc4ad49b9820a48524d6cd092742349a43dc0710779211e03488808f3f1a6c0788fd88e6701c4a54406980d23b422b8c50f0b21100617e82ef1511055e0338c0c8267228c10c406980d2055c62a81bf026632c462b87a714fa0bf461e840115fe01ec0788f970bf253941b18c2b135a15c22fcc5370e491006034815718aa04cc62b8a7d03620bf4a5f8c3d102a22343d7934918b61ccc86e8c5282af32c453e8c5705fa30f422788b3080104ce6588351080101a60ab8c5918ae30c42fd813300d2482462b8c310bf629f41838465196201a48aa85f9198a48aa2fccc3d1962315c3d38a7d0c76539404e859115fe143c392415798b2315c61885fb14fa04cc18380692412118c62a81570d26033413941339862315c2258c3c80d3315c3d38a7d05fa01a44fb8cb100ea2bfa034c02100d204cc451406994fa316ca09881b1106008462b87a700d230c45168c5506b626e4628810f00ce4c3c5e78401813a2bfa034ca7d18b6504c40a888d102e22f41a982fd0bea315c3d38c59219601a420045a38f3250e226bc03f1fa1097e5b28d2e815b1c546ab40698c7630f2016c1b3021e1b0c3cf88a927864df443f887b009222f4423810f0d8606cc9e184d70f3e509412f85a326fa19ec2fc802d015a01a2581cb751b822efa57ec5c12536074257dc1dd03b6204c1194af1843205da565c76115961d62346ce030d1a33f47ec468d855a31320d7c2d30d19001e00381ae91ef001c47b4787800e1e1a485c007121520960038824907f001c41f4aef800e3ad2139c00704e52036003880c9097001c4254899800e226244ec0071139162e003858a8d1f001c34747df800e1f7a567c0071955158600385608cbf001c32f466d800e19b2137c00704dd175e00385d68c5f001c31740fd800e03f20fdc00703f52b1e0038d128663001c1984ac1800e2d421b2c00706c908ce0038232956b001c6a54aaf800e41d2556c007193d1bb600386ec8a93001c2a44975800e25d2407c007101d2aae0038b8a8537001c14d4aa3800e2ad221cc00708710576003815c9537001c7bb41a5800e0692549c0071af51976003865c951f001c7504329800e0ca2545c00720992a1e0038d6a8113001c044465b800e196a53dc0071ed1060e003818294f3001c7d94a6b800e391a533c0071a01194e003865294af001c7a04a45800e403251dc0071ba528ce0038b02945f001c65b4a29800e3902513c0071d39231600388c4943b001c5ad4917800e245a50cc00714751ace00386b29427001c70f4a11800e3832125c007049528360038cd29417001c6a34a03800e3622500c007199d15ae003856a93db001c65c456f800e15ba29fc0070a7d01c600380708fe3001c3f849e7800e32124f1c007158d26d60038c6e9353001c62349a7800e31024cdc007187d255e0038bf691f3001c57848d5800e2aba411c00715451fe600388d48f0b001c4ab46d3800e1e120d1c007034515eea00847d2a3104e611180070af6172c0e686b520321bd4304869918021a14a8682832b1623e412981a90312064c09c82191b8607a400685590f8a208a2acc5110ab22c1c8c9457b82ee094c35a86f50af601ec5bc86810d0a1b4c7348a5f03de24041c0457b800e172c12986b520320a0c2bd8b788a231444a1987f91a5214bc692497b8956266a09fc01f278a1adc09f83fa91f70ae47ec488597d62fb4a9a8bee904f116c822480b842a22e23d9c27916f51ac678a95bb11711806a3e86008c7b191400d461586ce57522b9c30716b10c7e382860b1a69097622c843f141506160c28c452aca0c1c3d188850d6227dc4d3826b013a2cb20c2c6b1110a027444289a904d62aac2b98ced021e159c0c281b105fa1ac459680f106a2185441388db00f63e5c987953d06c61d943e58c83101604bc3d9825d063d185608787a9261d15ce0c28885135209ac55581b10d6218f40158ce501ea0274596807b06a20f6c7cb882706c606fc4ae89b51906335c639861519e900ae3d586ab0055061644289a904d62aac35888fb1a06504c40d8883109a15cc6768185104e25ec59689db8a5e35c24bdc82715561ac43be959a830b25ec493895d086a33649b883a701cb0614b0380e50232256a2b9c9a904d622145558d032826205c3e788fb03620bf4358810f0ae6209c092930f01ea2cb4a238ce48ae715cc04e8cfa8057) (q (ReplayFast.packedGroup 6 0x1b405b8093013206ec35d878510462174080808e81b301b405b8093013206ec07f864512fa1e14430885d0a96023e960891b0b3e525201dd349013a00ea02cd15f20520ab4875404996e223ac4bd8fd2800f07543e040058b963b9c2d8400382ae0364748808f1d0e248c00280070006012402c849b098612d46cc8207006a105c29c8e6080b3023c74380031246001400380490dea0164737873b01b23a442b1817b040e07b431f846d013a157a103c005000e179469b80c083db05ec0478e870006001c37a80591cde1cec37780d91d22248c00285e50b96159420b84631cc2098c202871707c633e42ae848502e61cd20bdc08f1d0e000c00386f500b239bc39d80d91d22248c00285690aca155423984f50b021014514841f19a90166491808f1d0e001400380032b8e107402c846501824adc2c08683096a28343c640d9811e3a1c00387930005023e002892301b20612003c923011e07b4001815702f63a347048db9056e36640038e7907aa12747f2417b9b72023c7048003056e0a7c1588d991bea387401f84bd04490366201840f1cc2231c748408f82ae248c0f680031d1a36e40478e7902f6366406c849d000d03661ea8fe4811f000c06c808f1b3103661ea8003040e126c2558e8708e603643c88e90840f229c41082ab0fd637d49578cc305964ff46e841ed82ae081c6bc8005124600e406695e9042237446dc81ed24fa252a002c0051c9d081e70482071af108960b69514840f055c74685b9124636e40668037040e07b442287e903a20adc11e82b11b320dfc70e41ed9246001472788751cc20fac31b81ec82af000c71b85d302ad07de51894a082f71294b1e88a682af49b471b40d998924a1431b40498b9657aa002c0051cf2248c00186830092055c06c83a70dbe11840fb822502f6143c45a847306ca3a420bdc15708c21a2c02480d9074e1b7c0bd90c310420e742dc839b095e36621cec0491d1908960ab84610d16012406c83a70dbe05ec861882109360e6c2dc8e8c83ef023c001415782ae00e400280031cf251d46cc415788c201240028e7912463a341e3880902ae20c424d84ab108211cc1b283eb03db3a4436a8de2811f00fca3a404980060124341808f0293052412b80ff12d600c42cf85e3149e0f9c39c8d56806325ac2e58ded006216c20a4c5cb270217343298e6f1bd9023e0478e908093023c0028e83000a036471981491aee01244188841106e1efc00186271bbe07dc1f58dcd075a39720a4c005124a000c2e586d5134a377c6da81ed1b99023e0028e7912460e74010808f1bfa0084001814911be1f0a0a4c02124fe008413180390006172c1d395691b7a338403a86cd0ced023e1ce84450042000c25a83b7000612d424d8263007203642b285631b9638ec1128833106221dc420808f208255a40a484670a7614f4203872b1c56384420d8a4502d2057c41189cd100e358a1cec0d9124611d471b85bf073a126c1d78005000613cc345839b1042430c0248d77096a35f2279c003098612f473e447588c235e41d783650b7e012486188211122103c0028e7908e73a1c47b8e6088c3036471b43af81b238dc1e48d7886cb15a42b385bf080a18dc2309265075e2084af240d98006174c002839f097239e2002c00328ba38dc0018005094a12744918d99000f001c7434005800a20848618364800b15942b384f32c76036423a8473000a163c1cd83c9124636646bc8df5007e49ec28a8a6c89e7216c4178365809208944048d791ba21114746408b89e6022c1b244af89563a1a251ccd70d690766154877903b10f9e2e787450ca10eb62f381cb170e37b4312874111d107663bb857a82f70eb42518d7e81b319f406c81d882af0f1c0ab95288063188c737400387ce248c39880310936000c6bc4031a6f600c2001c17b00623a5c2b28567097639e433d80031282393a0bdc03126823a32001c0311246000c74b890d1222577c24d8e611d0e05ec74844a38ad2159cb1b417b880e21ca018ce3700623a5c725817b00623a1a0bdcdb900063a5c01b8e910b8605ea1dbce87073b103c0c2417b881e0e74b234031806238da047c087010a05ea018c9231d2e15446bc8031011e366425783b71b7e19cc73c882109e6430c96a8049082e393a1dbc3c907aa393c1db8e8c811f35e401880031d22248c74b876907920f547278e8d0bca393473c84a30a72398443c8417019e023a3b4ce971b7e393473c468b806200d46af408f811e14fa1dbc417076e023c232858100e115463c38922895f000c74b8e911b32398401a84af0a7318dc94290a0890b15942a88bf8844b15a42b389f882f7376c1f58e2a82af4a541d6400382ae095c001856702f6541c03089ef2a0e01842368709146e04c411282190bce37b4133c7af185108963ef89f11bfa046403a9607090905ee2b18267019a14e4139892902ae099c066853904e6061404e82570c4e15a42b2817b0ed2118ca8380611e5e2e8c56d94b7029a2e141128ba88a73099c0ab85690aca158c29c868b1a2a09e41148ba28d17158c0ab82670a72095c232814d04523c6229cc0cd06b608a4494426782ae095c4648e9682af055caf892bd293e319c32b856304ce31c40e2426780ce0334231827304ce306a0abd5f10cae541c0ab80670f1e14e472b8a3f1b1d14e646d85650ace) (ReplayFast.packedGroup 6 0xa64008803b0336284a0c3c19b046e167c52b9123062e1834088417581e2427a080c10117d105ae1858176827f073c4b680b7066104061798920811f0b5c170821881131a1439e87530e921d5404480dd0d52023c594818725ee073c4b6839f02160d8c4698b3b027e2d9c0b5408f81121aa401d87550e7a1d4c06e86850e9220d47f39487052e4abc2f7896706c60c840088019158e0e940c3823515ea28fc442932f00422baa044c685011e0a5c00c948706c61d2439e891706222cac044408f82ea04ec16b82e1033a172c0448685117e1d54047819d0d5e125408085cb02ea04ec36b82e105ae1af43a4873d067e1a4c11e836706c60a6400c8ac7036a237c1d5821f1c7d06d697b81b4833b05d409d82e105ae1a140ce891701120d8c8118298836b02fc120955f043e3cbc74f8e3f139e145c3078b030bf637fa0cec1750d0a1adc09d82e105ae067448b8088833b0d8ca768c4e82eb1d24342873d00ca06743c482990032038c0ba8852811f1d543a487530e7a1a140e786d924e64fb409d80eb11a61fc404785c5092e108c9a8408fa4e6234c1b186850e921cf49f687f10db204ec0e789050ea6023c66e88bf0d5e25b4ab685ed128e0c5a09fc7550e921a1414c8b3b027d06761b1810a830f00ec0c38363014d063e1858218830f1a1401d8a8282f7172c47c861082eb285c0f2413f803e0fec6888597027d05ae4b094fe81b3086c06c82228007000c0c3413b8e921cf46ab40d980a62caa01dc03b01b104de111821d12560b62047c8552be6234a044c2410c71015e7378e708077071c01d870900ee01841b38259011e022439d87470a1e0bb4349803b2692015c09b80651aae1ff44d986bd0dce230c4419330826f295c28d405780ee01841b389790076098c04f808902c205ac03a8057043a1fe40148259011e1cec2a985950b3e168411d940705163f9ca01824d131a24aa09ac4110309015e044816b02c2023c39d874700ea00ec32c805703ca3554119865d00c9022603b806106ce023c04482590276448c09b940701f204d209dc07700c2023c1b38259012e04ea09bc1850622239c0ea408986ce01dc030809700ea0bb4047803b26921c243fe89ab04b2087409d8063030a26cc3d180890d5e22041ff8525026d022601d807700c201d41b39349036a26ac384821d00c60bb40478693012e096409d89b30f460fa451b809f04c60c4440393a902f605d435b8195031a4fb49d6808882f71a14351818e82eb01dc030807506ce00ec4d59349036a4ea4176808f0d26098c4bc8259043a018c0c2813b062226cc35b88070bae1e8c1f48163146e4d2ca4881d482771eac52b85d9047504d69e28282811f023c06c40d794da3c8a047c1c7011e0d9c06c408f919e035c04740d9807657c206bc03b01ae01dcaf840d780760184af8403b8076031c04980cd013a06ec09d81750d56035c0b681591f9a03fc744843914020ec457840d7827605d435386ab01ae036401d80c7012602640dd8b4514f605ec1888317033a068c522813501fe4ea474481db16d1067609d81750d5605ec18b831101b200ec0668b47122e407a0bdc03b027605d435786ab013a05dc06695f5044505d606b813b01b200ec06381bb0ec2023c52281752a5a031c06688a31216212c16a8df90f561c4c68241758076031c06b80d90ec229140af80930132033404e81bb02ea16bc40386ed02ed05d604e81770126035c04c803b018e06ec047813b019a09cc9f593410a91035e09d80d90076027465180d72a0e13440498099019a05b413780ff100e242c4f240d78076031c0dd809d194604ec06c8093013203349a48753145e148c35586af01fe035c9d68f111d1249b40ba826f0872385c1d885f282eb06ec9d6809d145e05d436c951e82eb148c5178ca30b9a1b6c26484db033904ee06c803b018e033404e81bb2692135c09d935f194605d43a98a2f0ca62d3c2e780ff0de207b20bac049196104ee09d803b0126026406380d90ec2291404e81bb09ae164c40382c512ea28d209dc09d0b2603640dd82c50076031c0498099019a027409d88070346291409a899901ae4ea4a6f8b691e4632540ef85ad076104ee04c938901b206ec01d80c709ae05ec3d581750276057c2cd8207830a075623c9049057a16a20bac6a30d5200ec06381bb01b2027426b80cd269205d439e81d503db11944b68e6f0be505ee04c9389278a05c41888a91030a3bdc96092c724a226dc1d588e281b300ec06380930132033404e81bb02e605bc54380ff100e03640bd8fc91d85075637c830d1256089c10e417b92161a441278a911385036631387511946116c21e408f82da222201dc03b0132027404780c5016a036493194a900ce0b2206cc03b016a023c04e80d9077e17c40bb8111818a087206cc03b018a02744aa945d04e605da01dc03b013a4d240e2403b83760b44069806d011e024c04c803b013a03643c283bd12fa1914010811110c2154c1d0815786360072088c1bb05a2034c049803b013a023c06c806d01321e14005833f00ce2c5c08840d9a69216ac2ce80ff258e19540b98f110f3624e4498893d287a24ca047c09d007606ec9a480b705a2034c031802101b2023c52285ab0b3a52cc084865505da1e6c47986e1127900ee0dd9349007602dc16880d32192023e06c815f02e6))))) (q (q (q (ReplayFast.packedGroup 6 0xed44a491370fca58c43de85b3227d01160ff8efb00620134022430583fe3bec487804d2be100c60ff8efb006245548a3804d07560c142c6404d830a07fc77d83ab28da44ac81381ff1df60e448ab825701fe013401080cd00360314065806d012a256c8aa84030c8a140c2388fe4872307fc77d8635107a0334026430588060eda179c28f003901360ff8efb07560074a36804d091a0a3a026c3ab03fe3bec00e946d22560614182915707260e44201823d134a0bcc8469137009a17744c49027072e189c3da4403a28e00c494543b7a8da44aa182c38d03fe3bec31a840f107a1e1c8a9403183fe3bec0189555225500c60ff8efb060a455c8a3802104c60edc89b85e50256122c6f686cd113e00c4a2543b7878a0072182c305228d07fe0c283ab00c6100c8aa8419076e3204813912b22ae1b448a38405227e07fc89b85e52c62086430841ffa04e106489583b722ae1b448a385c700c607fc0338579017e104a1dbc40322aa0edc1ffc149122a1a8c44d43b7880645542049147083244ac031841b07fe0f2410c91370bce225ca31805f294237b41db8df9049e195a20dd159083244ac033902700c607fc4a487e71052291c33984a92c323e2c7269152881310648958067204e018c0ff89490fce20a42e3843507a6219452384091936454c3128971292e13fa20cc40326824552209c40322aa1014207913f22a6021cab7887909f23e2c737927088070eac00e83d524da44aa1ffcefb08060ffc8954403875649b21ffc3ab07920f5489b95bb22a90fce1f9826b15790fce03485ea80631a0c01843e98bce07a202dc9c526a9010e1f482150c8e062c0c9804305be1bb2021c3f30c8e016c87283e9042a191c06d804307f73bd400e405b80b6179ca3b960914090fce323928087d7271c13d842487d3016c9b043e7820a3f7a1f1c0371ad100d601a80332b710f1e00487e083b315040ec43bf9db61dd21dec1b30f4215fc43f886b28a21f3c361935d079e56d21ddc7ab129d0ede236944b0f5e1b3c59543afa6ce112c21b8d0f1a3a2adc7878d1e875b26e40c243a5820a48c2160c2c11ec10e760338a768227044c4ad439b8076195a1ccc7ad0ea2160a1bfc5c904450d9e1c58fd286cb010405380a32a0e25e2198d35504310cb62f689768407080c2dd860082331394270811929510c869f69273141a27f4324430588160612179c5e50fbe14a46f68e6f0d020522170d2351b850b6622a88a885a30b440808ea885a33af4aa58ea4859703d407b8a428593574c54842c5860a0c1c532429ba40648342538fc085231cec3a38d56849b06ec9d680ff1d1108de75793131e69087e0c990c10536526209cc1390ef61e24010821f11461c04032421f821602740e980c7019e04e430983f31c72233c51a8a7b158232420bdc40104d632d209cc2070272199c232413980421e0c3bd817b120a2f5c2e582070bc206044d185b10d0604e410f946e844b01ec0dd84d682730a442f080210f061dec0bd890517ae172c2d88683040e264cab785051346060409c8511044a4bec3304225920a00843c1877b02f62f5c2f089a3044a55bc1b8822901690896103802116ba267411b899317ae26742328667044908de010899d16ba1dec3c4824c840f00840df8207046d093e1148b86846f08dc231877b0f12008464394b5049b228c3804237821606fc23185e10f061dec010899302f624142c38237049a130c9f580c7145a3f2400e932f15760aacae1424d8042042c48289930f061dec0bd93eb0bc2118c0df8587046e031c516858b013a19ac992862b073200743aa8827265e339c588826b196a2be211bc77b077e0eec95b8019096a28344fa420796ba267410386f9114508962f0877b0f122d7418f92d6843f10642324207ac022d2471c4017802e40f209fcb0500a204fa0fdc4c7133612620f6c5a90309077e7598eab1fca3a920dac7810d9a2b1a0cdc4310336139a0cec4131f01001e960800682d7192c12c80a4805f00bc9de413f809e2912080c2b711f5039e25084fa816b001c0c240b386a22b52008c1cf0022172c354831122460c5c0c382d705aa01b4037811101962542008c0110312062c5088089016602d434287150532007c9cb8067052a53b400881bf031a00ec176825902d6039c686810081cf032c0c340b58022032c008818d0076039c6318089016a1eac0c39123062202cc0df818b05da1afc686860d0bca43640338101039e25e412c809b096e08ea05ac0b300220624044875f036a067409f833b04b202d20dac0cb00210676073949312bd061e89190ac827f1a140e786f91526520447c8311011e414c3158d5681cf00440c4818b142102d608581fa816700440c5818901121a140e787450e72189c22d833b05a653b40fd896b142229bc3a881bf0076032c05a4011811200ec34281cf00221d443a287390c4e04fc54d882505ae0b4c4708acd1aae562c53780b303460ceca768a110b12031405ac21d062e1aaca8386b114e102ce1698627039e06540738a7b0166564c4ad86548167364c00d401181121a140088a7b1f920b540d1832d04b200ec53392a315ea0b7484f4011a8ba022401d81cf016a02cc05b8011018e031404d895b04b2192ca7c818706220b5c1458679272e355c3a38206830f1be44af40118d0a065404481872616) (ReplayFast.packedGroup 6 0x3dec88490852216429401983c70af90e0e1298c9687030e0c60584d309d63994a4a41359bfa04d400d8039004201b406683811ee6322c1c99507074249b41d685950b3a55b4240895b0052019c21783e4872704d40668021030a0e5c055839307590e0609a838100390e5e4bf912e8727041490083fd239d0e060668a4d004200e41c0950707420eb44b093c9124e12cc1d7818487030334010831a826b17d41c0801d1bfa033418d801b1bfa033409a88af0016515c03680c5019a322c7b980cb007202544ad88231d7104d600d8dfd0bea0e0400e80cd01960e4c08584e3072e0f4409a43978072032c03680c5012a261c4f68a52872701b47f6821b1ee658a44578737100902ae27180aa8717256c00543818702002c0534381803637f4065809528ba49b42ce8645060a28d21b3c2b71fc50d7e4a281e107f10d1e5188022867b0ffca25433b92b2570a19bd4a10eb90cd6384822307d20862184c6cf0c163be217fc0671c490b7610988a30df2187c1889003002250fa165c231066d0ad660281ff260106069f286670cd206020ffc6090cb501660ff8058855f103421342a98e064c04a8984650dbe25bc3d7895684bb1b3c4c741918d4a25b4737416782ce097466c8441142902860c8806701420aa460d83e51d46573a154c1910bf62822050c0a10552064434d806716be06c41a98dc114121dac36185fb0ee6304c0ec8c190a3e06120c8c0a100ce562461040a181420644a2382a99962061434f80f5071e14c42588bff10cd06460e2806705fa0d4c1f2959881432bd405089db038902860338af501e20d7c39187af06e23e5c03d80a103224bcc15792f6832303c41af82fd2af61e7440d87d912262784154819113bd02864b180bf01410a2e548804484c3265c5c4422f8c761e6434d82610e5a19d43b5822e84c31a6c3b8876d115a3b02117c8ab0e5d072609793f0829b10d49b2843a8237245499f4109885a376421840eb9f2e0e0415b82a12015034634280890d71032602280c90eae03fc3a5875115220344326864f0ad9034605795f0819301143a880c90b92193c30d8d5a819302bc064864d2be103263ab80ff0e7e1d2c70387510192364403240c99c722272057c73f0e961d440578703008a032471c8b290e021b242fa86270eae116c542824300761d5c3a886351f621534aaf8a8d08aa1e94184866300ce2bd41be92e3178902be022803b0eae1d2c3a880d1166e02bc2a6814d0f8a4d7c548807b157e1b645578bde815f034431286bf0e962cdc31085a70b2e167c06480450eae1d441ce86d9015e0ddca4a93550c7102be07f85df12c202bc15a920c81a3032402287570ea2034430293c92b2e1dbc17f844913dd034632a80c9808a1d5c07f874b0ea21934327856d019230240328a5e8193378454840afa30a02bc21d406f85962a5a005c0670016032405583e500de0df400d80212966018c17e87a90d824df4acc8af502120d4c01d897d144e2252037c00b019202ac53982fd18361e9c1f2801b004252cc03186c115ea00ec4be8c1f0c7e0d4c8a693750212289a005c0c906fa0714068806704c20bb406483e50b26006c188806d00de018c9d580f115ea031400540d180ce08bc17680c907ca06140e280d1007622cc57a40d180c607141be87a92b363fbc4438bff17c1032671680c901d601ec57b8371039103260df925901d606fc06880c913da046a068c0eb01a206fc00d806f05b6249c1b883111bee284c16a8ec281a303ac068411b86e22bdc16e8f9681a3033406889271c5a06fc010801b00de2bdc1b88df70152284c041842f003a046c363887b09ba14fc80184cc82370dc493085d311dd034606280cd1c5a0084055822501d60dc406840eb819a0d1a068caf71f2e0f0c21240ab803601b4010806f1946195c01d80ab0f5a0344a59821b023603acad3875111dd07261c58f9681d7006c036862700de195c651803b0156034401094b30436046c0e487ad01d606fc0648a7b087a40e42c8411b8c4e0da43ab8cef093e217c9d9820481a3006c0378657007602ac3d680eb01a21d5c2c840eb837e55fc36940d19946195c05580eb01a210f2075c01b00da189c03787ad037e031441f40d181a202ac32b8f3b019a127a068c0ab037e195c01d8ca3045e496407540ab8cae046c06480d101565514651803b13da189c82c803b13da006c036806f039229ec761411b851602ac32b803b003601bc05480cb1426046c117802b18d1046e32b803b003601bc0658a130152020c98c80c505161734aa2862700da0084188811b05aa217410286ff12c2345c8c2428b808a006c010821b0516356a18ec9630c890a2e2e6801b00da008418e40ab8b9a006c03680210156086c145831d83d2195c3678a2f0c350a2e05595451ab600c2055c657007601ec14580ab063a155c1b3428b9946195c01d822f01d703ac14a828b0de228ba145c3691f6103ae32b803b00f655143138ca3003601b403788270e2a3b543a987570b2633bc35d833501d6369a055c6270cae1c4c01d85cd003601b40378b4f06220e4c0a287d106760cf414587570e9a1aec285880f07de02aa1c9c07b06d2233a1c8c84b00890c1635d80c514cd07fe1768959131501161d581ff1df651b4018c3ab03fe3bec1829027006244ac4d29155008a455c033820d1e36)) (q (ReplayFast.packedGroup 6 0xcfc17b402d805a0f2c06d80bd014a147c29b8ae115ca28f4035863b0362151455840a5805a0f2c06d80bd15d22f0453285210f4e069c5db80a500d62ac436182c511fe46ac0a58af281b700b456c8add0a6e2eb205ec0db005a14dc54c402d805a02f449440fb93aa09ec5dc40bd8ae202f207cc5fb176502f607c85330606143c07c852113a603ec68381d914b6098c23380bd1562073c361888a81f703e4287852113a6341c131846701f602f638986ab0702496440f8383017a062424186cb0602268430240fb95620c1c05c40f9805a2b8c3d6850f25ee036e572827b138102e618b8044805b143c29685130a4a2e6c3898a3d0366036c06e8ab10f422b9422788a910fe20ec45e80f9060e00b40cc80b9077a1c342078adf15a60f6423e88ec805b2ac451e8907121200b456f84f10626011207cc27b15c9036e31a8a3d03661c4c572844f15ae0b6405c881f0d5602f436586cf170e3faa05ec5352832584205ccae5156206641838ce2814b2edc0ec8bb0802738fc022400f807e058c0ac816d01fe003c07c80db002608445008213014a407c1ba89a7017a03ec20f83a10eb902960b780a5288a0c42009c013014b036c236800e802703e4007801326821cc410e401382de058c2c39445014a025c06d80f902da03fc01f806104b2004c385821d0d7e245411d92492796037c5369257087202e44bb401382de029403081630b0e1ddc06d816d007e05ac82e816f02c6161c3bc9349288a029404b80db01f205b407f803f0622004c5b484390e16045410e92dd18ca131a052c0a50e62003a052c03f01b6029407c816f0076087432b93410169036e07c800f02da03fc0ac8163007e024c50880cd1146036c4038029140221a410e40f9801e05b407f8159007e0ebc07c81099b3a284207cc317001e05bca22846c801f0424384810902da058c0b7800f275a03fc0ac80f90ff221c4af840f9801e05340ab80f90439055eaf88109821205340b6816302de003c9d68a2301fe056401f82ed013a093404989650ad613a403883b1100e242c26288350d5621f46528f150fea28e40ab8e668213288c084801b02b602741da415b9446122a084c03f02c605640b7816d1446003c0a6848b275a03fc126896500da01c41d8810912c10536511816302520afc0ad809d0299056e01d82bf007e05b40b1816f001e4eb451180ff076e10e450f87270efa056c215823508a10ede01d8097010a383c22843b582c60536033814c875f025c0bb42bf807605b415f86f902050afe08d8103a41a418c15f9184801f003c1ee8709001f0ed4511803f01de0bb4a39800f020627ec1db803b0ff61be41d7816d01fe05640b1863d0cb90ede01f816d27962cf21dac03f279605b401d86b516790ebe0c28a370ffa0f7c4d588810a4a539a1d6c16d04b10eae1a88af4873b1aac6b943838a9a131c26593411f2a10821a4c91702350b1e4ac82c683930d240e44091870602421cdc71d1a7d0e5e010846c87270f3c34b42a18eee0a820cbc195032d0e2e04e839a806700cc00d42cb8e3a0b2a1c0c6ab077504fe274813e86870224a8d4017801a005a017c037005d0c760d88572862b2aac79143058936124208ec11d1aad092e1258aac85431e0c2b042858b96197a137cab91e29096e07f880284ab193c55141d78f5e075a124c03f04dd091615182bb1e95090e7ec911505421a32101c8a30629073e5308a630bf629520dacb390cfd068e21a89611b8a122a0cfc1b50df9055e122824904a242da0a1c63b0b4504d600d800105da0084a598143063a04d20a1c2ed004252cc065806d018a299c1c54135826a0254005413580020bb400d80cd009600e4054814304aa04d400d800105da0084a59803900da00a406580cd018a0a143dc95772b2e1dbc7b9844b0346055c1d641438036000417680210436012c0fb814303ba067c0d1d45d0201067e0668a4d00421bfc00e4143819a006c00082ed0096008410d81f7007202a4a59806d03d21654930814304ae0084121819f150a112c4dc81578cde39120a1c59f0b2a0bb412c8a4f0ce22a4209ac2ed0486067c542844b19ed012e01c808711620084062806d019a032c01994b3043619140fb804b0b3e169c51087bb0285012e01483f719b6371407682268003006c01c8135010e22c401080c500da03340658033009627b4000404b810e02a4411895b0b4a16ac2ce83f924c214040d1960902ad00ce06581cf0609000601c8135010e02a4458801b047a011427182110706096419f8021017e07ac0318185003a00cc225804b000244647bf9089215217045b1825b100100060c2844b210e0004853404b830a04d4458801b0072021c054823d008a084400e80330896138c1c18259067e008405f81eb00c60e4c1c0800105563d9a000c5db04b61fbc540800100960d0c101438187020aac7e74381803a06141cb8949078a102c1c787e123de21641c0439785563eb4a2e8a34872704d401c808701520e0c1558f6a806700e409a8087015222c4066838321ae04d44588021019a006c01c80870152011410884e3070600cc1c982ab1f890e4e09a88b10042033400d8039010e02a411e80450422138c1c1803303d616ec1c9894916c63e94a2e8ecc872704d445880cd0072021c054801b008a138c10887e105563f1c0048f648067) (q (ReplayFast.packedGroup 6 0x1eac16683631c7230a418489e726aa570c55d82ad13d506d69a081b726aa06d410994a1038e0d8cae941c784264d54a5087b900be05ac12c86bf0506261401f87d4836f202c0dac061286222e20d9c363274d06c60558044834f069c4de8a2a834f069c6988abd2826206c658879d030a06c42fc8b408363213444181b1034e34c40c281b31a561df42bb41b3830a01a43d7892712ba437421a89ac83632af469781a71a620614658825f11821daca668537013a2d020d3cabd05fa32bc01d8b4106a201ec2128f97034e2af47688cb106c632240978c75061634bc3d188d0834f06140d39349038e34ac06184491195069e03d84251f1504be09782fd03560d440868281059e0de43b28767070e07220ccc13b06d906269a8935706d105fe8778d96815706240bf80ab07fe173c0cc80cd09c6194c5179381026d02ae0bf80ab114506660bf80ab11460ffca8384e30c4e0e2c1aa866d0ea64c2c57693e30039062627195f082ff138c0bb417bac020c5a0bcc2ed05a204042ac82bb1ea60f247a8416f8e221c3c34c8d6c82d71eac1668b9c829f01ec4e38f8a800b001437a861e8257287c0a54125ab863bd414f8aba821f04ac198406180c204940878021113227c46fe8051009e04fc0de9445154e096435f8282824b0084af8410f821e01840109349037a23a444c96010d7d043e0108dfc80c300846fe8061042e043c010803b0cae1c2c1ff82570fa90186030810f824a0e5c010810f0b96006c10b870b13a1043e222810f072e049401095f1030a55540a7904104ea0aba0a7c0870821043e1cb8125004257c4aaa808504a6410408786bf0e16183413f85e511321a540a5410f80421c24010808500720e5c0c29555042e097408782f11629043e010889880c3555408780610bfd0496010848a821f184c76b88e9170e0ffc3d586cb0e0103ce3848125175603cc46d814f15ca29845dc87a9021d03ce0a78ae514c22f043ce80f3177214bc39240f38036053c572812517562984079835b15622e7c5ca8ba707123c3c40d8baf102207640b5414f829e03cc558414f829e298418383532826205c40a88bd111a2e7c0168178824b29840bd8bb901e62ac40929349178223745cf412594c203cc55887a315ca043e5cf802d0e4903ce09287af021e03ca092cbb9024a043c0b78baa821f043c0bb40f3975603cc5dc817b824a05be53083db20a22b940a7c03b1781049617e8a6081e72eac0798927037e4bdc3e28b9500362e7c5d382a9071e4b5c02295d9064217b47fd8bae821f04943d7810e824b29845dc87a905fa27dc04e8ae4821f2984a2388db00d64bdc5728bc11766143c7e540f380360bb453081b106b605ec5cf8ba7175e03cc0b78baa81e72e54530810f173e00b45d386e503122b9407981250f961f341d492cb02fe053a0c4ca610076218c5e0417b80360d6c5d38b9f0f5e06fc176892716ce05bc190830c82df1ebca2391d302de2b944378bc082df1ebca2391d300d62b945e0816b836e2eca0b1c5970b4e1894293415b93d230b413489fe826b0314065895b104604d20acc17b0849055e225843705fa2ada0a8c09d0001053622989be8297039c0c241158b4e0a3411d40e384b21afc4d48715050502c646f93f50d1e091a013cff701e22b4200bc4df223d000e21a8cdf074e038c5308b770362005c23181bf0bda2e9c5c180b126e2213c40e8003025a21ec29f896f149e2ac40138c7716ea0c7200bc0e314c210d4a188bb90f52566c43f886b002e5764022401794c2337c1d395cb175e043c26c94510d7a2ac400b8a25149e0f02071c3a71fee06c421a9431123e09ac08a85ed2b96118c5b98929021e4f0c35e82e9002e0b94071895a822b2944022410794be011207dc1fd143103e62f18dec81df1e0409b40db8db2080c14540c38216036c60d80f914ea03bc60986d901860eac07d87ad1aae1c54af8836911b60efa061c0ef182603e453a8107184200ec611941306a61a6c40a888d17fa237460793d71832147c06140ef94ea06c40838c210d8623f435080ee820f05dc07c8a7506160bf402240f981b6306c0bb80f901f64d24083811514ea0eac1df86ab0585045618880f8820f0cfc06d8c1b01f64d2457a87ad01f20bb408581ab06d21c546ab81070a1e15342a18c0f183203dc0a887d3259621b440a837916b21d94610851d0d9a304a083c0db183603ec3d692f72be103ee6118a7501422fca07ccbdd14ea0bd402240db94ea0bf406d80f916c22bd207cc03b1f1e308a077c0ef15e9036e95d80db2ad503be01d8c2281b74aec01d83aa817b1a3412182b9048902e65988efd0369029665a8846805b00b401d80a5017214c413b40b99da2029405e852b01f600b406d94470171036ea238e3e817b2a64052ca95014a14ac49440a5814a02f407780db11fd03be287802d0376580205ec50f005a06ec05e9601156102f605280bd01b714c476840bd814a2eb41628b970dba0e3c309937b062e44ba052ca95005a511c558851f014a073c06d81d9017a03bc1308e9881df0c7440b886b0bf62ebc72883cf28a1036e07c8b90814b511c55880a514122972052d4471562076405e80a514aa38fc530844b045d02963cb831d060e029440b8819171e2ebc45e888f089618eca1640bd813a0d3a052c6c303620c1c08391ab01de) (ReplayFast.packedGroup 6 0x19bc8ae406ba8ba01ac9a08085019a228c05582ed0086024c0798177013a02340f980272609024e9a080cd0b6d0236ae8958d158600b434e408580d60334a2e884a80d703349a08223008a3cbc03581850e0600b4a4987f720e20adc7e9406b819a4d04111801280870214035804328ba02347f94085808605dc04d8095123e01ac084804302ee02740e9808d018e06fc04280990152024c3d78607064e29ac7c440a9810a0264021806b11b605dc04e831701561ebc378892b13760a0204cc08d008601ac0df8463019a026418b9601096a4adc3ae40998ef61e2404686fd012701ac0218316810b010c0bb809500d606fc23180930b4e026404283f51466128a04cc0431da2023403580c7037e2f7c3748607062d024e23192c7012602160218ed1011a061403580ab018e06fc0668085104627d427b817a810b1b1411b80850209024e04680431fe601aa046c04302ee026c04a809d123e01ac05580c7037e118c10380e3027a184c9a0858714921bcc04980e50132284427e856f011a096407e8a1d07090266021806b02ee025404d891f1b39024e4968ed70e660304699811906520cac140406b80d6010c0df80930c262ad4b004093808605dc035820d000601aca8380cd0eb901ae02180cd012601ac2fa8dc9013202a436f828681530264049806b0bea372406683e100390266021809300d617d46e48463019a58a4537801d01e6297c337916080d7024c035804308c602649a080c90152080c00e40c98182049413340a98086297a04cc185020a48aa035c7af0086118c066808707ee0fd451d85971dae01ac366839f0cca007452f83e08127010c0094085841e09d2021c043051a0a0c0e181bf0cae08e40649600808703341418219051a081c066828327d6070c2f38043001a00fc04c81e9010a1ebc3058309165238d438b8a9f01f60dbc16f80ea810b0a342f38043007e0a0c30f87d503860a3435f950d0bce187c021800d03d2026401f828306e208ac0428a1101f60c8c05e408583260b7c1024043851a070c0df80850c16024c5098d5b0085024e0e18085051a172c2f38283018e06fc0498a21047e57243ea4085851a179c0e18207019a0a0c9f580c7037e32043d78085012628845e99600810b179c0fe9417142602a408e8085102638d411a80c315ea06ac1358bdb178e050c5e5428d819a0a0c4168463044258a43ae428388c6033445180e3043a58a413fd45d0eb9070e06681c31146038c10e84632c52070c066827e8503023412c427f9146517410fc0e30eb9070e066822304fe08a42f384632c52081c066882d27d6027410f828104b20a0c2cb81c3153e0982140c5e7013a06fc1b6825319ae16443a192d50eaa18cc0db80ad1415087e04e80c7037e073c13f82290bce118c10380cd27d6026c04a8a2119de051419692d5043e0e6c0028a3484ff033410c4277957e01120e1c60d0f5e070c07389a284c3339c00e410384c246d43fb810284eb19bc07942698e061b8c10d8ab084c346d413087f72419098694f86931a45045608a903f0531097e01f8a6c801300243ff425d85da0002126c09d004201b4a598134837300840dc8132829b0534abb40a1803a0df405082fe848f019c5e6424581560902121ca8500890296212826b014908be11783df00761c840c2853301ea3f4a117c18501ea14c47e94203851e018477a41e785f60bf452c41d9801e4a8a0e6d015054641da0e4cd511355071e20e92b682b3038c0ac41b981c608620cdd51b051206e20bcc29f1ef905c630486ef0dea038c0e68509063d039e35f87111cdd038e37c85cb0c1a178435f81d901fe02ac801828501ce1eb42c880e32be1039e0ec86f901ce172c30690030bc21794055817104b20ddc64b801108d905c60ec81c92be205e46fb8ec281cf1be42e5860d02e2400c68385e101ce17942f1819b045e072417686932abe122c0e340e78df21afc0ec80ff0b9618342f09003050a072405581e7040608bc0c2836501cd08be0948443153a0b72101c46503cf1be435f81d901fe172c30685e120060a143d6859108ce160a0ecc6f90691073e01f86d283931be42e5860d0076400a0e3c7fd136648b451b41b9a0362a4201ac0351ea105e60088c6482b3172c0308c80824f06141ef85370e41039e50f92c701cd04962e595ba80eb011452f80750d56049203aca5f024a049c03a807b0042297c9f5801d0f560ffc3a081ff0cce18a409c92f3117206144b085ed02b23ee2093c70902f2049c1784179803a1c24304898900ea1c841318723047a220407b82f100f60c243678fa91c7246941c7839507fe1d04351898d23ba3f5c30b93ed265e2bf45aa8a0e824b00743d586091852043c3d587010d9e1b240bc829500c204920dbc5e7015a18320dac1db051504ae3258469025502b62e480ad003905e638a83630d5902b60db8445268201d4056821328624d840f395c315760d74155932e815b02b422281cb036a4d043d687ab0c2605e40ed81b926aa286c4ad846c83733bd4ae182b913d502b60db8445268206e40568179a9422a4477a40ad836e06e43098445036a4d0403a81db038e05e49aa95c7015a574a0bcc0651aae1c540bc8a8f007e281a0bcc1791de9071e3098445011e1b649aa81248373182c38086cf261906de22281cb0bce4d0430881b90c1a)))) (q (q (ReplayFast.packedGroup 6 0x1e243c080cd000604dc1394003800e03340218003004e041a021c09d0125000e00380cd0092010caaf800300d6175400386bd0022033421a83171c7e11bc0798ab1125236943d940178022024c0018043019a10d406380cf013a073c00b804d00b2088c1068e3f01e62ac40c2890117863e2c1e58aa90c76021434d84b522c5016600b8613002e013406380cf1046024c06693eb043206d44ad404d802e001c34387890f020044066884b062e4cfc09b4017800e1de406680170de21bcc3214017800e024c06380cf1046005c36686870dd202740e7806b019a1b3436787810ef2036437686ef1f11005e00380cf018e1b3c049809d039e0c3400b40498d9e242c38140278f121e043788137062d001e04980c7019e02740e780a1000e005e52f8098800f028401385a7019e031c0248c910022024c04e8043000e0db412985ab0e3a0dcc4ad8071009a13b4066822300b20044049809d000e0db412980c7019e009c2d385ab0e3a0dcc4ad80710512005c37a8a3a81430284024c01101260274003836d04a6031c06780270b4e16ac38e837312b601c404a809b100e284419180491e4501c6008836d008603342ad8b4d028a18bc64880712b25009e049800704a6004404e836d018e033c0e7806b0086009c2ad855f169a05143e88a1101820be464840278126001c1298011013a0db40268026814301ac066890b061a038c19b821c80930044049809d000e0db406380cf039e025404d806b019a201c5608a1101aa2da46778c9503b6087c03584d100923b42026c093028a1f440f08a11018217ba013d2c1002f000c03580b4800f024c04e8011000601ac0218017004e02841ab804d0ab6001a026c093013a004454f80cf018e01340a281a914220b547e440a1830a010c03580110126027406380cf039e3e5c01380cd086a028417680e317aa122445288ba8143005c001806b019a02842d492c7082e0982050c017223e01ac0018ecf01fe024c067806b019a4b1c20b81a519ce03045424027802e024c063809d019e073c01387d4809b024c04e8011153e03340a281a914224ec410c81ef1201009e07f8093018e027406781cf012a026c008800300d6010c06688a31216201c508804d06ae2a7c0a2855b2582009c23c404d8126026c07f8095019a242c4038a1105da031c04e80cf039e0044001806b008610d47cb8aa9009a143c27684cf028a03a40f6404d8126026c07f8095019a242c4038a11025a228c1768093018e027406781cf1f2e010caaf8435117638c4a5f881b0fb2054c13c8ae2802f024c063809d019e073c008806b008603342cb85a7002e157c05c86b901420d3402688a31da102862cb85a70d7212b41188a9e809b01ac0668f971e160d34890811f07e5005e04980c7013a033c0e780110006010c0668435009a02a414480a104b208c42848a57153e07c400b834a8143004405482890b4e031c049809d019e000c03580a10dee0c2c51d8c9105962a7c7678184814300440548289009a169c04980c7013a033c04a809b000601ac02180cd131e088464881710dea04e41658a3b153e02840c240a98152024c063809d019e073c008800304b208c454f80271f2d02a602680cd0265028631985a90e36156a026c59f0126031c04e80cf039e025404d8011000601ac021804d04b22e4c3188a9f1442061478e85a8809b004414485a70b3e024c04a809b019e031c00180cd04b22e4c52b862b030629ec1118f2303c5004602680a101c601ac06680a90eba004420a830c8023028402680a901c601ac066875d0de20044049830b123e50c406082ea8153013405493c501420c5c18880e3019a01940778093012a026c02680a10022000c09d80ff0182135450881db19de1f1a054c0a1062e0c4402680110126000c0358065015204ec14880ff01820bac0ee824904b2414c0c2863103a902a60508317009a019407180cd01dd0286083804d019a4fac05080a90f561aac382813903fd02a6026815913ad0286026806b019a1de43c0899f014202bc54886d90c3e565c6d5822081430334026806b0d9e1bbc366822126aa1b7c121404d8126013417680a11c7e033411181b70431028602682ed012601ac03a8702809b10d4050804d067e5662026c03b009a000c02180cd135e1eac1c8404d8126000c30a80e1012601340018093019a228c42580a904c90386050806b086a22ec28780e109a1030608b8112815f013404940a181420112054c3630665028606688a3008624a2049c0a10086019c061837d0076071457a818505fa2772015c0e31145000e05580e5015e030400180a907fe1724049806b09a2131c11c8ca30b9a236495e802b02de53240c48c5c81cb195c060c0a90452000a054ca5f0006337c03580cd01560fea001c0ab0086033421a80c1013a088c1068003015234b2001c0c1019a02ac111820d00d60a1c00186de81530304055806b019a0f8455080a8818306c417e837c815302ac03580cd00060f82049c0ab019a024c11180ab011a024c06693eb01520ad406080ab019a4fac304837f0152280c31280430cae0ddc6fc80c9a9420862060c08d0126182412740a9815604e497440938156010c0bb8465016e089404e80930133009c7c540938086119405b822500d6079c14381f9071e009c7d4408d81561fb40224085a2b6) (q (ReplayFast.packedGroup 6 0xfc0c840fb800e0cd207bc007054903ce003836481df001c38540ed807e2bea075c00712d103a6003953881cb001c09840e1800e059a06dc0070e41035e01f880c81ab00fc14240d3800e0bc2023c007008d033e01f8a68819b001c5c640cb800e0c52064c03f2035031e01f8254818b001c46f40c1800e22c205fc00707bd02f6003848a8177001c53f40b9807e0ca205bc03f017502d601f88c48167001c9b440af800e57c2054c03f0d31029e003845c8147001cb1240a1800e36b204ec03f1321026e00387088133001c22b4095800e2202049c007137d02460038b04810b001c51b4079800e26aa039c0070ff901c600389f080db001c4d9406b807e25b2034c00712390176003927e80b7001c6fd4059800e50ea029c03f100d014600380a2809f001c053404d800e0702025c03f0b61012600389b08087001c234403f800e098a019c007007201cc027805100f200cc108802704c60c4401e803b25be06f413887790b32175a01ec0071bf900ce02287ed004f00e40134031800e119a013c0070f5e49fc0398055009e00c42c087f900661bc4013892b09fa29e473d4027800e01e40198217006216041318027030211aa013c007006601e410b8073006216043fc8051009e009c781805502c2001c00e83eb15d500ce003807300a6018412040318f5e001c96f8dfc805b1c84440815b01ee27ca015c007007900a600393f48007000c236402789860572010c5d30685005e9aa85f100b6528417084e4802302ac7ca80bd002203ac3a982570cad004614e8f8b057a0a9c804400b852e3d54816400780060074033800702ee042c061837d0016004401580171b8a091c21f88b91aa20e3408140178016001c0bb8017003a019c00380c30006002c00885e51b3606fc0e2845502ee00ac1be810b2c5252840ed935501021b646a88013807e035a008c00b003a000c0088007002605dc10e9629016e042c3f995591e29004e00380670186000c00e831b2a0e17da008c00300160d5454e8067000e030c0bb801d037600ec0c2865715de034c17f81110c7658a41e6400b8016001e0098007003a061422580f30892026c04a809d000600440108a9d06b62c045648e3105fa009c014830b0b7a1b3c7c581db01ad00a61a88ac905fa353c3d1817c804f001c008802106b600740c2844b08922b2417e809d1c624324580801301e6000c63d812f191a00a401380c90c0500a600188a30056517478a402780060d5404e801d105a25cc7c5860b0c1238d4631904b0e31008604a80330042004c003801d030a112c079806d013a00a448c81350c7a009c21e81f528ba0f446ca40298196025401980210026001c00e8185089603cc0368011016e02740e78029120604d4013843d03ea0d44a2e83d1206100a604e80cb002202dc0e780210026001c00e8185089603cc04d802903961674a59824524c20bb407880011ec2102c7a84029813a032c00880b7039e05d4013c0cb002202dc0098007003a061422580f3012a1aec411806d0136000c0138a4d19163ae442e4027813a02540098007003a061422580f3002200cc0658253004e0db405b86bb1046073c010806d00960d145b5809d06da02540198021016e026c0018431005a064c66d84870c5a0c444958028805b000c05b8431013a0db40658823012a00cc01080ed00ba0c440cc80298f56067a013c6bb016e000c92e898306be1fca008c013000e00740c2844b01e610dc04e93671302312c008806d026a02540038185086e112c4c0863d156e055c0ba80f104a63e2c7a483451e8d0046001801d000e0614225801301e6005c0088df0802700740f581770036001c0c28449086e112c494835b299d00264788f96800f000c83180070402025404d800700c6000c0048011236a004c00b8c9529424d5400e83d5004e00ac50d40278006482200bc1b90439004e00380630006002400891b5017e08f42e3857923b100267fb8009002602743098003030a249caaf8007005a03cc19f8017023e2b44494847702a9005e0098613000600240c28927005a03cc19f809d125215d4568401381e6000c00482570bed002600191850012001c0318011003a000c0318f1500560ac40224011a8ba4d0413940098006001c00e80090022004c9a092088027000c0038063003a061407980130f6618ec4e44013830a000c00e91b5071e3b4400182db030a00b404e80b30e2a2b447fb8929073a22dc55840118006001c031801d2a0e004432786b080233c6478a400987aa040c49040078006001c7958003236a49b42ce809d09d204d48314007871a001c0c280390196006c06284e9013a02540098009039608440148823009500261c688d70026004404a80330006006c01080bf0122086c176815120ce3fa45d28fff20d2002413e40138022000c04e801b0042004c573825d0435004e008809d09d2000c0e5813515cd004604a8033013a13a400d80390042000c055862704ae0904126825b03ee40d418d8b0c800f3cac001c09300d6001c00b800300221bbc04e81d3099a2f7c0d3826b00d1004606680070f1200443bc80030d66212c0358031000e1de400180cd0f120044359884b0026009c087806b1522023c19d801c804f0334003878900221de400186b301b5004e06680070f1200443bc80030d66212c0094003800e) (ReplayFast.packedGroup 6 0x1d443aa854300d3524411a825900d2030a03bc077022102369a08084810f00a421040058bca1afc002408580521c0a040c0a9061a02049a081fa810301b41b187ab01720204882406d805201b4055869101360b34a95406d813600a4008816a805300a404386ab007601ec024c11700f100a601487550d5600ec03d8f9700761aac05240298d461aa4036803b0d5601ec024808701ea01ac01880291f81012601d808506a20122042c03b06a2292c1368a4080db1aa439d87ab12562ca43aa803b07560d041a8808500da2c22043c6ab012902165948d57041608c404e408386820d4458740818b9602b2007c00f01750196032809a80fb172c07e405faaee1164049402981c2041c00e4013812603fa008c011005202ac02282c70399004605780290022017c32685cf01560ffc06b8013073200c401487510e8a161c0c58dc300fa2a44179407d8e721d142e7841d016a092a02fcf830b9e1944311889b0292004c3d7805f0156036404d405f8156004c44d8f8302921e52014c0130052017c14b80ab0d124a9ca2580ab0515017e05580c5003200a407d40519a7a04047ad4029802602ac0148795011900a605580290d9e0cf2014c0ab1bda03e435f85e705d2062c474889d2749004e00980ae8037040459982bb1ea1004e00180ab0136014410c80bd00a2006c014809b0c1202ac1ff8e39018e1724474948d113601f408483f1016e017ca5086cd0026044a03ec0512c52541c286405180c200a604d80ab01c9006e055828b00a202ac00d85cf0ba2083405e800304d200741378f15008a076c0148d3a8037014400e807d0102006c0018f1e810302ac03e801d00a2086c0ed80030636041478f407d803a0144055807d0436077428c93552c12136c1708b370c9a1ec203ec01b0006541c78a405181561874022959700c24d04028406d85de0112029c97904bd012e340871d0095014600188b8806b037c0ec402f805e00049a4854d00b6013c3d689951a3626d40008fb0805f4d2401e80072926038c3a3873b26920244563875c80430f8c0178034800f001c38a80e3000202ac01d811901e6024402d804f0072096404d821d005a0ce464b819500a208cc3a387ad0042040a028c21d08f620144e59272800f000405580510076024402d94df000e25e412c93970cf208ec495859f061e07944a6400780a200ec04880e3000202ac00387ad01d625e412c821d272e19e41194007800200ec05d8007007600040798051007602440718001015601b425a927300a501b6028803b00b6537c00080ab04b2325c05e80030295014e075897904b20ecc10e40518076013a010c0030fe5000604d800102be05cc007816900a61de4036807d015e01e41b0809f012e01441888a45022e02543ee80e30102008463040818196443420f827e80fb0004029803b00da1ec40b981690b0901b60298001007605cc007833f05da1ebc05e807c80a7000401d8173001e0cfc176805300da10d403ec185017e01e408b8095288e31ac039406d80a60c2c000818500ce00ec0af8173001e05a46e380bf00e614ac020806d01c602f47e1406d9b8e1b7410e8415044e068c21440538002061401d8173067e0bb40298693017e01b403c8f4525be01ca029c001015e0d8402988d302e6003c26580f680a7000401d8173001e4b7c0c28073017e01b4295812a80a3027c0298310808304fc038402da9560d62000c04f00020d8c04d80bb00b600f4016804105260a6418589148083038c51a402d803a013c00083630082026c05d8091043a00b418d883907ae3534155836a805b087400e80030f5a0d646d4873d142e08cc85c806480030cfc03e80010072010404d80bb005a0874071805100f2036c05f879f00d9014610e80e3061601e405f8deb146a025417c8f54805b084c016830b066d00b603c810b01b602fc03687970e490006020809b0176013c051805b01220144041808706da0204000821104260614055802d00f2036c38f848f01e2067423c91b3055a15747ec84b524e60cda000c1850156000410e807901b602fc0718deb01e202548d98fd908fe1a6c156806d033a0c2c7aa4001830a02ac1768001236601e407880da81030cfc03ec2ed010a042c06d8f2700f101069a08111010601040538185013602ec02780a300b6024405580db00fa0c2c03c809901e204341f38081022e0254074810b1ede0372074c04f047a02ac1768f5d1fb6000433784151d6208247da408181d20cfc176850f112605549f295d10fae1f3c0908063043a00b43a7823280fb02ec036811f00fa02fc06d869b1fb203c403c407d80fa047c04d80650176013c02d83630e9e049203ec11f00da026c03280db022201f405381850176013c051805b025a049c0018073010214b44b09206825b06140f5823d015602fc08583a50b6a0db434d83191fb248cc83d90e1088e08b49758b6282571a6c3ed412786c61eb4092c9b51469047e06d81110106029c0c280bb0156524c2e995130972141c1a18c931626301c20385211f7603c4562402d86da05040bf940a800f001c0164115800e053201fc03f0229047601f819a8233001c2604117800e08ba089c00703910446003845e8217001c0934109807e058a083c0070899001601f8004820b001cabe4103800e04aa07fc007029d02c600380b081fb))) (q (ReplayFast.packedGroup 6 0x4400a821d28ba3c7c6a68a34802b003400e803100560042009c22300223c0c0114011801a005400e400d8022039400b945d00064dec00080f3003e00dc2a7800d0025005e00e8047003a49e401e4015803200541e880208017026c00e8017001e005c185801b2682085c37d80e3007600cc51a800b255e071c46a401b8036002400d88cd002d006e00d801706160bb403180c5005600bc0148079013202fc00a8031005a009c8078072805f28d414b859924d9006e01e8043008d005e022801700220964072897900c2182c30482190036043ca508347143600fa00bc01701ca034c30586090d9e469401c84450036043c0eb834704ce00bc068804b00f900e63058039031d005e07280490432006c00b94a080374d040194017868e0394024821903b652a408786cf0c164a7c00d80d1002e00bc38e807c80374d0400d82d107a6000c4e840498c1608540698039807213ba020c003008100260049562808f00246d7404180121e2a01ec0091b6100ee004956680670024ae140318012415a016c0092ab900860049046803f002481b40198012418a00ac00920e5004e00482c120fd00360048729194d00260048013019a0034004c00f000200247614013801200ca006c00919e205e40224009813600340049341002a088c10e8035119e5474050951d0032007c00482d3290e02ac12c832f100a07a44958077200500360049341002a00041114009813600c40098021093600240d68015043a038c24d906b031e03da004c49b19860b4c320803b0012037c9e5800d005900eea01806d1f4d008601880350062004c01080e3119d008600a802100ce07ac01880ab002608744ec8d4d03a21b7c3f18a470f6e00ec15e81df1f423ebc1c98fac80770054784919522e60e4c8b24031813600c40098015043200ec06f8763015d00c604d8013002a088c00882190bce00c4342882b011e469401d8053015d00c600980110faa02bc4bc80b28027000400980312182005404d86ed02ca004c01892570b4200545be82188063026c0098035002600c40b28015011e004410c91a505be02bc12f8acf075900c663180138136004c01880e3002a08740d7818701c6005410e951d00320b4c37b8b2a8063026c00980890d0a0054111933f01521bd43778a3b16f2126c10c85e703d6019c008882b03b600c45238123007a3bdc15b8478807b1a140448b79267e05cc25a836d0efe1c1c1928bbd0b0201f402c401581de0052019c04505620a7c87a4015802a3c0c0194015806600f400a801d01c6010c5754015803a00cc0718041057a0054021c05500e100f6020803b86ce0112019c0ef0082233a018c37b0089004e0008012805f0c2cae940258002233a011c0510089004e08080448013423c4248008800f001c0198581004a00cc3d68013004600a439d804c804700f4018803b1f1600bc00993410f5a2f7c38080330022150c0119349009e016c4ca82c9092500f6017803300264d042a180230f5a4d243c0878900ae017c5ef403b805e00cc00993410a86008c3d680e317be00ec3c486f31aca2a2a01dc0330a86008c0038013268200bc0718bdf002216043d6800126821d6c68d870f0542065c182841f0e6500be0178001005e004c00880310046038c9a48d1901063e5a017c03100463e2c55f8401005201fa009c033002200bc01d8f8b010a008c9a4801304f655da01dc08500464d240c284250f9201bc2fd8045157e0e3c9bd91c68067008c5a58049012900c601193490149008e01980450076153401e80af002206cc63087ad0b0e062c01986a70d5e001c018806b00522a44acb80230f72370c173935501ce4ea402086de807b00ec357926c806700ec07186a70d5e001c018806b005215343d68033062e0c44076821c807715343d6801126922b2c008854d0f5a1d6438787112a5a4c844a78587031600eca258081010d00ee9a4854d007a1eb42c3818d03161d643878711036654b4990894f007606dc0218065019e13942ea88d3097628d201dd3490a9a00f43d6858703161d6438781b32642253c01d84e70bd20ee42a687ad0b0e001c9a4805d008e04442fe405d8622017407d4065a6aa10cc1fc81a112c6132a021c595028e17c41d181a1086500f601880068077016c05d88e4800f341c0039513030a341c01d803d157e0114000934900f6233a01ec03b1a0e001c9a4807b10a200440218d1b00ca00f4000804480cb016c93a84968087341c3d6934910a2010c02fc05b13c5010e683934900f600ec01e804500760c44683934900f6215c4678a3505ae287201ec115053500ee003806d00020232003d349009e001c036800100ea0212003d3490022341c42b8007030a01ec0178277156604540224007800e215a011c02301920b8c08e854d278900de01d80be800f010c3a880070a9a12fc0c280bd0821001e00e8065006e00a43a3873b009a544c18d87f1269202441e08007007a017c4b94037aa261c8c3a88755008600a401b4065a92600a402187550ea21c8c05e8036809b172c4d44037a36a47d48c290632416104401b82510c32228457e81eb0c2609ba021c04d0076524c060804312bd0136034854700521d1c39d806500ad010e049803b009a024c021841700760acc3aa8751011601a41f680d5015e03cc075875c80d31d543a880688127) (q (ReplayFast.packedGroup 2 0x40058009036e0042000c001001a002c004811b12a600d459e4009801a03bc006800f044500060008013001a007400a80b10011005600593410dd600ca009c001003a0034009821302da318c0fb4013801a02c402384bb0a3100060008011801a02c410c400d801a002c0ac80250045003600e800d0026) (ReplayFast.packedGroup 1 0x2bc04d801d0012000c0058905000a00049a080070081000e00e800926820004003800d0252000c01d400d92a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36710 : (runProg 6 (evenMask 217) (s36710,get4 s36710 0) p36710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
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
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h44 h70 h76 h82 h87 h88 h90 h96 h100 h102 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s36710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R (R (R Z7197 u44 44) u82 82) u108 108),(R u1 Z3 1)⟩,⟨(R u24 Z982 24),(R (R Z4859 u100 100) u102 102),Z7815,(R u24 Z982 24)⟩,⟨Z1927,(R Z5389 u102 102),Z1927,Z1927⟩,⟨Z2669,Z6450,Z2669,Z2669⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3761,Z7298,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1236 26),(R (R (R Z4963 u76 76) u87 87) u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2113,(R Z5671 u100 100),Z2113,Z2113⟩,⟨(R u113 Z2943 113),Z6666,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4108 u76 76),Z7596,(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1410 26),(R Z5098 u87 87),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2339,(R (R Z5814 u102 102) u120 120),Z2339,Z2339⟩,⟨(R Z3120 u108 108),Z6828,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4638 u120 120),Z7708,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5243,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2495,Z6023,Z2495,Z2495⟩,⟨(R u127 Z3253 127),Z7105,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7228 u82 82),(R u65 Z29 65)⟩,⟨(R Z1021 u88 88),(R Z4880 u120 120),(R (R Z7836 u44 44) u108 108),(R Z1021 u88 88)⟩,⟨Z2013,(R Z5415 u120 120),Z2013,Z2013⟩,⟨(R u113 Z2727 113),Z6518,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u70 Z294 70),Z3813,(R (R Z7390 u44 44) u108 108),(R u70 Z294 70)⟩,⟨(R u26 Z1291 26),(R (R Z5021 u76 76) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2143,(R Z5763 u100 100),Z2143,Z2143⟩,⟨Z2986,Z6706,Z2986,Z2986⟩⟩,⟨⟨Z586,(R Z4196 u87 87),Z7639,Z586⟩,⟨Z1478,(R Z5156 u100 100),Z1478,Z1478⟩,⟨Z2357,(R Z5840 u120 120),Z2357,Z2357⟩,⟨Z3175,Z6853,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z755 79),Z4708,Z7732,(R u79 Z755 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5284 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2531 113),(R Z6182 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),Z7128,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3665,(R Z7249 u82 82),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1078 24),(R (R Z4906 u76 76) u87 87),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2037,(R (R Z5477 u87 87) u102 102),Z2037,Z2037⟩,⟨Z2773,Z6562,Z2773,Z2773⟩⟩,⟨⟨(R u24 Z372 24),Z3862,Z7444,(R u24 Z372 24)⟩,⟨(R u26 Z1307 26),(R Z5042 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2180,(R Z5781 u100 100),Z2180,Z2180⟩,⟨(R u63 Z3023 63),(R Z6754 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4301 u120 120),Z7663,(R u79 Z658 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R Z5175 u120 120),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2375,(R Z5860 u120 120),Z2375,Z2375⟩,⟨Z3212,Z6880,Z3212,Z3212⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4751,Z7755,(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1815 u100 100),(R Z5311 u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2548 49),(R Z6222 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,(R (R Z7153 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3704,(R Z7271 u82 82),Z139⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R Z4934 u76 76) u120 120),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2055,(R Z5504 u87 87),Z2055,Z2055⟩,⟨(R u63 Z2811 63),(R (R Z6611 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4014 u102 102),Z7485,(R u65 Z441 65)⟩,⟨Z1382,Z5068,Z1382,Z1382⟩,⟨(R Z2236 u108 108),(R Z5797 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3075,Z6786,Z3075,Z3075⟩⟩,⟨⟨(R u70 Z706 70),(R Z4476 u100 100),Z7685,(R u70 Z706 70)⟩,⟨Z1534,Z5204,Z1534,Z1534⟩,⟨Z2401,(R Z5962 u82 82),Z2401,Z2401⟩,⟨Z3228,(R Z7051 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R Z964 u87 87),Z4794,Z7781,(R Z964 u87 87)⟩,⟨Z1873,Z5351,Z1873,Z1873⟩,⟨(R u113 Z2621 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z7172,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R Z7215 u82 82),(R u1 Z8 1)⟩,⟨Z986,(R (R Z4865 u100 100) u120 120),(R (R Z7824 u44 44) u108 108),Z986⟩,⟨Z1935,Z5395,Z1935,Z1935⟩,⟨Z2682,(R (R Z6475 u44 44) u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7329,(R u65 Z232 65)⟩,⟨Z1254,(R Z4984 u76 76),Z1254,Z1254⟩,⟨Z2121,(R Z5690 u120 120),Z2121,Z2121⟩,⟨(R u113 Z2953 113),(R (R Z6676 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,Z4123,Z7615,Z512⟩,⟨Z1414,Z5115,Z1414,Z1414⟩,⟨Z2344,(R Z5820 u120 120),Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R (R Z6834 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4658,Z7715,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5268 u100 100) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2504,Z6123,Z2504,Z2504⟩,⟨(R u127 Z3257 127),Z7111,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z7234 u82 82),(R u65 Z34 65)⟩,⟨Z1045,Z4884,(R (R Z7845 u44 44) u108 108),Z1045⟩,⟨Z2022,(R (R Z5440 u87 87) u120 120),Z2022,Z2022⟩,⟨(R u113 Z2738 113),Z6535,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3826,Z7420,(R (R u70 Z298 70) u102 102)⟩,⟨(R u26 Z1295 26),(R (R Z5025 u76 76) u102 102),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2153,(R Z5768 u100 100),Z2153,Z2153⟩,⟨Z3002,Z6736,Z3002,Z3002⟩⟩,⟨⟨(R Z590 u44 44),(R Z4244 u120 120),Z7645,(R Z590 u44 44)⟩,⟨Z1482,(R Z5160 u102 102),Z1482,Z1482⟩,⟨Z2361,Z5846,Z2361,Z2361⟩,⟨Z3195,Z6861,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z760 15),Z4720,Z7738,(R u15 Z760 15)⟩,⟨Z1770,Z5291,Z1770,Z1770⟩,⟨(R u113 Z2535 113),(R Z6194 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7132 u44 44) u108 108),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3683,(R Z7253 u82 82),(R u1 Z92 1)⟩,⟨Z1085,(R Z4917 u76 76),Z1085,Z1085⟩,⟨Z2041,(R Z5481 u87 87),Z2041,Z2041⟩,⟨Z2778,Z6571,Z2778,Z2778⟩⟩,⟨⟨Z386,Z3868,Z7450,Z386⟩,⟨(R u26 Z1314 26),(R (R Z5051 u76 76) u120 120),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2184 u108 108),(R Z5785 u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3045 127),(R Z6761 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z671,(R Z4318 u87 87),Z7669,Z671⟩,⟨(R u26 Z1506 26),Z5179,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2381,Z5864,Z2381,Z2381⟩,⟨Z3216,(R Z7038 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4762,(R (R Z7761 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1822,(R (R Z5317 u87 87) u100 100),Z1822,Z1822⟩,⟨(R u113 Z2568 113),(R Z6230 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,Z7157,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z164,Z3716,(R Z7276 u82 82),Z164⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z4939 u76 76),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5608 u100 100) u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u127 Z2849 127),Z6623,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4034,(R (R Z7573 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1392,Z5072,Z1392,Z1392⟩,⟨Z2241,(R Z5802 u102 102),Z2241,Z2241⟩,⟨(R Z3095 u44 44),Z6792,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u70 Z711 70),(R (R Z4554 u100 100) u102 102),Z7690,(R u70 Z711 70)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5209 u87 87),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5986,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),Z7069,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z969 u87 87),(R Z4801 u87 87),(R (R Z7789 u44 44) u108 108),(R Z969 u87 87)⟩,⟨Z1894,(R Z5374 u100 100),Z1894,Z1894⟩,⟨(R u113 Z2632 113),Z6406,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,(R Z7181 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R Z7219 u82 82),(R u65 Z21 65)⟩,⟨Z1004,(R Z4871 u102 102),Z7828,Z1004⟩,⟨Z1977,Z5404,Z1977,Z1977⟩,⟨(R (R Z2696 u100 100) u120 120),Z6495,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,Z7352,(R u65 Z239 65)⟩,⟨Z1280,(R Z4989 u76 76),Z1280,Z1280⟩,⟨Z2130,(R (R Z5754 u100 100) u102 102),Z2130,Z2130⟩,⟨Z2961,(R (R Z6683 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z531 15),Z4158,(R (R Z7624 u44 44) u108 108),(R u15 Z531 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5135 u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2349,Z5826,Z2349,Z2349⟩,⟨(R u127 Z3152 127),Z6840,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4672,Z7722,(R u79 Z746 79)⟩,⟨Z1724,(R Z5272 u100 100),Z1724,Z1724⟩,⟨(R u49 Z2514 49),Z6139,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3262 127),Z7118,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R Z7238 u82 82),(R u1 Z39 1)⟩,⟨Z1058,Z4893,Z7849,Z1058⟩,⟨Z2028,(R (R Z5466 u87 87) u100 100),Z2028,Z2028⟩,⟨(R u113 Z2745 113),Z6546,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R (R Z7429 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R u26 Z1299 26),(R Z5030 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2162 u44 44),(R Z5772 u100 100),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3012,Z6744,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z622 15),(R Z4278 u102 102),Z7650,(R u15 Z622 15)⟩,⟨Z1492,(R Z5164 u102 102),Z1492,Z1492⟩,⟨Z2365,(R Z5851 u120 120),Z2365,Z2365⟩,⟨Z3200,Z6867,Z3200,Z3200⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4733 u76 76),(R (R Z7743 u44 44) u108 108),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1788,Z5302,Z1788,Z1788⟩,⟨(R u113 Z2540 113),(R Z6207 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7136,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R Z7257 u82 82),(R u65 Z116 65)⟩,⟨Z1094,(R (R Z4922 u76 76) u87 87),Z1094,Z1094⟩,⟨Z2045,(R Z5488 u87 87),Z2045,Z2045⟩,⟨(R (R Z2800 u102 102) u120 120),Z6587,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z397,Z3879,Z7459,Z397⟩,⟨(R Z1366 u31 31),(R Z5058 u87 87),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2188 u108 108),(R Z5789 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3056 127),Z6769,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z694,(R (R Z4334 u87 87) u102 102),(R (R Z7673 u44 44) u108 108),Z694⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5187 u120 120),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2390,(R Z5870 u120 120),Z2390,Z2390⟩,⟨Z3220,(R Z7043 u82 82),Z3220,Z3220⟩⟩,⟨⟨Z887,Z4777,Z7767,Z887⟩,⟨Z1830,(R Z5321 u87 87),Z1830,Z1830⟩,⟨(R u113 Z2573 113),(R (R Z6275 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3437,Z7162,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3739,(R (R (R Z7283 u44 44) u82 82) u108 108),(R Z188 u76 76)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z4946 u76 76),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2084,(R Z5621 u102 102),Z2084,Z2084⟩,⟨(R u24 Z2875 24),Z6639,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u26 Z471 26),Z4048,Z7578,(R u26 Z471 26)⟩,⟨(R u26 Z1397 26),(R Z5079 u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2319,(R Z5806 u102 102),Z2319,Z2319⟩,⟨Z3101,Z6815,Z3101,Z3101⟩⟩,⟨⟨Z716,(R Z4574 u100 100),Z7694,Z716⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5215 u87 87),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5998,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),Z7095,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z973,(R Z4807 u87 87),Z7795,Z973⟩,⟨Z1913,(R Z5378 u100 100),Z1913,Z1913⟩,⟨(R u113 Z2636 113),Z6426,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3505,(R Z7187 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3617,(R Z7224 u82 82),(R u65 Z25 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4876,Z7832,(R (R Z1017 u82 82) u88 88)⟩,⟨Z2006,(R Z5409 u120 120),Z2006,Z2006⟩,⟨(R u49 Z2706 49),Z6511,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u70 Z284 70),Z3795,(R (R Z7365 u44 44) u108 108),(R u70 Z284 70)⟩,⟨(R Z1286 u90 90),(R (R Z5017 u76 76) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2135,(R (R (R Z5758 u100 100) u102 102) u120 120),Z2135,Z2135⟩,⟨Z2977,(R (R Z6688 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z556 79),(R Z4178 u120 120),Z7630,(R u79 Z556 79)⟩,⟨Z1447,(R Z5150 u100 100),Z1447,Z1447⟩,⟨Z2353,Z5831,Z2353,Z2353⟩,⟨(R u127 Z3163 127),Z6846,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4694,(R (R Z7726 u44 44) u108 108),(R u79 Z750 79)⟩,⟨Z1735,(R Z5277 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2527 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z7124,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3652,(R Z7245 u82 82),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1074,(R Z4901 u120 120),Z1074,Z1074⟩,⟨Z2032,(R (R Z5471 u87 87) u100 100),Z2032,Z2032⟩,⟨Z2765,(R (R Z6552 u44 44) u108 108),Z2765,Z2765⟩⟩,⟨⟨(R u79 Z341 79),Z3858,(R (R Z7439 u44 44) u108 108),(R u79 Z341 79)⟩,⟨(R u26 Z1303 26),(R Z5036 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2170,(R (R Z5776 u100 100) u120 120),Z2170,Z2170⟩,⟨(R Z3016 u90 90),(R Z6749 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z647 79),Z4294,Z7657,(R u79 Z647 79)⟩,⟨Z1496,(R Z5169 u120 120),Z1496,Z1496⟩,⟨Z2369,Z5856,Z2369,Z2369⟩,⟨Z3208,(R (R Z6875 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4746 u76 76),Z7751,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1809,(R Z5307 u120 120),Z1809,Z1809⟩,⟨(R u49 Z2544 49),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,Z7145,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R Z7265 u82 82),(R u65 Z127 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4930 u76 76),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2049,(R Z5492 u87 87),Z2049,Z2049⟩,⟨(R Z2804 u102 102),Z6603,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3990 u87 87),Z7471,(R u1 Z426 1)⟩,⟨Z1375,(R Z5064 u102 102),Z1375,Z1375⟩,⟨(R Z2214 u44 44),(R (R Z5793 u102 102) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),Z6777,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4360 u87 87) u120 120),(R (R Z7681 u44 44) u108 108),(R u70 Z702 70)⟩,⟨(R u32 Z1516 32),(R Z5191 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2397,Z5915,Z2397,Z2397⟩,⟨Z3224,(R Z7047 u82 82),Z3224,Z3224⟩⟩,⟨⟨Z941,Z4783,(R (R Z7777 u44 44) u108 108),Z941⟩,⟨(R Z1839 u44 44),(R Z5325 u87 87),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2597 49),Z6310,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R (R Z7166 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3756,(R Z7288 u82 82),(R (R Z192 u76 76) u100 100)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R (R Z4956 u76 76) u87 87) u100 100),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2108,Z5643,Z2108,Z2108⟩,⟨(R u49 Z2917 49),(R (R Z6655 u44 44) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z492,(R (R Z4084 u76 76) u100 100),Z7587,Z492⟩,⟨Z1404,(R Z5090 u87 87),Z1404,Z1404⟩,⟨Z2329,(R Z5810 u102 102),Z2329,Z2329⟩,⟨Z3112,Z6822,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z727 15),(R Z4606 u102 102),(R (R Z7700 u44 44) u108 108),(R u15 Z727 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5220 u87 87),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R Z2476 u44 44),(R (R Z6011 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3249 127),Z7099,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u24 Z977 24),(R Z4812 u87 87),Z7801,(R u24 Z977 24)⟩,⟨(R Z1922 u102 102),(R Z5385 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2658,Z6434,Z2658,Z2658⟩,⟨Z3524,(R Z7192 u82 82),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,(R Z7199 u82 82),(R u1 Z4 1)⟩,⟨(R u24 Z983 24),(R Z4861 u100 100),(R (R Z7818 u44 44) u108 108),(R u24 Z983 24)⟩,⟨Z1929,Z5390,Z1929,Z1929⟩,⟨Z2670,Z6454,Z2670,Z2670⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3762,Z7321,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u26 Z1239 26),(R (R Z4964 u76 76) u87 87),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2115,(R (R Z5677 u102 102) u120 120),Z2115,Z2115⟩,⟨(R u113 Z2946 113),Z6667,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4110 u76 76) u120 120),(R (R Z7600 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1411 32),(R (R Z5099 u87 87) u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2340,(R (R Z5815 u102 102) u120 120),Z2340,Z2340⟩,⟨(R Z3121 u108 108),Z6829,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z735 15),Z4646,Z7710,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5244 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2501 u108 108),(R Z6102 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3254 127),Z7106,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7229 u82 82),(R u65 Z30 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4881,Z7839,(R (R Z1022 u82 82) u88 88)⟩,⟨Z2015,(R Z5416 u120 120),Z2015,Z2015⟩,⟨(R u113 Z2731 113),Z6519,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3816,Z7412,(R (R u70 Z295 70) u102 102)⟩,⟨(R u26 Z1292 26),(R (R Z5022 u76 76) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2144,(R Z5764 u100 100),Z2144,Z2144⟩,⟨Z2992,Z6711,Z2992,Z2992⟩⟩,⟨⟨(R Z587 u44 44),Z4206,Z7642,(R Z587 u44 44)⟩,⟨Z1479,(R Z5157 u102 102),Z1479,Z1479⟩,⟨Z2358,Z5842,Z2358,Z2358⟩,⟨Z3177,Z6854,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z757 79),(R Z4710 u120 120),Z7733,(R u79 Z757 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5287,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2532 113),(R Z6186 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7129,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R Z7250 u82 82),(R u65 Z70 65)⟩,⟨(R u24 Z1080 24),(R (R Z4911 u76 76) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2038,(R (R (R Z5478 u87 87) u102 102) u120 120),Z2038,Z2038⟩,⟨Z2775,Z6563,Z2775,Z2775⟩⟩,⟨⟨(R Z375 u6 6),Z3863,Z7445,(R Z375 u6 6)⟩,⟨(R u26 Z1308 26),(R Z5043 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2181,(R Z5782 u100 100),Z2181,Z2181⟩,⟨(R u63 Z3024 63),(R Z6756 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4302 u120 120),Z7664,(R u79 Z659 79)⟩,⟨(R u32 Z1502 32),Z5176,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2377,(R Z5861 u120 120),Z2377,Z2377⟩,⟨Z3213,Z6881,Z3213,Z3213⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4753 u87 87),Z7758,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,Z5312,Z1817,Z1817⟩,⟨(R u49 Z2549 49),(R Z6223 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7154,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3708,(R (R (R Z7273 u44 44) u82 82) u108 108),Z141⟩,⟨(R u24 Z1186 24),(R Z4935 u76 76),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2065,(R (R Z5506 u87 87) u120 120),Z2065,Z2065⟩,⟨(R u63 Z2815 63),(R (R Z6612 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4022,Z7486,(R u65 Z446 65)⟩,⟨Z1388,Z5069,Z1388,Z1388⟩,⟨(R Z2237 u108 108),(R Z5798 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,(R (R Z6788 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u70 Z708 70),Z4498,Z7687,(R u70 Z708 70)⟩,⟨Z1535,(R Z5205 u120 120),Z1535,Z1535⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3229,(R Z7052 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R Z965 u87 87),Z4795,(R (R Z7782 u44 44) u108 108),(R Z965 u87 87)⟩,⟨Z1885,(R Z5360 u120 120),Z1885,Z1885⟩,⟨(R u113 Z2622 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z7177 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7216 u82 82),(R u1 Z18 1)⟩,⟨(R u24 Z987 24),(R Z4868 u102 102),(R (R Z7825 u44 44) u108 108),(R u24 Z987 24)⟩,⟨Z1936,Z5398,Z1936,Z1936⟩,⟨Z2688,(R (R Z6476 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7336,(R u65 Z233 65)⟩,⟨Z1273,(R Z4986 u76 76),Z1273,Z1273⟩,⟨Z2122,Z5694,Z2122,Z2122⟩,⟨(R u113 Z2955 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4130 u87 87),Z7616,(R u15 Z517 15)⟩,⟨Z1429,Z5123,Z1429,Z1429⟩,⟨Z2345,Z5823,Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6835,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4660,Z7716,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5269 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2505 u108 108),Z6126,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3259 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7235 u82 82),Z35⟩,⟨Z1046,(R Z4886 u120 120),(R (R Z7846 u44 44) u108 108),Z1046⟩,⟨Z2024,(R Z5447 u87 87),Z2024,Z2024⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),Z3827,Z7421,(R (R u70 Z299 70) u102 102)⟩,⟨(R u26 Z1296 26),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2154,(R Z5769 u100 100),Z2154,Z2154⟩,⟨Z3003,Z6738,Z3003,Z3003⟩⟩,⟨⟨(R Z591 u44 44),(R Z4254 u87 87),(R (R Z7647 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1483,(R Z5161 u102 102),Z1483,Z1483⟩,⟨Z2362,(R Z5847 u120 120),Z2362,Z2362⟩,⟨Z3197,(R (R Z6864 u44 44) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4722 u120 120),Z7739,(R u32 (R u15 Z761 15) 32)⟩,⟨Z1771,(R Z5295 u120 120),Z1771,Z1771⟩,⟨(R u113 Z2536 113),(R Z6198 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),Z7133,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R Z7254 u82 82),(R u1 Z102 1)⟩,⟨(R u24 Z1087 24),(R (R Z4918 u76 76) u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2042,(R (R Z5485 u87 87) u120 120),Z2042,Z2042⟩,⟨Z2779,Z6579,Z2779,Z2779⟩⟩,⟨⟨(R u70 Z390 70),Z3874,Z7451,(R u70 Z390 70)⟩,⟨Z1341,(R Z5052 u76 76),Z1341,Z1341⟩,⟨(R Z2185 u108 108),(R (R Z5786 u100 100) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3049 127),(R Z6762 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z690,(R Z4322 u87 87),Z7670,Z690⟩,⟨(R u26 Z1507 26),Z5183,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2384,Z5865,Z2384,Z2384⟩,⟨Z3217,(R Z7040 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4765 u120 120),(R (R Z7762 u44 44) u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1824,(R (R Z5318 u87 87) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2569 113),Z6255,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3432,(R (R Z7158 u44 44) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z165,Z3719,(R Z7277 u82 82),Z165⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z4942 u76 76) u100 100),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5610 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6624,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z452 65),Z4036,Z7574,(R u65 Z452 65)⟩,⟨Z1393,(R Z5073 u87 87),Z1393,Z1393⟩,⟨Z2295,(R Z5803 u102 102),Z2295,Z2295⟩,⟨(R Z3096 u44 44),Z6808,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4556 u100 100) u102 102),Z7691,(R u70 Z712 70)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5210 u87 87),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5990,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z970,(R (R Z4803 u87 87) u100 100),(R (R Z7790 u44 44) u108 108),Z970⟩,⟨Z1897,(R Z5375 u100 100),Z1897,Z1897⟩,⟨(R u113 Z2633 113),Z6410,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,(R (R (R Z7183 u44 44) u82 82) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z7220 u82 82),(R u65 Z22 65)⟩,⟨Z1005,(R Z4872 u102 102),Z7829,Z1005⟩,⟨Z2001,(R Z5405 u120 120),Z2001,Z2001⟩,⟨(R (R Z2698 u100 100) u120 120),Z6503,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u70 Z275 70),Z3787,(R (R Z7357 u44 44) u108 108),(R u70 Z275 70)⟩,⟨(R Z1282 u90 90),(R (R (R Z5012 u76 76) u100 100) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2131,(R (R Z5755 u100 100) u102 102),Z2131,Z2131⟩,⟨Z2965,(R (R Z6684 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),Z4164,(R (R Z7625 u44 44) u108 108),(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5137,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2350,Z5827,Z2350,Z2350⟩,⟨(R u127 Z3153 127),Z6841,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4678,(R (R Z7723 u44 44) u108 108),(R u79 Z747 79)⟩,⟨Z1725,(R Z5273 u100 100),Z1725,Z1725⟩,⟨(R u49 Z2524 49),Z6143,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),Z7120,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,(R Z7240 u82 82),(R u1 Z43 1)⟩,⟨(R Z1070 u87 87),Z4894,Z7851,(R Z1070 u87 87)⟩,⟨Z2029,(R (R Z5468 u87 87) u100 100),Z2029,Z2029⟩,⟨Z2750,Z6547,Z2750,Z2750⟩⟩,⟨⟨(R u79 Z328 79),Z3831,Z7432,(R u79 Z328 79)⟩,⟨(R u26 Z1300 26),(R Z5031 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2167,(R Z5773 u100 100),Z2167,Z2167⟩,⟨(R Z3013 u90 90),Z6745,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4282,Z7651,(R u15 Z634 15)⟩,⟨Z1493,Z5166,Z1493,Z1493⟩,⟨Z2366,Z5853,Z2366,Z2366⟩,⟨Z3201,Z6868,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4736 u76 76) u87 87),Z7746,(R u15 Z765 15)⟩,⟨Z1789,(R Z5304 u120 120),Z1789,Z1789⟩,⟨Z2541,(R Z6210 u82 82),Z2541,Z2541⟩,⟨Z3317,(R (R Z7140 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R (R (R Z7260 u44 44) u82 82) u108 108),(R u65 Z117 65)⟩,⟨(R u70 Z1110 70),(R Z4925 u76 76),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2046,(R Z5489 u87 87),Z2046,Z2046⟩,⟨(R Z2801 u120 120),Z6591,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z404 u88 88),Z3880,Z7460,(R Z404 u88 88)⟩,⟨Z1369,Z5060,Z1369,Z1369⟩,⟨Z2189,(R Z5790 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6771,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4350 u87 87),(R (R Z7678 u44 44) u108 108),(R Z695 u6 6)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5188,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2393,Z5871,Z2393,Z2393⟩,⟨Z3221,(R Z7044 u82 82),Z3221,Z3221⟩⟩,⟨⟨Z917,Z4779,Z7768,Z917⟩,⟨Z1831,(R Z5322 u87 87),Z1831,Z1831⟩,⟨(R u113 Z2575 113),Z6298,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,(R (R Z7163 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3742,(R (R (R Z7284 u44 44) u82 82) u108 108),(R (R Z189 u76 76) u100 100)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z4948 u76 76),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2104,(R (R Z5622 u102 102) u120 120),Z2104,Z2104⟩,⟨(R u24 Z2878 24),Z6647,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z472,(R Z4058 u76 76),Z7581,Z472⟩,⟨(R u32 Z1399 32),Z5081,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2326,(R Z5807 u102 102),Z2326,Z2326⟩,⟨Z3106,Z6817,Z3106,Z3106⟩⟩,⟨⟨(R u70 Z717 70),(R Z4576 u100 100),Z7695,(R u70 Z717 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5216 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2454,Z5999,Z2454,Z2454⟩,⟨(R u63 Z3242 63),Z7096,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z974,(R Z4809 u87 87),Z7796,Z974⟩,⟨(R Z1918 u102 102),(R (R Z5379 u100 100) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2645,(R (R Z6430 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3506,(R Z7189 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7225 u82 82),(R u65 Z26 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4877,(R (R Z7833 u44 44) u108 108),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2007,(R Z5412 u120 120),Z2007,Z2007⟩,⟨(R u49 Z2707 49),(R (R Z6514 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u70 Z285 70),Z3799,Z7368,(R u70 Z285 70)⟩,⟨Z1287,(R (R (R Z5018 u76 76) u100 100) u120 120),Z1287,Z1287⟩,⟨Z2136,(R (R Z5759 u100 100) u102 102),Z2136,Z2136⟩,⟨(R u26 Z2978 26),Z6691,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4180 u120 120),Z7632,(R u79 Z557 79)⟩,⟨Z1452,(R Z5152 u100 100),Z1452,Z1452⟩,⟨Z2354,(R Z5832 u120 120),Z2354,Z2354⟩,⟨(R u127 Z3164 127),Z6847,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4696,Z7728,(R u79 Z751 79)⟩,⟨Z1736,(R Z5278 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2528 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),Z7125,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R Z7246 u82 82),(R u65 Z63 65)⟩,⟨(R Z1075 u87 87),(R Z4902 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2033,(R (R Z5472 u87 87) u100 100),Z2033,Z2033⟩,⟨Z2767,Z6555,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z344 79),Z3859,Z7441,(R u79 Z344 79)⟩,⟨(R u26 Z1304 26),(R Z5038 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2171,(R Z5777 u100 100),Z2171,Z2171⟩,⟨(R Z3017 u90 90),(R Z6751 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z648 79),Z4296,Z7658,(R u79 Z648 79)⟩,⟨Z1497,Z5172,Z1497,Z1497⟩,⟨Z2370,(R Z5857 u120 120),Z2370,Z2370⟩,⟨Z3209,(R (R Z6876 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z786 79),(R Z4747 u76 76),Z7752,(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),Z5308,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2545 49),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R (R Z7147 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3699,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u65 Z128 65)⟩,⟨(R u24 Z1130 24),(R Z4931 u76 76),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2050,(R Z5493 u87 87),Z2050,Z2050⟩,⟨(R (R Z2805 u102 102) u120 120),Z6604,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3992 u87 87),Z7472,(R u65 Z434 65)⟩,⟨Z1376,Z5065,Z1376,Z1376⟩,⟨Z2229,(R Z5794 u102 102),Z2229,Z2229⟩,⟨Z3068,Z6782,Z3068,Z3068⟩⟩,⟨⟨Z703,(R Z4366 u87 87),Z7682,Z703⟩,⟨(R u26 Z1517 26),Z5192,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2398 u102 102),(R (R Z5935 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3225,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3225,Z3225⟩⟩,⟨⟨Z951,(R Z4784 u87 87),Z7778,Z951⟩,⟨(R Z1840 u44 44),(R Z5326 u87 87),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2598 49),Z6311,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,Z7168,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3758,(R Z7289 u82 82),(R (R Z193 u76 76) u100 100)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R (R Z4957 u76 76) u87 87) u102 102),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2109,(R Z5647 u120 120),Z2109,Z2109⟩,⟨(R u49 Z2920 49),(R (R Z6656 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z503,(R Z4090 u76 76),Z7590,Z503⟩,⟨(R u32 (R u26 Z1405 26) 32),(R (R Z5092 u87 87) u100 100),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2330,(R (R Z5811 u102 102) u120 120),Z2330,Z2330⟩,⟨Z3115,(R (R Z6824 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4610 u102 102) u120 120),Z7702,(R u15 Z730 15)⟩,⟨Z1659,(R Z5221 u87 87),Z1659,Z1659⟩,⟨(R Z2477 u44 44),Z6014,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3250 127),Z7100,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z978,Z4833,(R (R Z7808 u44 44) u108 108),Z978⟩,⟨Z1923,(R Z5386 u102 102),Z1923,Z1923⟩,⟨Z2664,Z6438,Z2664,Z2664⟩,⟨Z3525,(R Z7193 u82 82),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R Z7200 u82 82),(R u1 Z5 1)⟩,⟨Z984,(R Z4863 u100 100),Z7820,Z984⟩,⟨Z1930,Z5393,Z1930,Z1930⟩,⟨Z2671,Z6466,Z2671,Z2671⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3763,Z7325,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1242 26),(R (R Z4981 u76 76) u100 100),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2116,(R Z5679 u102 102),Z2116,Z2116⟩,⟨(R u113 Z2947 113),(R (R Z6674 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4116 u76 76),Z7604,(R Z510 u90 90)⟩,⟨(R u32 Z1412 32),(R Z5100 u87 87),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2342,Z5817,Z2342,Z2342⟩,⟨(R Z3122 u108 108),Z6830,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4652,(R (R Z7713 u44 44) u108 108),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5250,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2502 u108 108),(R Z6103 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3255 127),Z7107,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7231 u82 82),(R u65 Z31 65)⟩,⟨Z1023,Z4882,(R (R Z7843 u44 44) u108 108),Z1023⟩,⟨Z2016,(R (R Z5433 u87 87) u100 100),Z2016,Z2016⟩,⟨(R u113 Z2732 113),Z6522,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z3817,Z7416,(R (R u70 Z296 70) u102 102)⟩,⟨(R u26 Z1293 26),(R (R Z5023 u76 76) u102 102),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2145,(R (R Z5765 u100 100) u120 120),Z2145,Z2145⟩,⟨Z2994,(R Z6731 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R Z588 u44 44),(R Z4220 u102 102),Z7643,(R Z588 u44 44)⟩,⟨Z1480,(R Z5158 u102 102),Z1480,Z1480⟩,⟨Z2359,Z5843,Z2359,Z2359⟩,⟨Z3182,(R (R Z6858 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z758,Z4714,Z7734,Z758⟩,⟨(R Z1763 u102 102),Z5288,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2533 113),(R Z6187 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),Z7130,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z88,Z3670,(R Z7251 u82 82),Z88⟩,⟨Z1081,(R (R Z4912 u76 76) u102 102),Z1081,Z1081⟩,⟨Z2039,(R (R Z5479 u87 87) u102 102),Z2039,Z2039⟩,⟨Z2776,Z6566,Z2776,Z2776⟩⟩,⟨⟨(R u70 Z380 70),Z3864,Z7446,(R u70 Z380 70)⟩,⟨(R u26 Z1310 26),(R (R Z5048 u76 76) u120 120),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2182,(R (R Z5783 u100 100) u120 120),Z2182,Z2182⟩,⟨(R u63 Z3025 63),(R Z6757 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4303 u120 120),Z7665,(R u79 Z660 79)⟩,⟨(R u32 Z1503 32),Z5177,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2378,Z5862,Z2378,Z2378⟩,⟨Z3214,Z6882,Z3214,Z3214⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4760,(R (R Z7759 u44 44) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1819,(R Z5314 u87 87),Z1819,Z1819⟩,⟨(R u49 Z2550 49),(R Z6226 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,Z7155,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,Z3710,(R Z7274 u82 82),Z159⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z4936 u76 76),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5507 u87 87) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u63 Z2826 63),Z6615,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4024,Z7567,(R u65 Z447 65)⟩,⟨Z1389,(R Z5070 u120 120),Z1389,Z1389⟩,⟨(R Z2238 u108 108),(R (R Z5799 u102 102) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,Z6790,Z3093,Z3093⟩⟩,⟨⟨Z709,(R Z4502 u120 120),Z7688,Z709⟩,⟨Z1536,Z5206,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5970,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3232 63),Z7061,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z966 u87 87),(R Z4796 u120 120),(R (R Z7787 u44 44) u108 108),(R Z966 u87 87)⟩,⟨Z1892,Z5362,Z1892,Z1892⟩,⟨(R u113 Z2623 113),(R (R Z6332 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z7178 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R Z7217 u82 82),(R u65 Z19 65)⟩,⟨(R u24 Z988 24),(R Z4869 u102 102),(R (R Z7826 u44 44) u108 108),(R u24 Z988 24)⟩,⟨Z1938,Z5399,Z1938,Z1938⟩,⟨(R (R Z2694 u100 100) u120 120),Z6487,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R (R Z7338 u44 44) u108 108),(R u65 Z237 65)⟩,⟨Z1274,(R Z4987 u76 76),Z1274,Z1274⟩,⟨Z2125,(R Z5702 u120 120),Z2125,Z2125⟩,⟨(R u113 Z2956 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4142,Z7617,(R u15 Z518 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5128 u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2347,Z5824,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6836,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4664 u120 120),Z7717,(R u79 Z744 79)⟩,⟨Z1712,(R Z5270 u100 100),Z1712,Z1712⟩,⟨(R u49 Z2510 49),Z6130,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),Z7116,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R Z7236 u82 82),(R u1 Z37 1)⟩,⟨Z1048,(R Z4891 u120 120),(R (R Z7847 u44 44) u108 108),Z1048⟩,⟨Z2025,(R (R Z5451 u87 87) u120 120),Z2025,Z2025⟩,⟨(R u113 Z2743 113),Z6543,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3828,Z7422,(R u15 Z315 15)⟩,⟨(R u26 Z1297 26),(R (R Z5027 u76 76) u102 102),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2155,(R Z5770 u100 100),Z2155,Z2155⟩,⟨Z3005,Z6741,Z3005,Z3005⟩⟩,⟨⟨Z618,(R Z4256 u87 87),Z7648,Z618⟩,⟨Z1490,(R (R Z5162 u102 102) u120 120),Z1490,Z1490⟩,⟨Z2363,Z5849,Z2363,Z2363⟩,⟨Z3198,Z6865,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z762 15),(R Z4728 u120 120),Z7740,(R u15 Z762 15)⟩,⟨Z1786,Z5297,Z1786,Z1786⟩,⟨(R u113 Z2537 113),(R Z6202 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),Z7134,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R Z7255 u82 82),(R u1 Z104 1)⟩,⟨(R u24 Z1089 24),(R Z4919 u76 76),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2043,(R Z5486 u87 87),Z2043,Z2043⟩,⟨Z2788,(R (R Z6582 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u70 Z392 70),Z3875,Z7453,(R u70 Z392 70)⟩,⟨Z1343,(R Z5053 u76 76),Z1343,Z1343⟩,⟨(R Z2186 u108 108),(R (R Z5787 u100 100) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3050 127),(R Z6763 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z4330 u87 87) u100 100),Z7671,(R Z692 u6 6)⟩,⟨Z1510,(R Z5184 u120 120),Z1510,Z1510⟩,⟨Z2386,(R Z5866 u120 120),Z2386,Z2386⟩,⟨Z3218,(R Z7041 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4769 u87 87),Z7765,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1825,(R Z5319 u87 87),Z1825,Z1825⟩,⟨(R u113 Z2570 113),Z6271,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3433,Z7159,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z173,Z3733,(R (R (R Z7278 u44 44) u82 82) u108 108),Z173⟩,⟨(R u24 Z1192 24),(R Z4944 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5613 u100 100),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2871,Z6631,Z2871,Z2871⟩⟩,⟨⟨Z455,(R Z4038 u120 120),Z7576,Z455⟩,⟨Z1394,Z5076,Z1394,Z1394⟩,⟨Z2300,(R (R Z5804 u102 102) u120 120),Z2300,Z2300⟩,⟨(R Z3097 u44 44),Z6811,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4564 u100 100),(R (R Z7692 u44 44) u108 108),(R u70 Z714 70)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5212 u87 87) u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5991,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z7080,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4804 u87 87) u102 102),Z7793,(R u24 Z971 24)⟩,⟨Z1911,(R Z5376 u100 100),Z1911,Z1911⟩,⟨(R u113 Z2634 113),Z6414,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z7185 u82 82),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R (R (R Z7222 u44 44) u82 82) u108 108),(R u65 Z23 65)⟩,⟨Z1006,(R (R Z4873 u102 102) u120 120),Z7830,Z1006⟩,⟨Z2002,Z5406,Z2002,Z2002⟩,⟨(R (R Z2699 u100 100) u120 120),Z6506,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u70 Z276 70),Z3793,Z7360,(R u70 Z276 70)⟩,⟨(R Z1283 u90 90),(R (R Z5013 u76 76) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2133,(R (R Z5756 u100 100) u102 102),Z2133,Z2133⟩,⟨(R u26 Z2969 26),(R (R Z6686 u44 44) u108 108),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4174,(R (R Z7626 u44 44) u108 108),(R u79 Z551 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5148 u100 100) u102 102),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2351,(R Z5829 u120 120),Z2351,Z2351⟩,⟨(R u127 Z3154 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4680,(R (R Z7724 u44 44) u108 108),(R u79 Z748 79)⟩,⟨Z1727,(R (R Z5274 u100 100) u120 120),Z1727,Z1727⟩,⟨(R u113 Z2525 113),Z6147,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z7121,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,(R Z7241 u82 82),(R u1 Z44 1)⟩,⟨(R Z1071 u87 87),(R Z4895 u120 120),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨Z2030,(R (R Z5469 u87 87) u100 100),Z2030,Z2030⟩,⟨Z2753,(R (R Z6550 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z331 79),Z3848,Z7434,(R u79 Z331 79)⟩,⟨(R u26 Z1301 26),(R Z5032 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2168,(R Z5774 u100 100),Z2168,Z2168⟩,⟨(R Z3014 u90 90),Z6747,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),Z4286,Z7653,(R u79 Z645 79)⟩,⟨Z1494,Z5167,Z1494,Z1494⟩,⟨Z2367,(R Z5854 u120 120),Z2367,Z2367⟩,⟨Z3202,(R (R Z6869 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4744 u76 76),(R (R Z7749 u44 44) u108 108),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1791,Z5305,Z1791,Z1791⟩,⟨(R u49 Z2542 49),(R Z6211 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z7141,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R Z7263 u82 82),(R u65 Z118 65)⟩,⟨(R u70 Z1112 70),(R (R Z4927 u76 76) u100 100),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2047,(R Z5490 u87 87),Z2047,Z2047⟩,⟨(R (R Z2802 u102 102) u120 120),Z6595,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z406,Z3881,Z7467,Z406⟩,⟨Z1370,Z5061,Z1370,Z1370⟩,⟨(R Z2211 u44 44),(R Z5791 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3061 127),(R (R Z6774 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4354 u87 87),(R (R Z7679 u44 44) u108 108),(R Z696 u6 6)⟩,⟨(R u32 Z1514 32),Z5189,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R Z2395 u102 102),Z5883,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3222,(R Z7045 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z938,Z4780,(R (R Z7771 u44 44) u108 108),Z938⟩,⟨Z1834,(R Z5323 u87 87),Z1834,Z1834⟩,⟨(R Z2593 u82 82),Z6302,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3452,(R (R Z7164 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3745,(R (R (R Z7285 u44 44) u82 82) u108 108),(R Z190 u100 100)⟩,⟨(R u24 Z1198 24),(R (R Z4949 u76 76) u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2105,(R Z5635 u120 120),Z2105,Z2105⟩,⟨Z2880,Z6648,Z2880,Z2880⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4062 u76 76) u87 87),(R (R Z7583 u44 44) u108 108),(R u26 Z475 26)⟩,⟨(R u32 Z1400 32),(R Z5085 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2327,(R (R Z5808 u102 102) u120 120),Z2327,Z2327⟩,⟨Z3108,Z6819,Z3108,Z3108⟩⟩,⟨⟨Z720,(R (R Z4578 u100 100) u120 120),Z7696,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5218 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2468,Z6006,Z2468,Z2468⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7097,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4810 u87 87) u120 120),(R (R Z7798 u44 44) u108 108),(R u24 Z975 24)⟩,⟨(R Z1919 u102 102),(R Z5380 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2647,(R (R Z6431 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3517,(R Z7190 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7226 u82 82),(R u65 Z27 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4878,(R (R Z7834 u44 44) u108 108),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2009,Z5413,Z2009,Z2009⟩,⟨(R u49 Z2718 49),(R (R Z6515 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u70 Z287 70),Z3810,(R (R Z7378 u44 44) u108 108),(R u70 Z287 70)⟩,⟨(R u26 Z1289 26),(R (R Z5019 u76 76) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2141,(R (R Z5760 u100 100) u102 102),Z2141,Z2141⟩,⟨(R u26 Z2981 26),Z6695,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z562 u76 76),Z4186,Z7636,(R Z562 u76 76)⟩,⟨(R Z1470 u31 31),(R Z5153 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2355,(R Z5835 u120 120),Z2355,Z2355⟩,⟨(R u127 Z3165 127),Z6849,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4700 u120 120),Z7729,(R u79 Z752 79)⟩,⟨Z1737,(R Z5281 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2529 113),Z6163,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7126,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R Z7247 u82 82),(R u65 Z65 65)⟩,⟨Z1076,(R Z4904 u76 76),Z1076,Z1076⟩,⟨Z2035,(R (R Z5474 u87 87) u102 102),Z2035,Z2035⟩,⟨Z2768,Z6558,Z2768,Z2768⟩⟩,⟨⟨(R Z349 u87 87),Z3860,Z7442,(R Z349 u87 87)⟩,⟨(R u26 Z1305 26),(R (R Z5039 u76 76) u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2172,(R Z5779 u100 100),Z2172,Z2172⟩,⟨Z3018,(R Z6752 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),Z4298,Z7660,(R u79 Z656 79)⟩,⟨Z1499,Z5173,Z1499,Z1499⟩,⟨Z2371,Z5858,Z2371,Z2371⟩,⟨Z3210,(R (R Z6877 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4748 u76 76) u120 120),Z7753,(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),Z5309,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2546 49),(R Z6218 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,Z7148,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,(R Z7268 u82 82),(R u65 Z129 65)⟩,⟨(R u24 Z1132 24),(R Z4932 u76 76),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2051,(R (R Z5496 u87 87) u120 120),Z2051,Z2051⟩,⟨Z2806,Z6607,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z4002,(R (R Z7480 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1377,Z5066,Z1377,Z1377⟩,⟨Z2230,(R Z5795 u102 102),Z2230,Z2230⟩,⟨Z3071,Z6783,Z3071,Z3071⟩⟩,⟨⟨Z704,Z4454,Z7683,Z704⟩,⟨(R u26 Z1518 26),(R Z5193 u87 87),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R Z2399 u102 102),Z5947,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3226,(R Z7049 u82 82),Z3226,Z3226⟩⟩,⟨⟨Z952,(R Z4790 u102 102),Z7779,Z952⟩,⟨(R Z1844 u44 44),(R Z5349 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2610 49),Z6323,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,Z7169,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z194,Z3759,(R Z7290 u82 82),Z194⟩,⟨(R u24 Z1205 24),(R (R Z4959 u76 76) u87 87),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2110,Z5649,Z2110,Z2110⟩,⟨(R u49 Z2932 49),Z6659,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4104 u76 76),(R (R Z7592 u44 44) u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R Z5093 u87 87) u102 102),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2331,(R Z5812 u102 102),Z2331,Z2331⟩,⟨(R Z3118 u108 108),Z6826,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z731 15),Z4622,Z7705,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5238 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,Z6015,Z2478,Z2478⟩,⟨(R u127 Z3251 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z980,(R Z4835 u120 120),(R (R Z7809 u44 44) u108 108),Z980⟩,⟨Z1925,(R (R Z5387 u102 102) u120 120),Z1925,Z1925⟩,⟨Z2666,Z6442,Z2666,Z2666⟩,⟨Z3536,(R Z7194 u82 82),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R Z7201 u82 82),(R u1 Z6 1)⟩,⟨Z985,(R Z4864 u100 100),(R (R Z7823 u44 44) u108 108),Z985⟩,⟨Z1932,(R Z5394 u120 120),Z1932,Z1932⟩,⟨Z2673,(R (R Z6474 u44 44) u108 108),Z2673,Z2673⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3764,(R (R Z7327 u44 44) u108 108),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1251,(R (R Z4982 u76 76) u102 102),Z1251,Z1251⟩,⟨Z2119,Z5688,Z2119,Z2119⟩,⟨(R u113 Z2952 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4121,(R (R Z7613 u44 44) u108 108),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1413 32),(R Z5101 u87 87),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2343,Z5818,Z2343,Z2343⟩,⟨(R Z3123 u108 108),Z6832,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4656,Z7714,(R (R u15 Z741 15) u31 31)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5255 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2503 u108 108),Z6110,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3256 127),Z7108,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R (R (R Z7233 u44 44) u82 82) u108 108),(R u65 Z32 65)⟩,⟨Z1025,Z4883,(R (R Z7844 u44 44) u108 108),Z1025⟩,⟨Z2019,(R (R Z5434 u87 87) u102 102),Z2019,Z2019⟩,⟨(R u113 Z2733 113),Z6527,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),Z3823,(R (R Z7418 u44 44) u108 108),(R (R u70 Z297 70) u102 102)⟩,⟨(R u26 Z1294 26),(R (R Z5024 u76 76) u102 102),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2146,(R Z5767 u100 100),Z2146,Z2146⟩,⟨Z2997,Z6735,Z2997,Z2997⟩⟩,⟨⟨(R Z589 u44 44),(R Z4242 u120 120),Z7644,(R Z589 u44 44)⟩,⟨Z1481,(R Z5159 u102 102),Z1481,Z1481⟩,⟨Z2360,(R Z5844 u120 120),Z2360,Z2360⟩,⟨Z3194,Z6860,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z759 15),Z4716,(R (R Z7736 u44 44) u108 108),(R u15 Z759 15)⟩,⟨Z1765,(R Z5289 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z6190 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7131,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R (R (R Z7252 u44 44) u82 82) u108 108),(R u1 Z91 1)⟩,⟨Z1083,(R Z4915 u76 76),Z1083,Z1083⟩,⟨Z2040,(R (R Z5480 u87 87) u102 102),Z2040,Z2040⟩,⟨Z2777,Z6570,Z2777,Z2777⟩⟩,⟨⟨(R u70 Z383 70),Z3866,(R (R Z7448 u44 44) u108 108),(R u70 Z383 70)⟩,⟨(R u26 Z1312 26),(R Z5049 u76 76),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2183 u108 108),(R Z5784 u100 100),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z669,(R Z4304 u120 120),(R (R Z7668 u44 44) u108 108),Z669⟩,⟨(R u32 Z1504 32),Z5178,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2380,(R Z5863 u120 120),Z2380,Z2380⟩,⟨Z3215,(R Z7037 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4761,(R (R Z7760 u44 44) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,(R Z5315 u87 87),Z1821,Z1821⟩,⟨(R u49 Z2551 49),(R Z6227 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,Z7156,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z162,Z3715,(R Z7275 u82 82),Z162⟩,⟨(R u24 Z1189 24),(R (R Z4937 u76 76) u87 87),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5589 u102 102),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z2846 127),Z6619,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4032,Z7571,(R u65 Z449 65)⟩,⟨Z1390,Z5071,Z1390,Z1390⟩,⟨(R Z2240 u108 108),(R Z5801 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3094 u44 44),Z6791,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z710,Z4510,Z7689,Z710⟩,⟨Z1546,Z5207,Z1546,Z1546⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5978,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z7063 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z967,(R Z4800 u87 87),(R (R Z7788 u44 44) u108 108),Z967⟩,⟨Z1893,(R (R Z5373 u100 100) u102 102),Z1893,Z1893⟩,⟨(R u113 Z2624 113),Z6402,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,(R Z7180 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7218 u82 82),(R u65 Z20 65)⟩,⟨(R u24 Z989 24),(R Z4870 u102 102),Z7827,(R u24 Z989 24)⟩,⟨Z1941,(R Z5400 u120 120),Z1941,Z1941⟩,⟨(R Z2695 u120 120),Z6494,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,Z7350,(R u65 Z238 65)⟩,⟨Z1277,(R (R Z4988 u76 76) u120 120),Z1277,Z1277⟩,⟨Z2128,(R (R Z5753 u100 100) u102 102),Z2128,Z2128⟩,⟨(R u113 Z2958 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4152 u100 100),(R (R Z7623 u44 44) u108 108),(R u15 Z519 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5131,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2348,(R Z5825 u120 120),Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z6839,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4668,(R (R Z7718 u44 44) u108 108),(R u79 Z745 79)⟩,⟨Z1723,(R Z5271 u100 100),Z1723,Z1723⟩,⟨(R u49 Z2511 49),Z6131,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),Z7117,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R Z7237 u82 82),(R u1 Z38 1)⟩,⟨Z1057,Z4892,(R (R Z7848 u44 44) u108 108),Z1057⟩,⟨Z2027,(R (R (R Z5464 u87 87) u100 100) u102 102),Z2027,Z2027⟩,⟨(R u113 Z2744 113),Z6544,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3829,Z7427,(R u15 Z318 15)⟩,⟨(R u26 Z1298 26),(R (R Z5028 u76 76) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2156,(R (R Z5771 u100 100) u120 120),Z2156,Z2156⟩,⟨Z3008,(R (R Z6743 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z621 15),Z4266,Z7649,(R u15 Z621 15)⟩,⟨Z1491,(R Z5163 u102 102),Z1491,Z1491⟩,⟨Z2364,(R Z5850 u120 120),Z2364,Z2364⟩,⟨Z3199,Z6866,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z763 15),Z4732,Z7741,(R u15 Z763 15)⟩,⟨Z1787,(R Z5300 u120 120),Z1787,Z1787⟩,⟨(R u113 Z2538 113),(R Z6203 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3296 127),Z7135,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R Z7256 u82 82),(R u65 Z115 65)⟩,⟨(R u24 Z1091 24),(R Z4921 u76 76),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2044,(R Z5487 u87 87),Z2044,Z2044⟩,⟨Z2797,(R (R Z6583 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u70 Z394 70),Z3878,(R (R Z7456 u44 44) u108 108),(R u70 Z394 70)⟩,⟨(R Z1364 u31 31),(R (R Z5054 u76 76) u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2187,(R Z5788 u100 100),Z2187,Z2187⟩,⟨(R u127 Z3051 127),Z6768,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4332 u87 87) u100 100),Z7672,(R Z693 u6 6)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5186,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2387,(R Z5869 u120 120),Z2387,Z2387⟩,⟨Z3219,(R Z7042 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4774 u100 100),Z7766,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1828,(R Z5320 u87 87),Z1828,Z1828⟩,⟨(R u113 Z2572 113),(R (R Z6274 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,Z7160,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z179,Z3735,(R Z7279 u82 82),Z179⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z4945 u76 76),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2083,(R (R Z5614 u100 100) u120 120),Z2083,Z2083⟩,⟨(R u24 Z2872 24),(R (R Z6635 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z459,(R Z4040 u120 120),Z7577,Z459⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z5078 u100 100),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2318,(R Z5805 u102 102),Z2318,Z2318⟩,⟨Z3099,(R (R Z6813 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u70 Z715 70),(R Z4570 u100 100),Z7693,(R u70 Z715 70)⟩,⟨(R Z1550 u96 96),(R (R Z5213 u87 87) u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5994,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),Z7081,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z972,(R Z4806 u87 87),Z7794,Z972⟩,⟨Z1912,(R Z5377 u100 100),Z1912,Z1912⟩,⟨(R u113 Z2635 113),Z6422,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,(R Z7186 u82 82),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7223 u82 82),(R u65 Z24 65)⟩,⟨Z1016,(R Z4875 u102 102),Z7831,Z1016⟩,⟨Z2004,Z5408,Z2004,Z2004⟩,⟨Z2700,Z6507,Z2700,Z2700⟩⟩,⟨⟨(R u70 Z281 70),Z3794,Z7362,(R u70 Z281 70)⟩,⟨(R Z1285 u90 90),(R (R Z5014 u76 76) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2134,(R (R Z5757 u100 100) u102 102),Z2134,Z2134⟩,⟨(R u26 Z2972 26),(R (R Z6687 u44 44) u108 108),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4176,Z7629,(R u79 Z555 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5149 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2352,Z5830,Z2352,Z2352⟩,⟨(R u127 Z3162 127),Z6845,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4684 u120 120),(R (R Z7725 u44 44) u108 108),(R u79 Z749 79)⟩,⟨Z1733,(R Z5276 u100 100),Z1733,Z1733⟩,⟨(R u113 Z2526 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R (R (R Z7243 u44 44) u82 82) u108 108),(R u1 Z45 1)⟩,⟨(R Z1072 u87 87),(R Z4898 u120 120),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2031,(R (R (R Z5470 u87 87) u100 100) u120 120),Z2031,Z2031⟩,⟨Z2756,(R (R Z6551 u44 44) u108 108),Z2756,Z2756⟩⟩,⟨⟨(R u79 Z335 79),Z3854,Z7437,(R u79 Z335 79)⟩,⟨(R u26 Z1302 26),(R (R Z5033 u76 76) u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2169,(R Z5775 u100 100),Z2169,Z2169⟩,⟨(R Z3015 u90 90),(R Z6748 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),Z4288,(R (R Z7655 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1495,Z5168,Z1495,Z1495⟩,⟨Z2368,Z5855,Z2368,Z2368⟩,⟨Z3203,(R (R Z6874 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z767 15),(R Z4745 u76 76),Z7750,(R u15 Z767 15)⟩,⟨Z1808,Z5306,Z1808,Z1808⟩,⟨(R u49 Z2543 49),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z7144,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R Z7264 u82 82),(R u65 Z126 65)⟩,⟨(R u70 Z1122 70),(R (R Z4928 u76 76) u102 102),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2048,(R (R Z5491 u87 87) u120 120),Z2048,Z2048⟩,⟨(R (R Z2803 u102 102) u120 120),Z6598,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3962 u120 120),(R (R Z7469 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1371,(R Z5063 u100 100),Z1371,Z1371⟩,⟨(R Z2212 u44 44),(R Z5792 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),Z6776,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4358 u87 87) u120 120),(R (R Z7680 u44 44) u108 108),(R Z697 u6 6)⟩,⟨(R u32 Z1515 32),(R Z5190 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R Z2396 u102 102),Z5911,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3223,(R Z7046 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z940,(R Z4781 u120 120),Z7774,Z940⟩,⟨Z1837,(R (R Z5324 u87 87) u120 120),Z1837,Z1837⟩,⟨Z2594,Z6306,Z2594,Z2594⟩,⟨Z3454,(R (R Z7165 u44 44) u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3746,(R (R (R Z7286 u44 44) u82 82) u108 108),(R (R Z191 u76 76) u100 100)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z4950 u76 76),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2107,Z5639,Z2107,Z2107⟩,⟨Z2912,Z6650,Z2912,Z2912⟩⟩,⟨⟨(R u26 Z478 26),(R Z4070 u76 76),Z7585,(R u26 Z478 26)⟩,⟨(R u32 Z1401 32),Z5087,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2328,(R Z5809 u102 102),Z2328,Z2328⟩,⟨Z3110,Z6820,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4580 u100 100) u120 120),Z7698,(R u15 Z726 15)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z5219 u87 87) u120 120),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2475 u44 44),Z6007,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3248 127),Z7098,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u24 Z976 24),(R Z4811 u87 87),Z7799,(R u24 Z976 24)⟩,⟨(R Z1920 u102 102),(R Z5382 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2655,(R (R Z6432 u44 44) u108 108),Z2655,Z2655⟩,⟨Z3519,(R Z7191 u82 82),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7227 u82 82),(R u65 Z28 65)⟩,⟨(R Z1020 u82 82),Z4879,(R (R Z7835 u44 44) u108 108),(R Z1020 u82 82)⟩,⟨Z2010,Z5414,Z2010,Z2010⟩,⟨(R u49 Z2719 49),(R (R Z6516 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u70 Z290 70),Z3811,(R (R Z7389 u44 44) u108 108),(R u70 Z290 70)⟩,⟨(R u26 Z1290 26),(R (R Z5020 u76 76) u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2142,(R Z5761 u100 100),Z2142,Z2142⟩,⟨(R u26 Z2984 26),Z6703,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z579,(R Z4194 u87 87),(R (R Z7638 u44 44) u108 108),Z579⟩,⟨(R Z1471 u31 31),(R (R Z5154 u100 100) u120 120),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2356,(R Z5836 u120 120),Z2356,Z2356⟩,⟨(R u127 Z3166 127),(R (R Z6851 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4704,Z7730,(R u79 Z754 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5282 u102 102) u120 120),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2530 113),(R Z6174 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),Z7127,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3663,(R Z7248 u82 82),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z1077 24),(R Z4905 u76 76),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2036,(R (R Z5476 u87 87) u102 102),Z2036,Z2036⟩,⟨Z2769,Z6559,Z2769,Z2769⟩⟩,⟨⟨Z353,Z3861,Z7443,Z353⟩,⟨(R u26 Z1306 26),(R Z5040 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2179,(R (R Z5780 u100 100) u120 120),Z2179,Z2179⟩,⟨(R u63 Z3019 63),(R Z6753 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4300,(R (R Z7662 u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1500,Z5174,Z1500,Z1500⟩,⟨Z2373,Z5859,Z2373,Z2373⟩,⟨Z3211,Z6878,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z793 79),(R Z4749 u76 76),(R (R Z7754 u44 44) u108 108),(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),(R Z5310 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2547 49),(R Z6219 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z7150,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3703,(R Z7270 u82 82),(R u65 Z130 65)⟩,⟨(R Z1155 u31 31),(R Z4933 u76 76),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2052,(R (R Z5503 u87 87) u120 120),Z2052,Z2052⟩,⟨(R u63 Z2808 63),(R (R Z6610 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4010 u100 100),(R (R Z7481 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1381,Z5067,Z1381,Z1381⟩,⟨Z2235,(R Z5796 u102 102),Z2235,Z2235⟩,⟨Z3073,Z6785,Z3073,Z3073⟩⟩,⟨⟨(R u70 Z705 70),Z4456,Z7684,(R u70 Z705 70)⟩,⟨(R u26 Z1519 26),Z5196,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2400 u102 102),Z5959,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3227,(R Z7050 u82 82),Z3227,Z3227⟩⟩,⟨⟨Z963,Z4793,Z7780,Z963⟩,⟨Z1871,Z5350,Z1871,Z1871⟩,⟨Z2619,Z6327,Z2619,Z2619⟩,⟨Z3467,Z7170,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3760,(R Z7292 u82 82),(R u1 Z213 1)⟩,⟨Z1235,(R (R Z4962 u76 76) u87 87),Z1235,Z1235⟩,⟨Z2112,(R (R Z5669 u100 100) u120 120),Z2112,Z2112⟩,⟨(R u113 Z2940 113),Z6663,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4106 u76 76),Z7594,(R Z507 u76 76)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z5095 u87 87),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2338,(R Z5813 u102 102),Z2338,Z2338⟩,⟨Z3119,Z6827,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z732 15),Z4626,(R (R Z7707 u44 44) u108 108),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5240,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2479 u44 44),Z6019,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3252 127),Z7104,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u24 Z981 24),(R Z4846 u120 120),(R (R Z7810 u44 44) u108 108),(R u24 Z981 24)⟩,⟨Z1926,(R Z5388 u102 102),Z1926,Z1926⟩,⟨Z2667,Z6446,Z2667,Z2667⟩,⟨Z3545,(R Z7195 u82 82),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36710 ok36710)
