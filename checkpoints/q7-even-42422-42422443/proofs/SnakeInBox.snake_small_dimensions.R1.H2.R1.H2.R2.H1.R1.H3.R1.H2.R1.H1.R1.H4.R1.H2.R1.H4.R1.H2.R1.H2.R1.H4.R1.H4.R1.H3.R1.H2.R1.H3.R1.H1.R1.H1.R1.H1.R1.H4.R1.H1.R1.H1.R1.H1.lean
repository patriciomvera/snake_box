import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s37265 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 6789167521225479897124) (lf 57349)) (node (lf 30239724216359) (lf 327704) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519692063694914) (lf 1638484) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255332403) (lf 134153572704324) (lf 8255332403) (lf 8255332403))) (node (node (lf 79174032212100) (lf 13086916632) (lf 8707691956389057855526) (lf 79174032212100)) (node (lf 1466419) (lf 138552156323864) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429617172) (lf 981883680853753908) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 8389615675) (lf 1098969577670623240) (lf 8389615675) (lf 8389615675))) (node (node (lf 46731190542357) (lf 107214598209590) (lf 1062947375842918450) (lf 46731190542357)) (node (lf 135801968320663) (lf 1080973872201596956) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353229) (lf 9298276011418640646208) (lf 16980353229) (lf 16980353229)) (node (lf 17249018097) (lf 1062939679260966924) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736230924) (lf 702640709391581200) (lf 1098997069488259140) (lf 85837127663781805736230924)) (node (lf 516151) (lf 136352864600104) (lf 516151) (lf 516151)) (node (lf 66528037642281) (lf 105014500835340) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326251) (lf 7231871355800711905300) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597575) (lf 3195245) (lf 828752498369429540) (lf 1597575)) (node (lf 22542605918217) (lf 1671192) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 14362001492) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104933028069) (lf 16375414879) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 112163273539612) (lf 8707836071577133973542) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 85767544438812) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108004270019068054) (lf 927853685638807606) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14020102025499227553852) (lf 7969822176946659196936) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1677910035) (lf 112163273834560) (lf 8707746009480191049784) (lf 1677910035)) (node (lf 66524279136281) (lf 9298239962830412316700) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 138551887888468) (lf 843877) (lf 843877)) (node (lf 3457287) (lf 882806686598234124) (lf 3457287) (lf 3457287))) (node (node (lf 188431) (lf 963849490866176016) (lf 8707836095766389784658) (lf 188431)) (node (lf 581699) (lf 98967723868206) (lf 581699) (lf 581699)) (node (lf 16846250187) (lf 860288694903832612) (lf 16846250187) (lf 16846250187)) (node (lf 3391803) (lf 7305739396888977145876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 8707745998485074772004) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 1135006070465789976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130855776862350) (lf 112161863663662) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712130775) (lf 6051198663690790535176) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 136350381572136) (lf 8707691958588081111082) (lf 11745239183)) (node (lf 11363464596172608782356) (lf 119857237147676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51133398278219) (lf 1117004870257147962) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139548161054703836) (lf 7748524298456525225992) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84626873552489231146975240) (lf 113263389466702) (lf 990893080071340088) (lf 84626873552489231146975240)) (node (lf 136351858475188) (lf 109962840096808) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990891) (lf 136353133035604) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 990899676335603724) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 900818891184701456) (lf 2214830097) (lf 2214830097)) (node (lf 1026932878649893058) (lf 117659824472116) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9298240007368016167116) (lf 972882534013272102) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260741) (lf 882786897804951572) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 6789167522324991524902) (lf 11208302727)) (node (lf 11745419407) (lf 1116998268757737496) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 109963243061300) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554777) (lf 7231862342004387381256) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3422724115) (lf 14631067738) (lf 7969822200036403380274) (lf 3422724115)) (node (lf 1098979476296204436) (lf 918836589034422300) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 990912328639266970) (lf 981896881838440512) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2056383) (lf 81367887151116) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 119859854393428) (lf 115455700910140) (lf 12550627475)) (node (lf 1126004372998013082) (lf 864793387331960872) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443547845) (lf 9298122896727891165262) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 6125057704176870785044) (lf 3195173) (lf 3195173))) (node (node (lf 1368227) (lf 981896878617214992) (lf 1368227) (lf 1368227)) (node (lf 118211393151111) (lf 13691732026) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911055) (lf 972882535221231672) (lf 16040911055) (lf 16040911055)) (node (lf 3342673) (lf 8707854076080038838292) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 90119) (lf 3277149) (lf 6789203550022498926628) (lf 90119)) (node (lf 88859811120685952419553314) (lf 13422100504) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120410416455883) (lf 16644636792) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846332147) (lf 134153975357514) (lf 16846332147) (lf 16846332147))) (node (node (lf 109960827576454) (lf 136350381572120) (lf 972868784883204134) (lf 109960827576454)) (node (lf 63225878454323) (lf 1117005965339246616) (lf 63225878454323) (lf 63225878454323)) (node (lf 103367511432038939215151126) (lf 9298122882434240004148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 7748398197666958622728) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980732527781374738436) (lf 1135014320695902262) (lf 891813885987225656) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 963882480913006620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135028616763637916) (lf 119860459274330) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17248952513) (lf 882796790993436684) (lf 17248952513) (lf 17248952513))) (node (node (lf 990879889489084564) (lf 900805697044971536) (lf 1099008064604700740) (lf 990879889489084564)) (node (lf 1564855) (lf 117661435084840) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 115461539381260) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 6789167512429386874900) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3285391) (lf 891802890870947876) (lf 1335443)) (node (lf 57727112241161) (lf 14630469656) (lf 57727112241161) (lf 57727112241161)) (node (lf 129757137707210) (lf 16912449620) (lf 129757137707210) (lf 129757137707210)) (node (lf 1135043461982863588) (lf 738665108095467528) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887580933094851559428) (lf 981891931620196380) (lf 134151559512102) (lf 9887580933094851559428)) (node (lf 1482805) (lf 1116978477548240924) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 1117004869988712502) (lf 66526426882133) (lf 66526426882133)) (node (lf 14020102025498287898684) (lf 1098979473275420680) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 5838921751) (lf 1116999922857476160) (lf 891813888269008952) (lf 5838921751)) (node (lf 31339638497305) (lf 12214255656) (lf 31339638497305) (lf 31339638497305)) (node (lf 942183) (lf 1117012567778066522) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 990893079265738764) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 98965710602256) (lf 134154512302162) (lf 1319063)) (node (lf 1630403) (lf 13423198254) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 105014367158308) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 828743702276407316) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 1098989370759266340) (lf 13221568645)) (node (lf 837765199679471754) (lf 963870381587218456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 22549217296) (lf 7084387492795500675124) (lf 22549217296) (lf 22549217296)) (node (lf 16577781975) (lf 666607515668217864) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 12080144436) (lf 1062942977796046890) (lf 11745222791)) (node (lf 99517816152213) (lf 918829991964557340) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608357357895706) (lf 8043744288718243676218) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 8117513223126915891208) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252200188107210760) (lf 119860459233370) (lf 891820483057057852) (lf 84628054252200188107210760)) (node (lf 33539064487979) (lf 109963242799144) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990819) (lf 1117010369023246422) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 134153706717196) (lf 3522841) (lf 3522841))) (node (node (lf 4362346513) (lf 8043591143241168617488) (lf 4362346513) (lf 4362346513)) (node (lf 1026932878448541828) (lf 138550545711156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1135037413930598604) (lf 1062954526560845862) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3211591) (lf 1098987170662236180) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 1135014318145765392) (lf 801731997163995174) (lf 11208417415)) (node (lf 131403384971431) (lf 13422460952) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076883) (lf 1135017069340753972) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956283577) (lf 738665112659066888) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10403094675) (lf 16644595832) (lf 882803388063383602) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 9297996768450533867548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 7896134310629814681664) (lf 1810525) (lf 1810525)) (node (lf 1153058960071049406) (lf 1062930883167813644) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 14698373275) (lf 1117010368419266646) (lf 1062968266563715132) (lf 14698373275)) (node (lf 68723839311931) (lf 109964048203816) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 9150666037728258162766) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 738671706776043540) (lf 3326245) (lf 3326245))) (node (node (lf 55528894308389) (lf 981863889644453904) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466154191170060422) (lf 136351925076026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 6979838012) (lf 1974385) (lf 1974385)) (node (lf 3342675) (lf 1099008061383475220) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1098976176619536420) (lf 1106053)) (node (lf 100617059360903) (lf 136347495235608) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478226456770) (lf 14362968150) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 134154512228434) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812045835) (lf 10940022812) (lf 134151559151654) (lf 1812045835)) (node (lf 92487031319405306755432466) (lf 1117010363385823256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748119) (lf 8043645207327418089526) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250203) (lf 801715504489578504) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339626117) (lf 107214866645050) (lf 101162049568824) (lf 99516339626117)) (node (lf 31339772813353) (lf 7896134290838605381660) (lf 31339772813353) (lf 31339772813353)) (node (lf 17248788697) (lf 113263120121934) (lf 17248788697) (lf 17248788697)) (node (lf 3195139) (lf 93462515236876) (lf 3195139) (lf 3195139))) (node (node (lf 120957017759892) (lf 9664004112) (lf 1099008064738918470) (lf 120957017759892)) (node (lf 11806492703664705601592) (lf 138552156323880) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 16375341068) (lf 7315742763) (lf 7315742763)) (node (lf 3375413) (lf 1098971777499217940) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3252619) (lf 990882084149493796) (lf 872488965)) (node (lf 57728185999369) (lf 819754091852234776) (lf 57728185999369) (lf 57728185999369)) (node (lf 7449731147) (lf 131956025983066) (lf 7449731147) (lf 7449731147)) (node (lf 1135041812513980596) (lf 74770817318920) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1206980094371930116) (lf 1335336) (lf 1098976177022189610) (lf 1206980094371930116)) (node (lf 33538661834789) (lf 100066027552796) (lf 33538661834789) (lf 33538661834789)) (node (lf 1549304248486510676) (lf 864793388674187322) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141304224719085) (lf 945830694041911304) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14429642887) (lf 13691846851) (lf 909828286778523704) (lf 14429642887)) (node (lf 66524816023593) (lf 1671208) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925349) (lf 963883583645859918) (lf 1925349) (lf 1925349)) (node (lf 3260685) (lf 107756703416332) (lf 3260685) (lf 3260685))) (node (node (lf 1269903) (lf 13691387920) (lf 134154914955352) (lf 1269903)) (node (lf 1459221260487139394) (lf 136351119769646) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1639378441600868452) (lf 860280998456541222) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3440961) (lf 891794094777925652) (lf 3440961) (lf 3440961)))) (node (node (node (lf 882795696851320965) (lf 3359103) (lf 972867686445547556) (lf 882795696851320965)) (node (lf 8633913991695749628042) (lf 864793387331960856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033618231379) (lf 918839889179967540) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 666607518621007880) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 13087801408) (lf 945849387216158762) (lf 1187857)) (node (lf 134702591025317) (lf 918833290499489820) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003542139083) (lf 927851487286640704) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 990866691792273416) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 136353133650040) (lf 990899676335603772) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 1135006070465789992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 1135026966556016730) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 118754235842572) (lf 3522845) (lf 3522845))) (node (node (lf 12953329809) (lf 900825488254566416) (lf 12953329809) (lf 12953329809)) (node (lf 12027736546106338197510) (lf 13691699254) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584210991) (lf 882810541734133802) (lf 7584210991) (lf 7584210991)) (node (lf 3342663) (lf 945837292588253204) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13745036271623) (lf 1597464) (lf 828753594928267302) (lf 13745036271623)) (node (lf 16174669969) (lf 136352864600088) (lf 16174669969) (lf 16174669969)) (node (lf 51132995624981) (lf 981896881033134132) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284664) (lf 6567788562548890320904) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14161207443) (lf 107214061338670) (lf 882803390479368242) (lf 14161207443)) (node (lf 101717107957911) (lf 8043645193033766928412) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 963875879145603136) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 801730896981164044) (lf 8658067521) (lf 8658067521))) (node (node (lf 33537319477261) (lf 1135039060579942512) (lf 129749620686908) (lf 33537319477261)) (node (lf 35738221977629) (lf 1116998268757737512) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986798631) (lf 9150566962934502342742) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 7748371182666264117268) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414891845003001860) (lf 10469212184) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119310502125705) (lf 12885590080) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194665) (lf 909834883244310596) (lf 7584194665) (lf 7584194665)) (node (lf 3490133) (lf 747687702123823140) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3228009) (lf 7453313358275015016484) (lf 1597573)) (node (lf 1035923583015338118) (lf 12214255640) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 16913105020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 134154914881624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033385995) (lf 837759151358033948) (lf 7748542329347709157414) (lf 5033385995)) (node (lf 102816485367955) (lf 810733698323644444) (lf 102816485367955) (lf 102816485367955)) (node (lf 118211661586583) (lf 109963377279030) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 7231952413996934955016) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 1135009371618508858) (lf 7453367412465659838520) (lf 98966046916740)) (node (lf 35737953558553) (lf 1080949679992766492) (lf 35737953558553) (lf 35737953558553)) (node (lf 14765719712) (lf 117661166649428) (lf 14765719712) (lf 14765719712)) (node (lf 3293443) (lf 882803388063301644) (lf 3293443) (lf 3293443))) (node (node (lf 221207) (lf 864770297587630096) (lf 1098997069890912330) (lf 221207)) (node (lf 12953526433) (lf 981902372551442472) (lf 12953526433) (lf 12953526433)) (node (lf 15906726091) (lf 1062930883168428052) (lf 15906726091) (lf 15906726091)) (node (lf 3473719) (lf 8707664924895688933396) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 7305793448880598712356) (lf 1409392645)) (node (lf 10920940896786378424328) (lf 927840484519739416) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 131405532684431) (lf 138555109113976) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147447) (lf 990866690986311688) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239499) (lf 13691805736) (lf 7453313361573549899818) (lf 3154239499)) (node (lf 33538930286613) (lf 13691486236) (lf 33538930286613) (lf 33538930286613)) (node (lf 136903762043081) (lf 112163609329722) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445872513900345131228) (lf 134149545885704) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18143619751945) (lf 119860190535770) (lf 1098993770148020280) (lf 18143619751945)) (node (lf 136901614297269) (lf 14630469672) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925351) (lf 1135020369486250062) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 6979813388) (lf 3178773) (lf 3178773))) (node (node (lf 1564815) (lf 131951059927056) (lf 134156257165416) (lf 1564815)) (node (lf 125907840344261) (lf 13423247412) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104396091621) (lf 882810541465698342) (lf 139104396091621) (lf 139104396091621)) (node (lf 3547567) (lf 1062930883168141332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 1098999266364063780) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 927847081589604376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020455122562727954) (lf 8043645206227906461748) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259286072) (lf 6272631650169745866760) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10035172900632860393480) (lf 1671363) (lf 828760191998033970) (lf 10035172900632860393480)) (node (lf 1098979476296319140) (lf 8043591149838238384156) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 120410684874907) (lf 1135017070146060352) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 1099008060578168840) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 981897981551394894) (lf 972886377069330492) (lf 10537361555)) (node (lf 138001260044443) (lf 100061195714600) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 981897974504915022) (lf 6778560549) (lf 6778560549)) (node (lf 3473695) (lf 1062970465587003404) (lf 3473695) (lf 3473695))) (node (node (lf 319523) (lf 981894679593959440) (lf 319523) (lf 319523)) (node (lf 113812943986823) (lf 131953610063926) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194319) (lf 134153237839922) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 972858890352525332) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740061028098481635332) (lf 13423370264) (lf 7748461264554416341030) (lf 9740061028098481635332)) (node (lf 16107552912) (lf 117661435084824) (lf 16107552912) (lf 16107552912)) (node (lf 48933972254741) (lf 7896134304032744914996) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410180837560) (lf 7748380183268449107976) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7748434236364146507923) (lf 963877534721294388) (lf 972875383026942002) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 112163609083932) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853149) (lf 1135012667535818816) (lf 14832853149) (lf 14832853149)) (node (lf 17249050873) (lf 891802890870751244) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569869) (lf 810727101253746704) (lf 1098989372906750020) (lf 51131384569869)) (node (lf 11658900736126696767540) (lf 13422460968) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16577781959) (lf 747672311309844488) (lf 16577781959) (lf 16577781959)) (node (lf 3522857) (lf 8707601874500905631764) (lf 3522857) (lf 3522857))) (node (node (lf 125355399856260) (lf 109961631989784) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514207752328) (lf 136352327729216) (lf 110514207752328) (lf 110514207752328)) (node (lf 17248952557) (lf 107759119622212) (lf 17248952557) (lf 17248952557)) (node (lf 3424599) (lf 8117315080136474017828) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 765702100633337892) (lf 90117)) (node (lf 30239321546759) (lf 98959536488472) (lf 30239321546759) (lf 30239321546759)) (node (lf 12175256455500754599946) (lf 14362935382) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 134153706922054) (lf 7718199347) (lf 7718199347))) (node (node (lf 900799099506311300) (lf 117658683621400) (lf 1098979475288686630) (lf 900799099506311300)) (node (lf 32439284441139) (lf 963883575726948376) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 1080962874132299828) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 6789167505832317108232) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801155093) (lf 963877534855512118) (lf 134152364818482) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 1135017067730141212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 113263389507662) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 134151424737292) (lf 2105593) (lf 2105593))) (node (node (lf 121506572230805) (lf 85771570872336) (lf 1098999268511547460) (lf 121506572230805)) (node (lf 516143) (lf 138551887888424) (lf 516143) (lf 516143)) (node (lf 13282196226605860044900) (lf 105015708942348) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 7748380189865518874644) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1204363) (lf 3244397) (lf 8707691955289546227748) (lf 1204363)) (node (lf 57727112241189) (lf 13825064984) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097464516) (lf 14630469716) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104933028021) (lf 134156257845356) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624500363) (lf 927848736091652124) (lf 1098997067474993190) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 963856087935942684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108004270018969750) (lf 112162400534582) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14020102025499227422780) (lf 8117396129536604045320) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1677910023) (lf 963875884313002048) (lf 1098986073566511160) (lf 1677910023)) (node (lf 35737953542185) (lf 9298275991627431346204) (lf 35737953542185) (lf 35737953542185)) (node (lf 876645) (lf 981902379933450326) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 891813885987192844) (lf 3178761) (lf 3178761))) (node (node (lf 778263) (lf 981863889644093456) (lf 1098997070427783250) (lf 778263)) (node (lf 614467) (lf 100067235512366) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 105014366797860) (lf 16846250155) (lf 16846250155)) (node (lf 3440955) (lf 7453313349478921994260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 1098986072224333860) (lf 4630814725)) (node (lf 10994736881380117200906) (lf 864791188308672536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071970524325265550) (lf 1135019267961356334) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130743) (lf 6124985639985762959368) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 136352529055784) (lf 882798990016872490) (lf 13892722831)) (node (lf 101716973740197) (lf 131951865233436) (lf 101716973740197) (lf 101716973740197)) (node (lf 67626072694811) (lf 1135019268766662714) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609204256988) (lf 1098987169856929800) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 84628054144109948558278664) (lf 13691805780) (lf 1098999267706241080) (lf 84628054144109948558278664)) (node (lf 136352328261814) (lf 819754091852234792) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925315) (lf 138552156323924) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 107759119400972) (lf 3375385) (lf 3375385))) (node (node (lf 4362346525) (lf 918833289694183440) (lf 4362346525) (lf 4362346525)) (node (lf 918844288368394372) (lf 119858847760436) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1135039063399416036) (lf 990896932522786854) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293509) (lf 1098986071150592020) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 109962102702096) (lf 7231889380094826070054) (lf 13355786375)) (node (lf 16040452263) (lf 1135012667535654936) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 963880283500363828) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 7453223270889304653832) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570207763) (lf 16107462768) (lf 828760194950823986) (lf 5570207763)) (node (lf 1499191) (lf 837755298235498524) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241050) (lf 1080976073640771648) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2023663) (lf 882786895388639244) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 136352529055828) (lf 1062964968028782652) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 109963645501480) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 8855419053356566134862) (lf 16443547813) (lf 16443547813)) (node (lf 3227941) (lf 6272631656766815633428) (lf 3227941) (lf 3227941))) (node (node (lf 1400995) (lf 1080976070419546128) (lf 1400995) (lf 1400995)) (node (lf 8486466157489772093634) (lf 12482936890) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911023) (lf 105015709335608) (lf 16040911023) (lf 16040911023)) (node (lf 3162451) (lf 1098999265290321940) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 801730897652367396) (lf 155655)) (node (lf 88859811084653856798556166) (lf 13690535960) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 16913072252) (lf 129206509478091) (lf 129206509478091)) (node (lf 16443662547) (lf 115455701016658) (lf 16443662547) (lf 16443662547))) (node (node (lf 109960827576452) (lf 136352529055768) (lf 990883183661121574) (lf 109960827576452)) (node (lf 32439284424723) (lf 119852807913496) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215052822) (lf 9298140896832749518900) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 765686710423339016) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840614172431630340) (lf 864793393975787578) (lf 909828284765143096) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 1080976071224852508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 131955087179888) (lf 778331) (lf 778331)) (node (lf 2105537) (lf 91266444738572) (lf 2105537) (lf 2105537))) (node (node (lf 990879889489084564) (lf 702640712344371216) (lf 1098993771087544390) (lf 990879889489084564)) (node (lf 1564847) (lf 119860458373160) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 12818645004) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 765693304540315668) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3482023) (lf 909817289648865316) (lf 1597587)) (node (lf 31338833158153) (lf 16107044888) (lf 31338833158153) (lf 31338833158153)) (node (lf 129757137707204) (lf 131955757547606) (lf 129757137707204) (lf 129757137707204)) (node (lf 9298276040563618513076) (lf 747672307484426248) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1206973497100812292) (lf 1116999920441557020) (lf 1099008062591434790) (lf 1206973497100812292)) (node (lf 33538930286643) (lf 1134992876326158364) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106603545) (lf 1135019268498227254) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067245805) (lf 882780298319200264) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 1135012670153392192) (lf 8707755016679445807160) (lf 12282159251)) (node (lf 66524279119913) (lf 12482723880) (lf 66524279119913) (lf 66524279119913)) (node (lf 942187) (lf 1135026966287581274) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 101162049536012) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 100065222246416) (lf 1099008065544224850) (lf 1319055)) (node (lf 1663171) (lf 13691633710) (lf 1663171) (lf 1663171)) (node (lf 1639371844329750628) (lf 90166933577764) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3350935) (lf 8707691946493453205524) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 7969939285930133831716) (lf 11074183301)) (node (lf 1053944579064422562) (lf 981884780365135896) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 184725470298128) (lf 918836590645035060) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577781943) (lf 7231790284410349322248) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 12215148598) (lf 134151827587114) (lf 13892706439)) (node (lf 134702322573477) (lf 6862999529118679597084) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510733439179) (lf 9298239979323086733370) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 945830695518486536) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107194376) (lf 131955086876784) (lf 909834881834975292) (lf 84628054252200188107194376)) (node (lf 67624059232307) (lf 112162266054696) (lf 67624059232307) (lf 67624059232307)) (node (lf 8929278100447367282850) (lf 1135024767532761174) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 134153975185420) (lf 3375389) (lf 3375389))) (node (node (lf 10805813393) (lf 9297969740255699828752) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 102266795671606) (lf 1630279) (lf 1630279)) (node (lf 1135039063399366860) (lf 134153237741606) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3227975) (lf 7748542319452104507412) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 107212852920344) (lf 7231925408891845099558) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 117661166649368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 927853685504589876) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905641107641) (lf 8707601867903835865096) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013707411) (lf 16912769148) (lf 972875381952970802) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 900825489059872796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 8043708263219759530048) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 134150350864396) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 1135024766928781398) (lf 134154914824252) (lf 8043618171440365453450)) (node (lf 33539064504349) (lf 112163071459368) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449944167) (lf 9298239990318203011150) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 7231862348601457147924) (lf 3162407) (lf 3162407))) (node (node (lf 10773132748219717271556) (lf 1134986279256752144) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466157489704943750) (lf 138550948364346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856946281) (lf 12818645052) (lf 62129856946281) (lf 62129856946281)) (node (lf 3375445) (lf 6272640672762163413028) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 828752495416639524) (lf 1138821)) (node (lf 127005875364007) (lf 138546786926616) (lf 127005875364007) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 14631403610) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 118754235899992) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885787659) (lf 878297595318222876) (lf 7453367402570055188518) (lf 2885787659)) (node (lf 102816619602099) (lf 1135024762163740696) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415303) (lf 9150449851752004452406) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250171) (lf 801715507442368520) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 963877535123947578) (lf 1062950674377441336) (lf 810733704834072708)) (node (lf 31339772813337) (lf 8043708243428550230044) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832836769) (lf 963883583377424462) (lf 14832836769) (lf 14832836769)) (node (lf 3219847) (lf 93465468026892) (lf 3219847) (lf 3219847))) (node (node (lf 270363) (lf 810727101253877776) (lf 1098993771355979850) (lf 270363)) (node (lf 96718788228421268288241696) (lf 117653516222504) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 860278798225293332) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 801722101559345172) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 90166933291044) (lf 1409359877)) (node (lf 10920724715757726105608) (lf 864790088797028376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 131405532717255) (lf 136354072559706) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982748852) (lf 882780298318807048) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1171471) (lf 102265520603176) (lf 828755793951522858) (lf 1171471)) (node (lf 33538661834773) (lf 102265050841116) (lf 33538661834773) (lf 33538661834773)) (node (lf 1549287205854937112) (lf 8855301948771138011194) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 141304224719069) (lf 990866690986704904) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 113263120769102) (lf 8707773031077955321912) (lf 14429905047)) (node (lf 66524816023577) (lf 13825065000) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 981897982155374670) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 108856349261836) (lf 3293453) (lf 3293453))) (node (node (lf 1564827) (lf 9664364560) (lf 1099008065946878040) (lf 1564827)) (node (lf 1459212463387459588) (lf 100067638165556) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 139104396091627) (lf 860285396503117862) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473729) (lf 909808493555843092) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3383707) (lf 8707836070477622345764) (lf 1105927)) (node (lf 1433647) (lf 102260219002904) (lf 1433647) (lf 1433647)) (node (lf 50033483997203) (lf 7600923348458071916596) (lf 50033483997203) (lf 50033483997203)) (node (lf 66527500640313) (lf 8707529810309797806088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1140973581) (lf 1638563) (lf 972870984980430890) (lf 1140973581)) (node (lf 134702591025301) (lf 7600869292068403839004) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733373595) (lf 109964048367680) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 1098999264485015560) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 138552156905596) (lf 107759119401020) (lf 3959644179)) (node (lf 102816351084699) (lf 864791188308672552) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 1135039061183922288) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 1062968266563715084) (lf 3359007) (lf 3359007))) (node (node (lf 1319057) (lf 918839886764048400) (lf 1319057) (lf 1319057)) (node (lf 12027736550504384708614) (lf 113261912113206) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449731119) (lf 134151827873834) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 8707809040083765051412) (lf 3162443) (lf 3162443)))) (node (node (node (lf 22541666230281) (lf 102265520603160) (lf 7231952430489609371686) (lf 22541666230281)) (node (lf 16174817425) (lf 138551887888408) (lf 16174817425) (lf 16174817425)) (node (lf 46734814781461) (lf 1080976072835465268) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812229816) (lf 6789149491433807593480) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013756563) (lf 1135014320159031342) (lf 1098986073163857970) (lf 12013756563)) (node (lf 135802102669491) (lf 8855301932278463594524) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567303803656110108) (lf 981890277923520576) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 8658034801) (lf 828752495148040204) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 702640708586242064) (lf 16375414844) (lf 33537050976269)) (node (lf 68723839311925) (lf 1135012667535654952) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 9298140915524447191126) (lf 6912794663) (lf 6912794663)) (node (lf 3375401) (lf 7969732111551181389844) (lf 3375401) (lf 3375401))) (node (node (lf 10773348927598900822020) (lf 810733698323546136) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119310502109321) (lf 117660629778496) (lf 119310502109321) (lf 119310502109321)) (node (lf 8657969261) (lf 945863686705791044) (lf 8657969261) (lf 8657969261)) (node (lf 3539285) (lf 7231871364596804927524) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 7748461263454904713252) (lf 1138823)) (node (lf 1035927981061849222) (lf 12482723864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 13825114190) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028083) (lf 1062970465587028060) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033517067) (lf 864780749122306076) (lf 909818391173873702) (lf 5033517067)) (node (lf 133603213615283) (lf 837755296490520604) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116066455) (lf 963880283634581558) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889492541) (lf 7305739390291907379208) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 810733704834072708) (lf 1135014320964337722) (lf 7748515317645549535288) (lf 810733704834072708)) (node (lf 66524816023607) (lf 1116978477548601372) (lf 66524816023607) (lf 66524816023607)) (node (lf 140752254075040) (lf 119860189937748) (lf 140752254075040) (lf 140752254075040)) (node (lf 3318163) (lf 97863514603532) (lf 3318163) (lf 3318163))) (node (node (lf 221199) (lf 109960826781712) (lf 1098999268914200650) (lf 221199)) (node (lf 17248559289) (lf 1117010363385823272) (lf 17248559289) (lf 17248559289)) (node (lf 15906726059) (lf 134153237594132) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 1098976175545794580) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 7453367401470543560740) (lf 2483134469)) (node (lf 1400875) (lf 98961684070424) (lf 1400875) (lf 1400875)) (node (lf 130855776895174) (lf 918836590242381870) (lf 130855776895174) (lf 130855776895174)) (node (lf 7986667575) (lf 74773770108936) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 113260637044776) (lf 7969822195638356869162) (lf 5301985295)) (node (lf 31339638464533) (lf 113260167282716) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 981894682412531770) (lf 16711885001) (lf 16711885001)) (node (lf 1153060609606975724) (lf 882780300735184904) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 31337759285257) (lf 131954818441328) (lf 972878681561825336) (lf 31337759285257)) (node (lf 136902151184567) (lf 16107044904) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 117661435084884) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 129749620326412) (lf 3195157) (lf 3195157))) (node (node (lf 855771900466610318) (lf 136349106503696) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 112713432342661) (lf 13691682868) (lf 112713432342661) (lf 112713432342661)) (node (lf 132507057823949) (lf 891817740720455718) (lf 132507057823949) (lf 132507057823949)) (node (lf 3178821) (lf 134150351192084) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79187223900077411688054791) (lf 3539327) (lf 1062939679261524004) (lf 79187223900077411688054791)) (node (lf 11745452199) (lf 105558753935384) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020456222074355730) (lf 9298023803242437673012) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872496543862660726840) (lf 6567779555349635563528) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 9731956873) (lf 13826023502) (lf 7231952437086679138354) (lf 9731956873)) (node (lf 1098979476296319124) (lf 8855247889082935050268) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407855771) (lf 927853686309896256) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 738671705165299724) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 1117005970372755534) (lf 108858631045180) (lf 10537361547)) (node (lf 855786745484361882) (lf 963870381587218472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 1080977167783460942) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 129749620686860) (lf 3490079) (lf 3490079))) (node (node (lf 352291) (lf 1135017066924834832) (lf 352291) (lf 352291)) (node (lf 127008023060679) (lf 136351656640566) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194287) (lf 105015708975160) (lf 16175194287) (lf 16175194287)) (node (lf 3178833) (lf 8707836061681529323540) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740061028098951421956) (lf 13691543576) (lf 7969822193439333613606) (lf 9740061028098951421956)) (node (lf 131954281660560) (lf 119860458373144) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 8043708256622689763380) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 8117315064743311228936) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 837769597188259894) (lf 8707836078174203740210) (lf 1220629)) (node (lf 100617327796375) (lf 927851484870721564) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766861) (lf 8043744292016778559552) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050865) (lf 909817289648668684) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280084) (lf 864770297587499024) (lf 1098993770953326660) (lf 85837127663781805736280084)) (node (lf 11658900736126696718364) (lf 117661166649384) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16577781927) (lf 134149546172424) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 1098968478964285460) (lf 3162411) (lf 3162411))) (node (node (lf 1026919682161262724) (lf 112160655245336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118760746303624) (lf 138551351017536) (lf 118760746303624) (lf 118760746303624)) (node (lf 140753663541484) (lf 1062957277017636932) (lf 140753663541484) (lf 140753663541484)) (node (lf 3490135) (lf 747687705076613156) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 765702103586127908) (lf 155653)) (node (lf 30239724199943) (lf 100059182333976) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328513094792527882) (lf 14631370842) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13651140118578511626290) (lf 111057654505546) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 900799099506311300) (lf 117660831105048) (lf 882796790993616934) (lf 900799099506311300)) (node (lf 30240126951443) (lf 981897974504865816) (lf 30240126951443) (lf 30240126951443)) (node (lf 48934106587207) (lf 1135006070466052148) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 765686707470549000) (lf 16980599027) (lf 16980599027))) (node (node (lf 46732801187861) (lf 981891933365026870) (lf 1099008063396741170) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 927853683893977116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353181) (lf 13691846740) (lf 16980353181) (lf 16980353181)) (node (lf 17249018049) (lf 828753594659684364) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682645) (lf 6641530507245635469328) (lf 1062957271447568452) (lf 121506840682645)) (node (lf 1581247) (lf 113263388508200) (lf 1581247) (lf 1581247)) (node (lf 13282160193960349040680) (lf 12818284556) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408175) (lf 747678908983590932) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335435) (lf 3309933) (lf 1098979475154468900) (lf 1335435)) (node (lf 31338833174537) (lf 688152) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960038027460) (lf 16107044948) (lf 120960038027460) (lf 120960038027460)) (node (lf 136905641205941) (lf 134156257165407) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 909820593553129611) (lf 107212853379100) (lf 990883184466690086) (lf 909820593553129611)) (node (lf 8929061900174174208146) (lf 981870486713860124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108003719927611542) (lf 963882482657837110) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852675792889672121417788) (lf 828737105206640648) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691192343) (lf 963877535526600768) (lf 7453376419664914595896) (lf 3691192343)) (node (lf 35737953542169) (lf 11677319208) (lf 35737953542169) (lf 35737953542169)) (node (lf 942181) (lf 1117010368754810966) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 909828284765110284) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 1116971880478474256) (lf 1098999269451071570) (lf 86441664369572614215221262)) (node (lf 680003) (lf 102266258800686) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 882810541331480612) (lf 15772246187) (lf 15772246187)) (node (lf 3522875) (lf 7969822183543728963604) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 891802893152731172) (lf 10000343173)) (node (lf 102816082649227) (lf 109963377033240) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583948817) (lf 7084369478396991160372) (lf 7583948817) (lf 7583948817)) (node (lf 16577880279) (lf 6567707497755597504520) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 11678277678) (lf 909820588183748650) (lf 11745222795)) (node (lf 101716973740181) (lf 136349911810076) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961290) (lf 1116994970223018042) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056891) (lf 7748542312855034740744) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107210772) (lf 117661435715670) (lf 1062950674377801784) (lf 84628054252200188107210772)) (node (lf 136352328261812) (lf 837768490630152232) (lf 136352328261812) (lf 136352328261812)) (node (lf 1925283) (lf 981902380201885782) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 134153572483084) (lf 3424537) (lf 3424537))) (node (node (lf 2214797329) (lf 810727103401459728) (lf 2214797329) (lf 2214797329)) (node (lf 8412634141899923931268) (lf 131953475846196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080994218402152652) (lf 105014501376038) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3342661) (lf 7748524305053594992660) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 112161125957648) (lf 765703203097755686) (lf 11208351879)) (node (lf 16040452239) (lf 13691846680) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 981894682009878580) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775325369) (lf 7748371176069194350600) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570453523) (lf 16107724912) (lf 8707691962986127622194) (lf 5570453523)) (node (lf 31339772796967) (lf 8855274910680699322396) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867820175514) (lf 1117004870659801152) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 2023615) (lf 990873288056143884) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 138551552344148) (lf 134154512121916) (lf 12550627467)) (node (lf 35738222026805) (lf 102260219002920) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369543845) (lf 9150566958536455831630) (lf 15369543845) (lf 15369543845)) (node (lf 3260709) (lf 6567779561946705330196) (lf 3260709) (lf 3260709))) (node (node (lf 1466531) (lf 1117004867438575632) (lf 1466531) (lf 1466531)) (node (lf 7896134315035445444742) (lf 117660227125306) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040714415) (lf 1062954527768805432) (lf 16040714415) (lf 16040714415)) (node (lf 3277139) (lf 1062930883168501780) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 801730900605157412) (lf 155659)) (node (lf 88859811120682653817520134) (lf 5637472280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113813212455051) (lf 13826097230) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443662515) (lf 1062964968028889170) (lf 16443662515) (lf 16443662515))) (node (node (lf 1138699) (lf 138551552344088) (lf 91266444918822) (lf 1138699)) (node (lf 63225878470707) (lf 136347495596056) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748167) (lf 900825490804703286) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 1098971776693911560) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371454885892) (lf 112163273785402) (lf 972878680487854136) (lf 83418980840616371454885892)) (node (lf 1515577) (lf 1135019266753396764) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 136353133691000) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 134151558971404) (lf 3162371) (lf 3162371))) (node (node (lf 120957017759898) (lf 8043483056850111528976) (lf 1098999268645765190) (lf 120957017759898)) (node (lf 1581121) (lf 131955086458920) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 129749620613132) (lf 8255283307) (lf 8255283307)) (node (lf 3162419) (lf 765693307493105684) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 945846087204700196) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 16643981336) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 136353804124246) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863540) (lf 765686706262343688) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1206980094371930122) (lf 1134996726765027356) (lf 6789203553321033809962) (lf 1206980094371930122)) (node (lf 31339638579237) (lf 95667980976156) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426882073) (lf 8043744286519220420662) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067245789) (lf 891787497708158984) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 13691846691) (lf 1098987173078155320) (lf 14429642899)) (node (lf 66524279119897) (lf 12885426216) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 1117024662405972080) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 1062950674377408524) (lf 3195149) (lf 3195149))) (node (node (lf 1564833) (lf 105562780467216) (lf 1098999269853724760) (lf 1564833)) (node (lf 1728707) (lf 11677630510) (lf 1728707) (lf 1728707)) (node (lf 1639378441600868458) (lf 134153237725220) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3375425) (lf 1098979474080727060) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 945846088681275428) (lf 13221666949)) (node (lf 1053937981793255562) (lf 1116992771199516696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 22549495824) (lf 9297996781644673400884) (lf 22549495824) (lf 22549495824)) (node (lf 16577650871) (lf 7748299118475156291592) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 12483584058) (lf 882798992432857130) (lf 13892968591)) (node (lf 134702322573461) (lf 7084360458003596869660) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139091) (lf 9298276008120105762874) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 1098993766926794760) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 131955087138928) (lf 945863679390810172) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 927840484519739432) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876069) (lf 1080983771027472474) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 115455700910092) (lf 3391773) (lf 3391773))) (node (node (lf 12953329821) (lf 918834389205827600) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504854511682) (lf 105565330604086) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 134151559438374) (lf 1957999) (lf 1957999)) (node (lf 3260743) (lf 1098989369685524500) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13356032135) (lf 13086556184) (lf 801732000116785190) (lf 13356032135)) (node (lf 12953444497) (lf 119860189937688) (lf 12953444497) (lf 12953444497)) (node (lf 48933972369429) (lf 112162266316852) (lf 48933972369429) (lf 48933972369429)) (node (lf 141303956054201) (lf 1098968478158979080) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 16913031292) (lf 97863514685490) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 918839887569354780) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 8855365002464456196160) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067577) (lf 747687700647411724) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1117012567442522202) (lf 120953259130940) (lf 1286173)) (node (lf 68723570860085) (lf 105558753935400) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 981902372551442516) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 7305649324896429572116) (lf 3211559) (lf 3211559))) (node (node (lf 10773348927599102173218) (lf 9298140877041540218896) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 119310502125765) (lf 13423345728) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211053) (lf 16375341116) (lf 7584211053) (lf 7584211053)) (node (lf 3391829) (lf 6567788577942053109796) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 7231952429390097743908) (lf 1204357)) (node (lf 819750800901554310) (lf 11677319192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634004080183119200394) (lf 16107798640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 1062968266563772504) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033271307) (lf 878300893853155356) (lf 882796793409601574) (lf 5033271307)) (node (lf 100617462112403) (lf 1117024657037197336) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441649815) (lf 9298023804341949300790) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 1098976174740488200) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 981891933633462330) (lf 134152767111224) (lf 85771907383428)) (node (lf 66524279136309) (lf 8855364982673246896156) (lf 66524279136309) (lf 66524279136309)) (node (lf 17248755873) (lf 981897981886939214) (lf 17248755873) (lf 17248755873)) (node (lf 3252619) (lf 134151827439628) (lf 3252619) (lf 3252619))) (node (node (lf 270359) (lf 819734300642836496) (lf 972888577166475338) (lf 270359)) (node (lf 11806492703664705601568) (lf 136347495596072) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040960235) (lf 882810540257738772) (lf 16040960235) (lf 16040960235)) (node (lf 3408183) (lf 7231925398996240449556) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3408249) (lf 1062939679261163556) (lf 2483101701)) (node (lf 10920940896786378440740) (lf 109963242799128) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 113813078204559) (lf 136355548954736) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 891787497707765768) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 107215269134376) (lf 7231952432688632627242) (lf 3154255887)) (node (lf 29140480991253) (lf 105563585773596) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564384969) (lf 9150449853951027707962) (lf 14564384969) (lf 14564384969)) (node (lf 141304224653533) (lf 74773770502152) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 13423370324) (lf 945857083797553208) (lf 963870385950048390)) (node (lf 66524279021593) (lf 688168) (lf 66524279021593) (lf 66524279021593)) (node (lf 1876163) (lf 1080977173957705806) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 115454224334860) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 117657408552976) (lf 134155183390812) (lf 1237135)) (node (lf 1459221259480481796) (lf 102266661453876) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507057873101) (lf 860288695038050342) (lf 132507057873101) (lf 132507057873101)) (node (lf 3506497) (lf 945837291111677972) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 1098997067340775460) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 109964048203800) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102157552558725185994768402) (lf 864790090139303988) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259417176) (lf 1098959682065825800) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1140957193) (lf 1638595) (lf 1098997067743428650) (lf 1140957193)) (node (lf 134702322458773) (lf 810733700471226396) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003542139035) (lf 981894682815184960) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105595) (lf 1062924286098735112) (lf 2105595) (lf 2105595))) (node (node (lf 3959644171) (lf 113262784577614) (lf 1062957271447273532) (lf 3959644171)) (node (lf 138001260109995) (lf 109963377033256) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315693637) (lf 1135043459230433400) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 134154914824204) (lf 3408159) (lf 3408159))) (node (node (lf 1581217) (lf 112163608985616) (lf 1581217) (lf 1581217)) (node (lf 118211393167559) (lf 12214501430) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194347) (lf 860288695843356722) (lf 16175194347) (lf 16175194347)) (node (lf 3195211) (lf 1098993767732101140) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 107214866432024) (lf 7305739406784581795878) (lf 9739988966106397196292)) (node (lf 12886327440) (lf 113263388508184) (lf 12886327440) (lf 12886327440)) (node (lf 51133264076869) (lf 1135019268364009524) (lf 51133264076869) (lf 51133264076869)) (node (lf 1121531563521802424) (lf 747672308961034248) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 112162266964020) (lf 1098987172675502130) (lf 14161240211)) (node (lf 101717107859607) (lf 9150449837458353291292) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 1080969471202066496) (lf 14832853197) (lf 14832853197)) (node (lf 8658034753) (lf 90163980304396) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237020685) (lf 79167521751056) (lf 134156257165372) (lf 51129237020685)) (node (lf 68723839311901) (lf 13691846696) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 16376127583) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 8117306064141126238228) (lf 3424553) (lf 3424553))) (node (node (lf 98967120789636) (lf 837755296490422296) (lf 98967120789636) (lf 98967120789636)) (node (lf 118760746303684) (lf 119859653066816) (lf 118760746303684) (lf 118760746303684)) (node (lf 13577380161132323242088) (lf 972885278027612228) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359063) (lf 7305658340891777351716) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 7969822192339821985828) (lf 1204359)) (node (lf 8486322024707295297670) (lf 12885426200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886871749) (lf 117661569302606) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905641320629) (lf 134155183317084) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476787339) (lf 864776894858919964) (lf 945847188192903206) (lf 11476787339)) (node (lf 133603213631667) (lf 864776894657396764) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108004270019068102) (lf 981894682144096310) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68726792364093) (lf 7453313342881852227592) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 98966516703364) (lf 109964250579008) (lf 7969876246530466807864) (lf 98966516703364)) (node (lf 31339772715033) (lf 1134992876326518812) (lf 31339772715033) (lf 31339772715033)) (node (lf 17181671584) (lf 131954818023508) (lf 17181671584) (lf 17181671584)) (node (lf 3326211) (lf 134152364376076) (lf 3326211) (lf 3326211))) (node (node (lf 516123) (lf 112159850037264) (lf 134153975431242) (lf 516123)) (node (lf 1153027620231119008) (lf 1135024762163740712) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 134150351478804) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 828743699323617300) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3506553) (lf 7969876235535350530084) (lf 4630618117)) (node (lf 10994520702000933650442) (lf 963869282075574296) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113813011087502) (lf 112163609231406) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712130803) (lf 1062924286097981448) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 119859854393384) (lf 8117396148228301717546) (lf 9731956875)) (node (lf 33538661720085) (lf 10469670940) (lf 33538661720085) (lf 33538661720085)) (node (lf 136354006221000) (lf 963882482926272570) (lf 136354006221000) (lf 136354006221000)) (node (lf 1153060609606975708) (lf 8707745983091911983112) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 48929945329673) (lf 136352865214584) (lf 8707836081472738623544) (lf 48929945329673)) (node (lf 136902151184565) (lf 16643981352) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892547) (lf 119860458373204) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 16375054348) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 138548129792016) (lf 1318945) (lf 1318945)) (node (lf 125907571875973) (lf 113261777895476) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104396091597) (lf 909832139229970470) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195205) (lf 7969876226739257507860) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 878287698908119056) (lf 134151425294372) (lf 9597689991)) (node (lf 11745452175) (lf 963875879145439256) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 112163609280564) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 6789140484234552836104) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715081) (lf 1597524) (lf 7305739413381651562546) (lf 10805715081)) (node (lf 9002839869819446395028) (lf 9297969746852769595420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 138003407790235) (lf 112163071623232) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 747678904554258444) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 1062958370958917692) (lf 12550643867)) (node (lf 1126004372998078634) (lf 1116992771199516712) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676933) (lf 8043744299713359953998) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 16375414796) (lf 3522847) (lf 3522847))) (node (node (lf 417827) (lf 112159850397712) (lf 417827) (lf 417827)) (node (lf 118210990497927) (lf 105565599039546) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943823) (lf 882810542673657912) (lf 16040943823) (lf 16040943823)) (node (lf 3211601) (lf 1098997066267033620) (lf 3211601) (lf 3211601)))) (node (node (node (lf 110510650499207) (lf 13691805720) (lf 8117396146029278461990) (lf 110510650499207)) (node (lf 131954281660560) (lf 131955086458904) (lf 131954281660560) (lf 131954281660560)) (node (lf 12544200349672429731908) (lf 9298086853637220974644) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 8389615723) (lf 747672311913824264) (lf 8389615723) (lf 8389615723))) (node (node (lf 46731190509587) (lf 112163273752630) (lf 1098997068280299570) (lf 46731190509587)) (node (lf 135801968418983) (lf 109961632448540) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733389981) (lf 9150548936441364922432) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105597) (lf 945846087204503564) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280076) (lf 112159849906192) (lf 972885278631592004) (lf 85837127663781805736280076)) (node (lf 532543) (lf 119860189937704) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 105013292728332) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 6789149498030877360148) (lf 3244331) (lf 3244331))) (node (node (lf 1026919682161262724) (lf 85767544340504) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118760746287240) (lf 1671368) (lf 118760746287240) (lf 118760746287240)) (node (lf 1990771) (lf 1062957271447494724) (lf 1990771) (lf 1990771)) (node (lf 3539287) (lf 8707610890496253411364) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 1098971778572959780) (lf 548869)) (node (lf 56628540203047) (lf 105557411561496) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175328519691862294538) (lf 16107765872) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577896691) (lf 1062960569982378058) (lf 16577896691) (lf 16577896691))) (node (node (lf 109960357789828) (lf 119859854393368) (lf 891803990382575654) (lf 109960357789828)) (node (lf 32439150206995) (lf 1080977167783411736) (lf 32439150206995) (lf 32439150206995)) (node (lf 103366625961301253300994070) (lf 8043744285419708792884) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980599019) (lf 7231889363602151653384) (lf 16980599019) (lf 16980599019))) (node (node (lf 83417800140907063963435012) (lf 1116992774085738550) (lf 882806686598266936) (lf 83417800140907063963435012)) (node (lf 9076653869361651925142) (lf 112160655704092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053652125) (lf 117661436018774) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105585) (lf 91263491948556) (lf 2105585) (lf 2105585))) (node (node (lf 87971467575444) (lf 7084252365015470014480) (lf 134153572778052) (lf 87971467575444)) (node (lf 1564859) (lf 13690896424) (lf 1564859) (lf 1564859)) (node (lf 13282196222757368004648) (lf 107764957872140) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440943) (lf 1098969578475929620) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597579) (lf 3342701) (lf 882795691481989156) (lf 1597579)) (node (lf 57728185999399) (lf 14362001432) (lf 57728185999399) (lf 57728185999399)) (node (lf 129756131049668) (lf 16643981396) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104664461493) (lf 666607512983797768) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9887580933094851559428) (lf 963877533110681628) (lf 1062940778773151782) (lf 9887580933094851559428)) (node (lf 8929061901273685835922) (lf 1080949679992406044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 1080976072969682998) (lf 1777753) (lf 1777753)) (node (lf 14020088513050138345532) (lf 8707691939896383438856) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5838675991) (lf 1080969471201927232) (lf 7969885253729721565240) (lf 5838675991)) (node (lf 66524816023605) (lf 12080021544) (lf 66524816023605) (lf 66524816023605)) (node (lf 876647) (lf 1080983770759037018) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 972878680487821324) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 1134986279256391696) (lf 1062964968028962898) (lf 1319067)) (node (lf 1614019) (lf 105564793733166) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 909817291058266148) (lf 1941613) (lf 1941613)) (node (lf 3178813) (lf 8117396136133673811988) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 909817291662245924) (lf 11074084997)) (node (lf 129205167055019) (lf 112162400288792) (lf 129205167055019) (lf 129205167055019)) (node (lf 22549495886) (lf 7896026217641687826484) (lf 22549495886) (lf 22549495886)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 12080930868) (lf 93465468174378) (lf 13892706443)) (node (lf 134702591025331) (lf 138548935098396) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 1135009369000935482) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056887) (lf 1098989368880218120) (lf 1056887) (lf 1056887))) (node (node (lf 84628054252196339615170568) (lf 117661435977814) (lf 134152767471672) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 864790088797028392) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 1080981572004216918) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 1062958370958917644) (lf 3490073) (lf 3490073))) (node (node (lf 4362346521) (lf 7896017190651223769104) (lf 4362346521) (lf 4362346521)) (node (lf 1026930679425286276) (lf 136351522422836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135039063399416012) (lf 91266445205542) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3162439) (lf 8707754996888236507156) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 112163273441296) (lf 6789203551122010554406) (lf 13355835527)) (node (lf 96218744414351) (lf 113263120072728) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 1080973873812209716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283609) (lf 8117306057544056471560) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10134659219) (lf 16644333688) (lf 1098979476093993010) (lf 10134659219)) (node (lf 65424633258023) (lf 9150422815860589019164) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126020317460381850) (lf 1135019269169315904) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1958079) (lf 81370839941132) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 981902379597906006) (lf 118754235842620) (lf 14698111115)) (node (lf 35738222026781) (lf 1135009369000722472) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099008066820014244) (lf 9298140911126400680014) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309861) (lf 6789140490831622602772) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 1135019265948090384) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 131953878499386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855513644349823500462) (lf 107764957872188) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293523) (lf 134150351552532) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 8707664933691781955620) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 117653515862040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 1671252) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 134154512121919) (lf 16577880275) (lf 16577880275))) (node (node (lf 1006739467) (lf 107212853018652) (lf 1062940778772791334) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 981902372551442456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415315) (lf 918839889314185270) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 6789203534629336137736) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626131) (lf 927848738104918074) (lf 990893079265771576) (lf 99516339626131)) (node (lf 35737953558581) (lf 927827290783072284) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 138552156946556) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 828755793682972684) (lf 3187075) (lf 3187075))) (node (node (lf 120956816408724) (lf 9297861653864642740240) (lf 134153706995782) (lf 120956816408724)) (node (lf 11806208975238779568160) (lf 136353133035560) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 16376127500) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 8707628896098669903892) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1089541) (lf 3539315) (lf 972867685371576356) (lf 1089541)) (node (lf 57727112224777) (lf 16912449560) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 138552827412566) (lf 5302214727) (lf 5302214727)) (node (lf 1117027414004498612) (lf 828737101985054728) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1206980094170578948) (lf 1135014318951071772) (lf 801734199140040746) (lf 1206980094170578948)) (node (lf 31339638579221) (lf 98966515908636) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865689) (lf 918839889582620730) (lf 66526426865689) (lf 66526426865689)) (node (lf 139105067180253) (lf 909801896486076424) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12282159239) (lf 13691846819) (lf 7969903268128231079992) (lf 12282159239)) (node (lf 35737953443865) (lf 1638440) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892581) (lf 113263388557390) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 134152767078412) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 13422952464) (lf 1062968266563846232) (lf 1269911)) (node (lf 1613893) (lf 117659421818926) (lf 1613893) (lf 1613893)) (node (lf 1639378441399517284) (lf 134151425220644) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3408193) (lf 882786895388966932) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 1098993768805842980) (lf 13221798021)) (node (lf 1053944578863022218) (lf 1135007169977434136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728595) (lf 900825490670485556) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 8117233999950018412552) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 12886237248) (lf 1098986072626987050) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 900818891990007836) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733439131) (lf 112163609378880) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 1098997065461727240) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 136353133387896) (lf 972885277557686332) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 98961684070440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 1117012568046501978) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 134154512121868) (lf 3490077) (lf 3490077))) (node (node (lf 1319069) (lf 918836588229115920) (lf 1319069) (lf 1319069)) (node (lf 12027664488512300269574) (lf 13423263798) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211023) (lf 860288695306485802) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 7969939277134040809492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 1335320) (lf 1098976176753754150) (lf 1122313)) (node (lf 16174817455) (lf 131954818023448) (lf 16174817455) (lf 16174817455)) (node (lf 51132995625029) (lf 963882482523619380) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284696) (lf 6272640657369000624136) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 112163273687086) (lf 134152364458034) (lf 12013723795)) (node (lf 101717107957927) (lf 864776895999770652) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 9150512907644345892928) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 765702099425329164) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537051025421) (lf 1135026965952036954) (lf 1062970465587003452) (lf 33537051025421)) (node (lf 68723570860061) (lf 963875879145439272) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 8855419057754612645974) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 7453223277486374420500) (lf 3309863) (lf 3309863))) (node (node (lf 10773348921001831055364) (lf 85764591550488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 110514274869385) (lf 13691781184) (lf 110514274869385) (lf 110514274869385)) (node (lf 70926084186217) (lf 909834889686761540) (lf 70926084186217) (lf 70926084186217)) (node (lf 3424597) (lf 6789149506826970382372) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 7305739405685070168100) (lf 1335429)) (node (lf 1035927981531652258) (lf 12080021528) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058123378647646346) (lf 16644669560) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 134154914824255) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885902347) (lf 878301993364799516) (lf 1098986072358551590) (lf 2885902347)) (node (lf 133602945179827) (lf 10469310492) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415255) (lf 112163609296950) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298289549712696230074) (lf 828737102253850632) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966516703378) (lf 1116994973108994106) (lf 7305793459875714990136) (lf 98966516703378)) (node (lf 35737953558569) (lf 963856087936303132) (lf 35737953558569) (lf 35737953558569)) (node (lf 17181671640) (lf 1117005970708299854) (lf 17181671640) (lf 17181671640)) (node (lf 3285391) (lf 828760191729549324) (lf 3285391) (lf 3285391))) (node (node (lf 778273) (lf 837748699420753936) (lf 8707836091368343273546) (lf 778273)) (node (lf 11806492703664705568800) (lf 138546787287080) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846266603) (lf 81370840555540) (lf 16846266603) (lf 16846266603)) (node (lf 3424567) (lf 801722104512135188) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3424633) (lf 134151424933924) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 112162266054680) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717199) (lf 138554572243056) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147479) (lf 909801896485683208) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 13691543592) (lf 7305739408983605051434) (lf 5301739535)) (node (lf 33538930286629) (lf 13423050780) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885015) (lf 9298023806540972556346) (lf 16711885015) (lf 16711885015)) (node (lf 139104664527069) (lf 1062924286098374664) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13745439023113) (lf 117661167542358) (lf 8707809059874974351416) (lf 13745439023113)) (node (lf 106115288719541) (lf 14362001448) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876131) (lf 1117005970976735310) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 120952453562380) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 119856431841296) (lf 1099008066215313500) (lf 1564823)) (node (lf 11953940565910645915652) (lf 105565196386356) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127639757) (lf 105014501015590) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 81370840268820) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 990882084955062308) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 112163071459352) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438002440724053245970) (lf 7896071253637961613364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417144) (lf 6125057697579801018376) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 2214731789) (lf 1671331) (lf 134151827947562) (lf 2214731789)) (node (lf 828761849185206420) (lf 7896017197248293535772) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 138003407855819) (lf 1117002671636545600) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 134149546246152) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 963883583041880142) (lf 134153572483132) (lf 6107389979)) (node (lf 138001260109979) (lf 112162400288808) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693605) (lf 963883575726997582) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 120953259130892) (lf 3440927) (lf 3440927))) (node (node (lf 303139) (lf 109960827142160) (lf 303139) (lf 303139)) (node (lf 127007486189767) (lf 117659958689846) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194343) (lf 882810542271004722) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 8117540251321749930004) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061023700435124228) (lf 107215269134360) (lf 7453313359374526644262) (lf 9740061023700435124228)) (node (lf 16107700398) (lf 13690896408) (lf 16107700398) (lf 16107700398)) (node (lf 51133264076821) (lf 927840484922605620) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153058410315055288) (lf 7231871349203642138632) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14161436819) (lf 112163273736244) (lf 1098989371698790450) (lf 14161436819)) (node (lf 135802102669479) (lf 9298023790048298139676) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 1116998268757901376) (lf 16980353243) (lf 16980353243)) (node (lf 8657969217) (lf 882795691481792524) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569877) (lf 9663873040) (lf 1098987173883461700) (lf 51131384569877)) (node (lf 68723570810909) (lf 113263120072744) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 860278797419986952) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 738671709728833556) (lf 3457321) (lf 3457321))) (node (node (lf 125356406513826) (lf 864776894657298456) (lf 125356406513826) (lf 125356406513826)) (node (lf 972888033719779464) (lf 131954281152576) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194349) (lf 107764958167108) (lf 16175194349) (lf 16175194349)) (node (lf 3408215) (lf 7453232293481722200100) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 8117396144929766834212) (lf 1335431)) (node (lf 31338833174565) (lf 1638424) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629963) (lf 136353267253326) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104664576181) (lf 129749620686943) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11476885643) (lf 109961632047132) (lf 1098993768940060710) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 109961632088092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972895731106496662) (lf 1117002670965456950) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020102025499227553884) (lf 7748461248061741924360) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1237015) (lf 112163072270400) (lf 882806689014251576) (lf 1237015)) (node (lf 66524279136297) (lf 8043744272225569259548) (lf 66524279136297) (lf 66524279136297)) (node (lf 17181638816) (lf 136352864600148) (lf 17181638816) (lf 17181638816)) (node (lf 3350935) (lf 101159096745996) (lf 3350935) (lf 3350935))) (node (node (lf 778267) (lf 79170474672144) (lf 1099008065007353930) (lf 778267)) (node (lf 565315) (lf 1135043453861691432) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 860278799299035172) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 7231952420594004721684) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 882795693897973796) (lf 2483200005)) (node (lf 10994736881380318601250) (lf 981883680853491736) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 130855776895118) (lf 109962840408110) (lf 130855776895118) (lf 130855776895118)) (node (lf 16712130791) (lf 134149545492488) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 131952334995496) (lf 828755796904312874) (lf 9731956871)) (node (lf 11363464596172608782372) (lf 117658213859356) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1794139) (lf 981896881435787322) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910172) (lf 1098986070345285640) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 48932092846101) (lf 113263389204558) (lf 1098997068682952760) (lf 48932092846101)) (node (lf 105565532897460) (lf 16912449576) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892515) (lf 131955086458964) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 945863679390810124) (lf 3293461) (lf 3293461))) (node (node (lf 2214830105) (lf 7084360451406527102992) (lf 2214830105) (lf 2214830105)) (node (lf 125907840311429) (lf 12080283700) (lf 125907840311429) (lf 125907840311429)) (node (lf 139104127590605) (lf 945860936248999974) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227973) (lf 8117450179329202356244) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 89619861667856) (lf 1099008062457217060) (lf 10134560903)) (node (lf 16040452267) (lf 981890277923356696) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 927851486481334324) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070709319761976) (lf 738665109706276872) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 87970662170760) (lf 14362632278) (lf 7453313365971596410930) (lf 87970662170760)) (node (lf 1098977826827436180) (lf 7084387479601361141788) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1126020867820241098) (lf 963882483328925760) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2056431) (lf 828743699054886924) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 117660831105108) (lf 111057654333500) (lf 14698127515)) (node (lf 1126004372998078618) (lf 1135007169977434152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906676901) (lf 9150548944137946316878) (lf 15906676901) (lf 15906676901)) (node (lf 3178789) (lf 134156257165324) (lf 3178789) (lf 3178789))) (node (node (lf 1351843) (lf 963882480107700240) (lf 1351843) (lf 1351843)) (node (lf 127008023109831) (lf 13423296570) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 909832140437930040) (lf 16040943791) (lf 16040943791)) (node (lf 3244369) (lf 990873288862040084) (lf 3244369) (lf 3244369)))) (node (node (node (lf 110510650499205) (lf 113262784528408) (lf 828753597881057318) (lf 110510650499205)) (node (lf 16107700368) (lf 136353133035544) (lf 16107700368) (lf 16107700368)) (node (lf 12544200349672429731860) (lf 963869282075836468) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8389615707) (lf 8707610875103090622472) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004497941) (lf 927848737836482614) (lf 1098999267303587890) (lf 29139004497941)) (node (lf 135801968418967) (lf 981894680399265820) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766813) (lf 9298239982621621616704) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050817) (lf 90166933094412) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663780156267462668) (lf 79170474541072) (lf 8707836088069808390212) (lf 85837127663780156267462668)) (node (lf 516155) (lf 131954818023464) (lf 516155) (lf 516155)) (node (lf 1108016365720617126) (lf 105014366601228) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309867) (lf 747678906030800916) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 1116978477548142616) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 13826064462) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 134153573490756) (lf 7986896947) (lf 7986896947)) (node (lf 3211609) (lf 1098969579549671460) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p37265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x393e9678e4f02ee05e47134e4f9c9e05cc71c52cf9c9238c40ba8eb2a59b0184965c04501014b2612d824aa4d7159493552c79f864604236917aa58b3f8c8c1847323494b0e1cf8041021649b41db44638c2e118a960c15b03754ad65ae92b497d32fa456251658c920f6c251509f9f0e427c239909692533eec8b2847322ad118e07b84629187230c494832f11153cd679a8ee108e63cc295fc3ab0b4a152a5f4cbf906ce2fa21afc38706bd4af602392bb80c20202649c591012614b412088130f031eac3c043c988360f225aecc93065e0c645ae4c9396e20c7464952b99cea390c0b98e2aa56f013c1e452b5949a284418b8a60a56703b423252b18032008404052afa54a4a9a956c045022a4aae00e8080a5530a9c016824502ca0d82953c06104354a962bd85770dd10a3e0ee828e998b2c6c662836719ed4a8e616845118654a861d680ed08c54a7e345835ea53b1bfc1ce529b875a118a94cca45062e295294bc55f03f1206e40d872790161c9a94ac6e523994a4e0228086a5230c24947c12f010d4a367a4842f1e9517fe8bb842f22f115c605a825885cf15c42ff82e70a5a083438f881286c30e1c1b0528b870e1a2c1b0528982ba0632943c5a50146093a942c6ed0d454a0e0498591014e4a0693a927aa4ff15442c3423d83b6024c11e527d8bc6177c2a543b3873e0eca93dc1db0126090a93cc7070a3d49de2c881db0126493c1219275a3d61caa939c6dd0daa19da938c6ef0d451f5e1d185930fae49be0ed809b04851f0e40587c283f7159402781fa8e7f202c39f526d8f8a1d063d58740a4d7013c0fc5269839e1b54933c5030a39499676984711d99498e29c853b0d2d498629885330d2d47562be91d4a4bf04140bd525d8dc21b7c36e8213061606d4135525b818610fa92cc3850e1607541ce52578e16147292ac6f1072549160ef82d52489494e1cf85550769494612d8e8ca49f024c90b524d8aae16440ed8093241e09048f5875ea4971a1c37c86e8a4871c2c9215249813609023c6c8410f19491e0ef82cf248b012c0fd524383aa147a920c0c301bd48fe07b846685d70e04175523d8e4a1ef291dc037076948e61d48067019a0faa10cc1e100da098c10c523785de475291ac7ad0f07214c3c141b9835a06e406f474d90921d320d0c63903411a1e34386850a9548ce2ce85e6a463078410c51d583c24752361c0cd0d8506861c082010ba209640d082eca45f1a0c0ab834ea45b0e1c34985d50dd148ae1c386950dd148a630b80f705450646303854b0c7e18ba0c7c18f034e0642913c55303e148962b9805907a5488e0f7922180ee486e3b0872590861c92387c70f227519e634586e88ceb19e436b86748e271d8438987dd2435487e4118762a43b1fd44298742a43703542f8844aa43308bc0f74715845e07bc3b187150e5e485e01880d501551c3e387913ea42b1f1c3dd52138b22481a908c52d103e210440741ed83ae07b2907c1d7007607ca906c5f12413163c2d552058b2216aa870c7bf104720c44114fa58bd209e26f0c5370a6209323f2c56d0e3717c42c2470fa41a1c3c2b1901d0ac2447402181d70ab644f42a685370a6a14bc6f081f303de0aa4111822f20f63a84030871b0436086485d8261240a3e9415a90e105f6482401680f30fca06ea904c591073e153429b8533002a0a9479383470126090c1da877ba4121dea902c5370a6a011401680e70fcb0374040471b8a6e14bc11192048e1f158c80e8561223a010c1cf854d076a158c80e855b227a023400d8561223a010c0eb854d0a6e14bc3dd87c30e1e1c6c3bd876703de088c83d821904b6094c3f290baa41b1d9c38d87c30ac640742b0911d00860e7c2a683b4a417193409983068fa71f4c904c8410f75481e2f885aaa40b41ec12d8218a407193409984a0a40304343b2873d90521cf28ffc7d310821caa8fec175016147ee093863723f3052432e91f78e8e203441e51e18702049431c82ed023b19743c988531065045e34484e28117047400a81168113022c00880888b630eac8f045ad8b62148c2d651f581ce044a8f0c5a5014610528e9c5270b09039e07480e703751b0e2f2843e87870e9c1e146c18d821b54361477183ca0b348e94007800e000c8f0471f8e3e1dc23e7c80b0f9d47ce12d8278a3e321043e951ef874e0f223e3c70f0f8d47b61d385650791477e1d391dea3d721043bd51e98046046a8f3c7c90fa91f962c882408e2f1c5c3f24001800e00048f2c56d07a1478e21083c8902f1c4c40b47c98e261f228f0c58f080907d60ef82cf03e91e3e1d383c68edb1db4421878e8faf10143eb877ea3bf15841e451dd83be07d28edc0eb02351f5e38d87d683f3077c0fc476b90821daa3bec8310ef907f60ef81fc8b9704b4098802c8b8f172c29885c6a3b304bc095802ca3af057c27151d580da086a1cac37d072918ce16280eb054518b631985330c59474e075860d054547460d481af0319473e36c83a90756110a8e6c183030a06ea8e5c1ab036206328e2c46f227107be0eb81eea387470c8e29037055a43ba8e1d1c305560adc80851c988a2251a8e3c6db0daa05741af51c5a22a470e81282b121cd470688885f1222546fe0328069037546f61cf8479076546ee8dd91bd006200d476d51bda376390401d8e26a37700cc01c803f1c51) (ReplayFast.packedGroup 6 0x73c281933e898b1144262417d872a05f49b4c74f0f694d9e99683b6a5931bf4964536580de0fe29b1c6110c9d4d860ac815b00594d7e30592a0a6bb06ec17d826aa6b7158431753598b5e4d5e39a8826a6ab191437453538d1e0d7c9a8c6110dd14d3e2e98256a69b0734944534b8b0e4d2640b8760a68f1a4c1b053458d1213dc35f531786ea4c5a9a1c6e304d54d0636f8360a67f1c1c28e533d8b36092a99dc5610f1d4ce63789337872a4cd6352933390521eba998c81710414cbe37e850125a54cb63b487c4a6570e4c994d2af02914c9e8ec8308a64b1a54273532382020512990c63b263f04a4245474b90061d2a3a8c751109d13260ab84c8a63b0184918531b8aba0f0297ed2fd07294c660938148a62f1bc41ca53158abe07da989c57d07d14c460d880dea61f4be490f85aea61b10340525267839e499a985c1690d2a1392984c10102f54c1e1ea84410dc6128a982c6f707294c0e27c851ca603176c2fd52ff8c0e18ba97ec7370f694b2628292c8a5cb011c0fe482d8f6e20b296bc70d0f754b4e0e9851ca593073c28e52b5a3ca021a957c7470f694aa60a8867f25231144263525589ea117a12cc5d304b1492638b87c0a47719fc2635227839e147a8fec127028947ee04e80a3087d479602e805f037547860d28810a37b17642204c938bb217ea461c3d5094521de02391dc90db0794954485b83b6324a42cc38925210b9e0ec82e690af078495741a1863e068242ac4ad23f5214e0f092e490a300e48fe484986424782423c50b25ad210e1c592d28faf026c3eb484190da230a41cc1e125910f261d583c88ae30e0c2b8483190ee4ad2417c37d24a920ae1cf923a901b164c924480b87424792403c1d7244d07ae0eb81ea872f0df41cb42578706095a11fc1db047d090e0ed82428483076c12043cd87420f321e9c3a107a50bb61c082ec841b0764106420983b20822105c1d90415083e0ec820e84b30e0c12c425587060952202c3a308090ba61c082e8869b0dfc1a641f183ae07c20f9c1d703e50a460ee829087270df41c9439186fa0e421c7c37d071d0ed61cf83b48f7301048de43b1873e0ec222bc3a508ad0f3e1d083ce87a30e841e8445b874a116a22ac3a508a9132628584c8898b142c26247538f721d4a3dbc7b90f6d1e963dc87a48f3b1ee43ce47798f721de23a4c7b90e91069640681a48fe320343f8474f901a1d3a3d5c80d100d1cde40687368e8f20343a3400f8f56003a3b4c7ab0ed11cd63d587348e531eac394471990161c62399c80b0e651f9e40587e680b720ac02d478990561e223bbc82b0eed1fbe41c87ee8ff320e43fc48299092211a402c84910091fb642487ec8f4321243d0475d90a61d7238ec8530e39200e42988028feb214c3fa479f90a61e7a3c9c8530f2520264148808900320a440047a990521ea23efc8310fbd1cbe418872e8fff210c3ff47dd90861f723adc8410eb51c36420870c8fc721043f146d390b61b4a409c8550da5204642c86d2901f215c369475d90a21b4a302c82f0c0914b6408852c8eb7203c2964759902614b20d2c75b03491d5e3ac81a48ea71d740d247218eae069238ec7530349016e390805a801f1c7400747198e32003a388c711001d1c36386800ea5f701348f7434f86fe0d3a1a8c37f06a1131e28584c68913143424444878a1a121a245c50d0915100e1d18402880f0e8c20344018746100222cc3a508b14b9e0f192e6a3c70e9c8f152d5870e4b521e3c3a7078d4a761c2929ca54f078495352b7874e4ada95fc1e3257d4a7e1c3929ea5670eb495952378afa48da937c59324dd48fe30b923ea5f3155c907522f86fe48ba912c3a1244907d602581f484d70e2c13541f783be07da124c1e3049109360f1824c8497078c12543c5874e0f121e0c3a7078110661d5841888270eac209441187561042319c1e50c650c161c4830486130e24184430b87120c2a22fc3ad08bd0d8e1c3836286bb0e1c1ae435b870e0d6a10dc1e10435085e0f08216843b078410e424f83c6093a14fc1e5053d0a8e0f282a288cf0eb42334461875a118210ac1e104290fa61d483e886070e24181430787120c1a153c1e5054d0a860f282a0854b0794152425183c609421f5c3a907d50f9e1d483e687c70ea41f143e587520f9220ac3ab0829105e1d5841688cb0eb4232439d870a0e72970c3a925c14a1e0f19286a48b158c92241fb83be07ea914c1e52451482e1c4920aa5ef01348ef52f5808a4aac08952f380ca48c2978c4210b911d1641c8744843315f410c52ef899e06ea3aac75503494bb67c390a308f2425a936c10d24da0eda3bac8390ee94bae3cd87fb901a1fea3cbc8390f2d4ba60ae8186a5cf097404e824ca5cb01940649230a3c715748f152e38b6616e42a552e180da15f41f552df83ca1a2c34282a681930324062802c876f0e7c1db52dd803214d40fc5299a5a217ea646cc8d2532282418c8b54a5330cbc94c4c8d94aa323418e8b6888c70eb423152db83be011c953852f03f14b660b380bd03751d463dc8750a5af055c3418451098d4b56345835ca5a7091c1ae43c780920f1a968c5d70baa152a45ac159005920de41c883690ef21dc45a8a070636281245ac33306422d4a43bc335063e0cc4521486d90ee21b419988b490ef0cd41988876a59f3ad471d81731ca1)) (q (ReplayFast.packedGroup 6 0x1dc46c74d7d9afa361ca3a8043027e088c40387670f8650e46c48473076d51d61c3838905520a843068d8ea8e70e2c1c2827ca8e31d7c3b387610f8e1c9c40b880b8ada015c405546fa43e16aa003c057000d51b603b881b0b091ff63a987fd27c9514604d859323cf10bc2024007885e0f42000c42f000e479c000413f827e50140dc9450a8d715b42c253318a9e15b42f88585266216aaa34d1e70809519ea0f877f0e66508aa21d44303e1519604980951ba2501c6f75463846200dc3e287bd0e52205c03c832124fd518619083331799517e29c85c8a8bb51742a985511b4951766fb85591b511c863cb8720a8b7156c31485410b81516629785390b89515e09393dd28ab47dc0a254538ab61adc314540f8996117a5a1d40f168551362a0862aa6cf4d9c0f85449870e0e241c58215003a0a9c29d8216a8570a8414f853b003a0872a13c387071237fca138dd6a843024c055480b901601dc2228584a80f0e1c1c5934b8b4a028c1284dcb8ff620426e4d3490b0937162c984049b7b00448f74dbb8e2e1f326dcc5532696201a6dbd21b03dd36c628780bb0349367e3e487109b271f9c3b347198e321d9a6c0c57d00da08726bbc55d23dd04fe09f8d93289236e46e5942b1b3e35dc01d8d809aef51246dc8387071636dc6e4855d083a36046de8dbb1aee16242c9824b1b6136eea158dc51b3d35de04a94491b721d7c3b391f10e661014055842f01aa36ec6bb8dc387de0f1a6dbcd81284250ac6cf8557289a370ca0382a925f21d8c41185af0d3a36daa28c38b070a09d2a26d42b1b3e501c154944d288a36e2a27c063010d513609f8d93289a372e97b8dcaa89b04fc6c9942b1b3e501c15494491b7201348f1841b1b9236f46c08557284200ec97c809528971d7c3b3876323e21ccc4118405015611142d55449a856367ca039447855251162ac804303e6510e3b394418f860ed2a1ed36902f537069b381f29b7f15b41e6413f827e372a6d9c06307d104fe6d99407055204fca158d9f007e51043b3873f287a041a6dac095242d04fea21942b1b3e00fc080813f1b8211dc23c813d1b8636e46bb94410ac201243b38d8107921ccc6de8095015d04fe09f8389070a19ac1a1413fa88603eca1594071b6a04ec09f8d771b82502c6dc84731b7e50e416b54439b665104a0382a92856367c01f87670e7e50f40864cc786ce0dd46635441a856367c01f8dc5a882154c6e25441a856367ca0382a903e550fe1b78bdca87b36dc0b98d80a877182c3144db381c603846df8db328730e1c1c4943781ee185c153543580920f12a10c591284236c22d4c8230b5150ce0f59431a83a02aaa17c56303f150b612582490a62004c0fc542b9b0250ac6da9407070e06b40d98389070a36dc6e582d51b26061c0b98ab115662ad418d836917d2188c563542ba80e0b446e55429870e0e2c99e54278c1a0a82626c367189950969ab80aea847024c0575421870e0e2c2c4858f04a2028c6de541f869249ee2c8927aa83b1cbc3b14acb959a2b2c1b48adca837157421083c0a83315b402b83d2a82f15841e354158c06039422b541381da0462a05c56128130fcc1e35407a812501c6d95409a826367c1c4838528120e24a058bb2a8274dd46e5540b87120e1419f940aa5d74bac245540ba8160e14a078db4a823182c959540fa81e0c5c18e8a32a81f280c18c8b46a81b0e241c2833ea817501c6d98389070a502c6cf9409855a5022a05cdcb280e36cc1c48385248a364c1579409867e36d20fec0470ac607f2a03c38707120a843068dcaa80b0e241c5940380c208529f2c4ad27c950061bf86810eb94cb699681eea6a318549a853ff8e0e4b4a9fec1d324f14fee0d784e6a7f3072c0c653f780f2486c0f853f5a47a0eca9f9c1690d2a138a9f8c0bd017e00b29b6c6fd26d94fbe0a78681069d4fb60ea9256a7d7192c18553e983a6147a9f3c63b02520bb29f2c1270c6e12229f1c7970f450a568ec802d052a0c1a9f0c321024a18e417653df826612929eec6370cb14f6e092812717ad4f660ac818681e303d407881baa7af0634944815b049d4f560228114a4e319fc2759270a7a7071c1b986f1064a0e4a9e8c38702ba06ea9b8c0cb0bb24dc29e7c15d06c14e0e12685dd27054f362f280cd08814c36063930ca76304a49d853cb809a04629cdd39b07694f262cd824c89931a0c26453c782ba4a7a9e2c60d0c5d497e0a884ed24bd4f0e0d892e706c14f06094863b034a1e6c17541418e421d140a053bf8ab618aa9dec05504194eee075829ea77304cc25153b78d4220a43c253b58f3a1b4a9d9c3ad075613829d8c63b05d54eb620493aca75f4eac0a453ad8daa1b6427281b1087d4eae3a28720a7531d4435153a782a2131a9d2c1b109c94e8e01e93a1876a4e7e055939d8e6a1f129cdc5872733205c3de5395831e472c0c6939501bd22d622081bb07b222d29cbc1cf267d4e56022807d26c14e4e9948396a723039c08c5353870e4d4a9c7c04523ca00b29c6ced71cda08b4754538b808a4e268f28080a70f01241e153858e8a1ec41cb53838b4a10fa9b7c6fb0b7a4dba9c0c3d908794dfe2de85faa6fb47541fd537b808a04629bcc15f09f206329bbc5310a8218ba9bac56303ed4dce8ee81f7002637829b8c3d908814dbe35f86df0bf54db6280851ca6d7) (q (ReplayFast.packedGroup 6 0x54ee3068628aa73028426984169b83010c6e055378df219baa9ac1cb248154ce0e6839c9a6b10bc69a52b78aca4adaa98c4691ad954be2429414aa5b0b1c151552b85762c9aa94d3e52a4f4f74a92c7f5106553562b194d4a913158c1689488aa47158ca8e552180461062a8fc4210bf5547602381f888af1e340ee875b0522162422b41fd85a207f2a8dc04929c9546611781f0aa2f158c16592e4aa2b0d7c127536780864d9a9fbc05527ed544e3e39224aa2305149578392aa1f012c0fc550d8046004c08a550b82f202ba9ccd39924fd54269cc83b4aa0f012c8ee55058f8a1cd4a1055038552022aa80c42f29a553fe9ce80aea9fb3094615845118615376a6e87bca9f710bc40f91f1297153e602292ab023153de2b780550452082a90cc553243153d62a981eea9e7166c12754f180964a5aa4ac60d059a5252a77d39d076953b66e593e4a9d74eac0a154e98abe491aa73c04529cb018404354e39826114460854e18b36170aa6fc553241d537640b8582a9b7183407582cd054952762ac949ca9b31954a6bc837101d535616881f6a9a701642b983d0a9a30cd442a545f8a5e517aa67c42125f7157497d54cd8a760a8a3a0c7410f89532e05185a50831532630682a4a98f4ccc35054c580864cb41db54c381d60462a60c60d0c614d3e05d934ea97f4ccc35154bd85de0cfa91fc3ad247d52ee0239296a95b018c1f254a98d2a05a41b04a5186ea0dbc52853378de219fc99b531380da4c4aa52c7010ced19e637d8678a8974e642c253118ca6089c2c351e781e24a6a3f3c1a726211cfe38192d288af0d1c127410b8e7e1f9c08584ad08ad216e02c820a877b1e841a7410d8092013c01780150022113c1de91e71cda0434932842108363b6476385570e4e216c76b4727812a163ca25410d809e012473691e701c600bc3938ec7012a3ae415e8173015e043439e8730a4a315041274727809e012473691e701c60ef4017841d1db2155c3935201a7e610628f3c049009a39521dec049009a0ef472a518f8e0219bc824c6e30bf53d2e25d92789e931a2426f4db58b3617226d6c59b0b89202e12d93c8877b0ef403883c10092013c0178015002600447368ed70aa6202c2368ecf07da3b0c2b6885b0ebe1d9c3b091f10e66205c6d68db51e9216142f485c49e933a341118e8124a24f226dad4ad284536b62c4859b0b323a34763809323cd202e0248ed7009e39b4017880a90b7154c0f981ef056a0aec1118e951d523a0417794a90a76086a405c55301c61c9e75c82bd02e648040f9471b8b321052389c25b07a7093429c9230877f169420b43bd80e20f04024804f005e004c0088ed91dae39b41de8ecf07da3b0c2b6852904463a041df83d28a53153c3f2845ba69207ba1e9c54f074a08b410d92311d520bbc12992511d2a180c42d43bf8a9e14e4a5592f90ec6208c90385911d1a494412643bd88da303a038c049009e01340178013002214bc2a685310ac215741df83bd1a0a0f4c38980711db239b471f94ab25f21d8c411845b0a56481a22dd2f90ec2205c3b188230ebe1f8c071920d1d8e105c20a84bf08b6120c1f48ec3279a1f9411192311d0101c60088013005e0f4c38980710a523d7a38ac25b246114a62a68f03045e14c40f78761102e14bc38a85290e351c5611781ef0ebe1f1c3b387270ec2205c4058f4907d2120c3b188230fc6038c22d84bf082e48347a540718022004c01783d308e211b4389807120be416482a8dad0a6215342978db52092105c2688b75046208a481287151ffd36d66da8735104e4832038c011002600bc1e987130a9a08bc0f787670e4e1ccc06a807b00ee00240808071014d435e06a80b08e2714c429791b920ba3d7476b94a50e25367e04a80aa8e2700446cf92f90ebe1f8c3b581d701c600bc00983a50e2642a402a870d0126025486b919d082e12fca5d8253041614a42b9845b231e120c1f454bb80260932389c0110e25367e11090a90e2748c4129825b249a435a1e9cfe71caa14c42a6852f1dd60f4c7f48f7b1f9a08bc20a81ef085a1c4a38ac21b2462098c17b84538a221ba21e9cfe90e2a0f4c8f8881f24190f4e2c78095074a52e4203842d08a2114c1f38f6d0ada015c1e9892d1b3d1c5604a8714a42f1ccc90b54b9812a163c20254b78ada015c1e840078ada001aa5ac2ef043552ce34586baa96315bc9de54af8ada161aa56c1731d7152ae15e8eb8a9530aa415d82a305de3aa2a53c2ef0545529615e91728e831d0408554a38c4e1aeaa50c0a101460d829efc64d27bd527e1f183eb00c60ff2a4ec04303e5526e01d80351c6535fe1c994850cb11db609f8525844637da104cd7f0ebe07c42928521051e1db41044d7f8ed61e346bf5499a62e1c743d6417d838605f222cc0e50c061162a4bcdb11021525635b94938ab618c2a48c58f0b5d081e09f81d9070e0e2c10382050eb21c342c4808d04a1523e2cc85c8a91b19ac314548b86d22edaa44c66b0c5d521e335862ca90b1edc41f54838dea520632c883f0f6e0e5aa3fc6f5072d2e965d28201165551f61ba8beaa8f703b408a54798f1a0a3aa3bc53128eb15043144d8f8e3e1f126bfc2090a520a3a6becd7d1b1e35fa658c36f1961363e6c78d8b870e0e2430682cb054135f60f3945d1afa362a6c4c5330a8217226bec3891afa) (ReplayFast.packedGroup 6 0xdc41b98ae8ad1314c42f356878aaa560ab24c53d2c915a162ce8414ad07004400980cead03167c126567f813e06eab3ec54908c959ee149929f2cf306bc183567780460452b35c3212cd559d628293feace70cccb39471d8e3a1d0ab39c4af2b511fb622887ec8ea319fc27781510ea159c61d693f312dd59be2cf824aac4f049c31b84af065a589aa2ac637024e515432e566b8dda59aab36c4af2c4d59ae0df84af02025952b34c8332b39599e0808b4eaaff0a6cabf56658c3e1862b11c6e30266588c9ef83a924fa07840f2830aac47177c2f186e3075a588c93e81e10615598e1b8925eacc3527c1fa48d391aa234c2a553e784024f9a22ec45d0c31597e0e18375105e5214ace471d82a21c72b2ec5050d7d596e29d85410bcd4a160df9285072559660d4851cacaf071c37a9654ab5304040e3837509e220bc942c7b10f6a1d143a795a88ea305ec3a89284ab9b0494ae65655824a18e4b005653864a2f1ab28c1a90941593eb278aaf06ce2ed2b27c37106ca2aca097c307060a04bc918564d86ba55aeab5835eac970594126560d89e25832b24c5430bcd591e25d93e8ac8b0404b0056438b2a170ab20c15d05260d7ab1fc1e103ca0c12ad4d5a9028958f636f86d90d751fb625793e508fe1fb43fb563b908a1a8ab1cc50d255219fc409c805102558de2ca85c4ac6b00d49109218aa7b1784a9e563395860dd461b56318a064b4ab17c6e72c5b039c08a5511864a5442b15c377156958a66048a1f095e3002a88c1c72a21589e0819600ac4b0b4435d551181fe0dc4a8841318942127409883e6a8c30eb41d4849c96bb51845ae562383ca0eb430b854a90e321bc438854a91d3239c474854aac43040c0a5561f8206160437984af02955876ac38a17144a04144f8465f8c1618ba32dc65f0d8e196ab0dc3692c331a043515617819e06eab0ac201213d579625195e50939584e04e824cac23040c550560f8cfe0544b06c6a32c171d440bd56098de2581e09386b8ac0b2ee419b8bceac0704040bf5601a8aa1962affc023003a033aafec4b524f157ee149920aabf304cc18555f583aa4db2424c2011091320e094848895b7320cafa8ada990703fc0808c82abef0404a2b55f582062c62ac3d5f52b0e2abaafac0ff02022efaaf9c6d90dc60cf43384b5b824a049c5ad55f1867619c2af7c1a709c557b622884889a5b34b42578d1cabd748740a455e9824a0c84ae480b0abcf12d49dc55e5825a1192960c1352581578e149929eabc30a4c94f95df835e0c2aaeec1252ab11c4603b87250e21576e957953eabb318dc24555d7824a0512aeac4f709c9206e02b881b28d5574e0738134aba31b9c371830b2b9f0d4c0dd55cd829e4eae9d58144ab9703cc0dd51f98c7204948fc55c9a3ee0522ae3c32506322ecaae2c16902c21192ae1c0352432015c91055c1829247dc32c55bf82660c22adec4b70ced56ee00e8082a65b010c99645a98b521d8a42dc57310b5047608e93e6ab7306a425155b78352147aadac1c306ea20baad9c8050f5d56c60788464a65b4cb444d55ad807656b4a1055af807602b4ad6d41d03dd06061f9856682ff05fc0c98180ab5700fc0f754a38dbe1b64a51414b8cbe20f43a38147829606540a355a9833205eaad3c445166556965328ccf06663432995c6f50d73071c99544fb89f61ae2ac7c16906c548f6036923080f748f403d406980d2563aad1c0552b055686035849507d1567e3918076ab3b1bb432c559b8026006c04355998c7204948f055978cd6159aacac06100be0c2aac9c32d164d564631685668f9f1dbc3e79224ab1f0bd410d558d86362862ac5c321066a2ca2ac4cb29167a0c84500481b903601daac3c103157902c631c865c815b02c400180acab0b0b140c35583806e01dcac0d23d105555fe0ae835eaafb1f0cab24bebaafa0dcc1b28beaaafb2f741b68bfaaaf7072c0c3557980c60f9aabbc78d052155d6a2583b4aae705cc561557185860d7aab7c75d10661962ab6c01b049955ae04f824ca73715449cd5457895a515a9e0c50d2781557e322955ea41b155c9065569807614a29b3c55126cd435e01890d6a40f153c9034857a80a215a6e0c5591b8154662a99518a96300ec0f74679870e19e2a06c2d328191f962a787e4a9231554a48549b8a9e48326d8c3831b614aa627692a89137156444d5219806a48629f7c22929614de6021949aa62f0dbc9f75303839e4c0a92bc1c3262d24ae0e7937890871a4c421491983a2495a406c1db101922b606191bc9137010c1da48999136226448c8367115922661b483751131226e485892b06de226aab3c01700324b42ab2c5511055558e2ac847b1b81558604985910481557e2a485470b9600b41ee84a2a72b072c9ca555d80c60fc494953b98c9a4ee2aadc60d058e18baaacc63905d5555e27c9396aaab073c28c5553857639b2aa8c6e30dbe1864968554f80d60f92aa6c59d0831552e2ba83e6aa93019c0dd5547839602fc0dd420b8ade082aaa2c13f0446087c6f15543a6a20a92aa0c0c3037554fe0e38144910b07841d4857d0d0d220e44188850a952b360e181c9038e25ca52dcacd2a7e315407f8a5aaa7f04140808a32959b27dc566810315dd0b0614182c0aa7b17742a553ad89ea10249d6851d034e06ac27286df087d146e0ea870b0a35)))) (q (q (ReplayFast.packedGroup 6 0x74436f86d90d7a141436f86d90d7a34d403f92972c920fc403e85952dfe10f420f85c50a663334b1782de999b1b7c30b94a119995bfe65996fead3b3c240b98f0ca88715640219442aa8334d4a5d8d3507e601fc1f881d3265e1b6425d84b52592147427b86b700fa5c0437183432bc25c6c3739637018610f4b17969d01420b7c1789540ae3734d406096c12c5e52ec598972717c65c6ab93d71b2e4e2fa4b9485812d16338ab94d1a908e63f9ab93d09f20865c7e1119186adef5bdc7bd571ba2e6424411190369f834214813822322a53e0637b86b89ed7461c11190969e1b3dac7c082231f813c0e7868f0304463d72107c059041d3c267848ef704463d0ab8bc6df0db20b4c35d4d35a4ee34d42fb85d903a64cbcafe80df017e5a541fc83a729465b9c00b91eeae231cd441385acac4b0ce493a54899c9e52240bc822f2e2555ce161830aa9fb074c9205489adde4b3cb8e81731eee08847c24e7b9cf65c4411782212149429e85383428aef15dc10b45f58bea5b2a9accb6917020ccc504528585264b5269acd3524ef4cbc5fe52218aa6015c91052758dbe1b6437183430d76429e163830aa0cb04049424ffd965a28041998b3c9cff1b7c36c82cb0d7534d669a971a9cd71b7c36c96249a6b5b7c83297172d720c3434c80d10dbe1b6425381d3265e12ecb2e84b509ee037c92080bd017e0304b2d86bb2d025a14b4a82772912117c16382d3066e46ec85396ef105a34d473f90052e3a3ff493b85570692403269ac5f11cd653f469a50a796762a5c5948b3d14022cd40df81010de6595282dd24f24ea55827fed00526b25c7273fd2cf1d163a4ca338e3a9cd708bc1148f612ae63bb2416c82d214e416c1108ed4905b20b473582231cfd20b61178ffc8beb20b42fa5637996658dab8bd71703a209b42ca924119665c7a6e2c09b1b895c96b458bf697c72fc455e836717c55ba600b96e8ae4711bc7664e7b9cf6399c1118ed0ae43189cb8fd32f0b895c7677f82211e155c6eb8b971983a24a72b8bd70f04ed5c562ae96369c5738ac1118e3aae273bfc1148eecae23415c1148ff8add7427c11096eaae1f0304b86c1d301bd41962bb906504c6074413b521ba4360d0ab85ca0b171e0ccc5b55047a08e08a47fb4ffd9ffa08a482d56c785c25b1c16c56fd85c2486e17782de9cfb00d403a921b03e5395eb858e7d1cd2395c1138e5c9cfb5bf4116821f1cf95bf6b7e8ea4ae175c2c118822504563feab85d70b1fde08a4810570b845e088483f57098aaa154482d57078aa6155c2ac9184ae0b15dc91857038dbe1aeab80c57704c648c2b7fd32f2c6d5bf61118e729d83088c6dc4d359d823b2c69a8ec4adf7448c2399138adf3395475f84731d995bde239904eadeb002c03a56f3a07e3fcc1148e60ade33a2c1118e6eaddf5bbc75a8e5f044639d2b77d6ef206608a47f856ef844208bc84656ed8fa61012b75d09f04524172b74c02903ca5af608a82dead3b1b9cb1782df05c25a741a1829305e25af2b72c6272dc95b9e36f86d90d76528cb72c61f25a15b8e667832f14c95b863119536adbf1b649f4506584c609dc10b8337253940168028229045e3faa802d005044241928bec54f0aaa45f2b52c2692d01488601a922103e101ee415803700f5185e0f296a481ef185c07b5433812650ca725c03f1c955b762ac95aca6b31644049935901555b6e2179046a34f3f948d3918520b611cc6e04d358be234d2b6cc6270acd5636ac68becad731b7c36c86beab1b2adc1b38bde96bb2d74ac68a2c97cb070c5f496b906ce1bd41998be32bee2f9265dc151029e32eab6bcce519ba2bb452b8ce3191e1bcc08081bf2dab0c84b2a56d3838e0cccb6556d186ce2f82977c6e702664bbc9ef56b18dea5ac41cb56c18dce5a360788460ad175b045614d25ad165a3468f84ab1a49597636f86d92cb9595e0809656ad9f1b9cad856cd8aa656b2b32c6df0dc65992b65c6f7072d4cb62ac932cad930c6c1998a468287071c0a156c781d604522fac6f70be95b1636c86e32d87188c33856c186ce2f9ab5fc42107f15af60b581baac974b54b25929ead7706a40da80dead730d9c50d52eb8c724bacaac5689ac5e0b82b05ca1f020230021fbc3a9074e0fda352c681029e582c3524ccdad3a0a9a4ffc1c7038627fa591c2a705bd2b9e591836906ea2b9a591cb2306ce33321dec3bd2ab11e96373859f04a25a2404e81ba8da70dfc31c831505061b4c3ce87a52d6f5564b5ac199069d5ace280842aad63521432d55c980b20832984c1272b924f723cac4f126110ef61de8794ad5f03a408a56ada2ca152a57bc36b06da2bdab55c7890f311d461bb87509f9f11447e756698eba59a24c3c1c7037e261ab54c5950b8143667ce90d9056a404ab53c8290d3d5a96b4e802cad47040c23f40f781ee1192b3cc2932cf20d7aadcd5b90a3d5a860d3851c9b6f36dc03c569f897a4ff20f6d34903d956160ae958506bd5a7637395cb81de572ab4dc6f707255a2604f9688ad331bd41c9564987525922b4bc55d07f15a562ba83eaa9131b7c36c94890d755a4e30682a2ac930eacb249691818610f2b47c3490fad488e01a9222ad1b12bc2568d18ad1729a453584a914e15a262cf825099ff15d41f14cb38a5e5a22579ccff15e60dbc6594c9b824e049464d4ae986ca) (ReplayFast.packedGroup 6 0x39abd6c50b2f1a349abd5c7070a2d5ea628580d51a4e4ffc4ec57a79a16340cbd2c70719255e7e287979eaf370f3c700804d0aba10748f743cfaf3636bc1e78d7b0a1e226c3de87dd2f475e6422443cf808a5e6c6d7850f11361eec3de87c70fba1124068808100a7143c286805300c60f3c70157a191365dfc22457838a1e5e0abcdcd912f3635ec01e850f2976389492987bd2f3f1f74223979d8be23882bcdc03d0096143c06a84490fba1ef492992971c495e6606a8d90af2f180c14744078b1e101abcac03100ed518e2b780550f76518c3b593bca3f717648fd93c8af274b94297931caf2359bc9a5843e846b13dc9f640b1840202c411a8779107d5e3e1c486430dd153460e2807329a10efe05183beaf1701b4bc5578d8e0e176428e81ab08815e2e2be83e6af134d441505787953e01cc4fc57858c26183c374578391365dfc223497d837e07044be578194ca27540398b74aeff1f7c3df577d8c12181c374577b83925d92bbcc67f09d61a7abbbc10f0222032212cc0bb04b1487608084ab028a487424457758e9a1ebc1c757738c7e18f42a557718e0a0cf4a99576f8e024b8c31e861b0ce15db62f2928724b55dae31b84ad0cb95da61ea88c3036a1102bb3cd9f23fe52e2bb2c6372905576609384ad2bb14abe95796caaec70f549e65761861a4962261c5d30706142c3d887b50f5a1fe46d8875d09861222bafc5ad26ae02b2baec025082d5d6e30d9536aeb30e241a188312a8a3682babc02925355d5637d85faaea7190425157518e0612ec28b574f8222063a098c52f0a6604c4af28465003a0f9aba6c59908315d2e2bc86e8ae935d0c20c85310b321e3c2155747a4c61ba2ba2c53108315d0e21484252e8315743c7573f8aca1e3ab9ec46f23515ce60f0826aae53319c4e08c5f888a317a9a1d34306155c862819554ae2f14bc3c7570b8b024442b84c06707c95b460e48394a33b46748da84c123515b16275845123495ac60e496b0a5fb072497e80d8a8eb156ca3a85c288470eac1d385430a6a170c21156b58c16117ab44d729230d59ee29785390b855996042805d00c61102b2bd3ed04fd591e127826aac4b0f8c1f48067087d522e5da948b1791588e0318084916b110408888b5005a0f8425e53d3809a0f0a3d0c3730de252fc9e943bd8b2e170a0c9c19503260ef2175c7b10f5a1e5c3cf96b505d51e1636f86d50bf50d463c287830f421eb41a8819326095776381851e8e331c640f555d586d22a6a313c3a90c4d2d8654e8b7306de2d82590c369164109a613494a0ab7f1564b844987838a261aabfc6892ba9546619095dcaa2700d4a8c55058aae52c2a51c7032c8d4d76347957ea51f1934adf523d8afa48f2085c0e3021549de1c5935ca14f4cbc9c3507d8bca176413b4f8194ca333c7c08d0a8c3f187c93b4e7faa0a113269ac6b705c1210619783311519187e36c861f27d1189e2ba854a8c3f429c69a86272d8a01f4b8c86e307e65c0430f8831108258fc18282971cfe5b6483e92d104ed2126b85928f10923392947c331066a295a30fd0a71a6a01fc30f94a303f149d63dd90b72a26418230fd32f2c46187c8538d3507e65b6403e9701094e189cb62971900de5894b3a928f0dc658fcb3d96e524ea2284b688920ac4b09dc46c88d724f9588e853963caa0b1f7441052758bae17543719274a51f305c55c8a2117de2f44b2b8c0ea4eb58fc1828309052e047c2a5887d12a24cac49051a7aa0a0ed2853c5f70b2a5c8469a94bb00fe189cb8c81d3259209dc0609688a0fb1b8c41888412c7e0c1414b927c9ff300ec11194329cd7089c1168ff897cb420c111902491d341f48a08223203d21261978a7e8c4f212469a88e90bb6528413986e324ea189c30f86232ace2f92666c015003a021a5f2d0a7251e0d0a474c84927fa469c42485db1cd634d4a5082730baa0c3403786e3094e0fccb6c92750c3e188c1638ccd214e592c08f9675265e23a4b118be5157123a62eb85d510e223a4b11c8d1119e5b9a93ad63d234f17dc424c84924ed3336311861f0c4e0d0c099962329425892424cccd2d7234d403f884924ea0fbcb4891a70c4e0f22b2ecbd504022eb293acccd1cd61b64b6c91a727d221242f085e52c92177430f854b004a333469a96b907e25a4499784f7082d212636c884927d1469e36c8ccd2e05455611b87750f61212669a83f3094e3334b8b8e6b2d720aa499784bb096a13dc8aa965b08be49d419b91a7182e30545d58bd11442212459851a7982e469c5988581182949d613b91559a6a01f40e9932f199a5974b8096b909ee12d425d8e6b07e65b642539717061a01bc15486e3018209b4b60834324ea5994af0811f2e724552b9dcbef2da22ae2b9cc5e30bbe5cec5f4972510e22f8c2f885f30296040455c5155a2aa5ce45f48b310b02469ab9dc5e30bbe2fbc51088e9a65623a2b9cc94d129649f2424c5f10be621228aad03522aa510cb9bd08f206a088c8b85735802e007c043573384465ca2b98d14f2e56510c81756df80c6552a666cccd2dbd5cbe1ea93b8accb0a5cb32572da58e11e42358fd4ae57459c8448223205d5c9e9438424ae3717846d99690adff01248f14ccd999a49dab17c55d078d55060a492af071d52860309704999b1b64aa081d1199a1adc28e4ccd9a6a550406d826d066e)) (q (ReplayFast.packedGroup 6 0x499c684440180a612c420586e30802182cadb84a088031b8ca3085dd00a657941ea8433080215843c780170c4d10062ec80530a1624e4a9e85630ab6230c2008d5b1a4d102e25880530a1610fc22087d507aa0f7c2058a6f0b4e17ec28b92271a121404921850b14da335457f8d271a5604042f896731b2e34a495993349273142c49c440b875615843c783c1002e102a537c3ab00a6145c461855b0b32107cbae48c39bfa385423c846b1b324acc70648018756156c92447d5aefa182c46144b1896210fc204844107aa1f5422083df07aa10fc20784090756014c400892f0a965ee4461c607036e12823eac0530ac2156c2fd87d5118637d46fc85f10a2e132c53793351a59230e02985610ab61f546ba85f10a2e384c265846b1c151f566fe8e1508d611d470684cb1c3512c69fd87d50962200626585168fab014c9fd860b0dc651842ee85e11186152a258c0530ac2158c25884011be237b46fc44018faa10047028da70be25e0a3ead1f10f761f543ee8801113636aa258c0530ab615842a68e071bfa12c46c653fb8dc64fecb2848c3ab6e1b8c46193ad125d5ee634686e9087e1914207854aaed31b6436b9768af6f4eb46a457b5833e065c2868cdf161229e41ba925726d21e52bd9c50d1a955ec69d687c09abb35748f7416382c600b29fdc6df08664fec25044e7836210d42735651893e12740da86e308814cd6aee86412ca10e4e99a8392aebb5d742a557af8a0235123a6d2430a1a142c67d9227163e0dd4bd7874d0f5e495abd7c50b0a1a2a3c0cf81970f2a35b2bd6c5011a65102e205854aaf5310ec21e86e32f4f06d425253a5887610f436f93a4af471c9c97c532582d24c92bcfc50d1a0d5a860ea839c8d231bf427b96a12afd1a3634686910a955e762ec843eaf371a2435e57998a1a143c25d8d12aeff030c22056ad809a1e3ab54d78508bd59de1f894fcac4747949494d238a16143469155ef8ed25412a98c01700520452229c5a10b3a114a6f6c5f11bd9530e12d923c9abb01241fd4d159aba12d468a544f8e06145a9b3c04923dd49262cc854a8fbf11243e5c7df0f9512c601e84b10fa60ed2712d77f076938862fb86e89c3b0b24a614e118b8e382637e93e89c07176492d4e01808e513a6f6c50f0802111c6e9c7dd0fa937362ec8dbf8e0217ea6d7c7011b3b190433744f380c613ca6c8c01d022935d628797a69ad71c1c2fd4d6980920fbcb114d5b8be237e2676c04700c60fc4043485180260202404c7c1096a3412400c50f19d91f062868d3a8f7312d492144b18a1e142c6b543cf80c60fd208bcccd0229020e068808880a7045c70080831b3a143c28580531af638841e787db0fc21f1c8f887350962380c6c880d50f721f046b58e088f83106c4288e1c8f731c5495b822f1b5d1c56287850d16ea2e141ea8b888803143c285858f08010f3e0298d7b0a1e5e8a029ce21079e1f6c3e38053022e380402484b11c0613ce1f780868963143c2868dbe879f38842878449088e045c70080490106367428685f11c4a5d041e783f307de36bc70c8e030ada0f343e887cd0ed220042798581096211dc8f18e1c89e700fc4048806822f020c6ce850f0a1a045c70c84790f721f043de88010fba12c422384491c4217c42c08e25079e36bc4049366822f020c6ce80411ab6045c28787bb0f8a1ef43e387690fba111c2248e210a1e14342f88e25079e36bc2798d7b07e21c52279c0831b3a2024a8943cfa9765e646bd41179c42143c0418d9d008213cc70c81170a9a0ed43de87dd0892034422385f11c4a157c6d783cf2886202615e8dec879f08bc1e744f381063674287850d08f21ee43e087bd10021f742598449027a03441e7c0891af5045e0418d9d0082142c08b8e1d08f60ecc3e0880909e605d46c84117810636741e78e110a1e35a43dd87bd23e21f7422385e9022e5e7471241179aea142c28681171a12341c26684f70a22123cb5486e8822f143c285841f022e38226b5c095080535a60418d9d0082356e1da85511c410f3e0208473076649241e74469808e021a1e7c50b0a1a038c22a40839c42020c70484690fb6143c1e78e2519db17c422343cf879e38040418e0908d21f6c287850b0a1a15746c88449012a03542018d7b0faa370c3e487159b7e380a234c50f0a1647c408bc403012a3642041c3cf1c0201342878083299e106c71283c9256e14bc2a6979f1b5e38843b088210be2111c3ed87c71b22541490c9205044635ec6e98dcd00a61c52041c3cf1c020134287850b1c3a5e6c712808327a647bc2998e210be2111c3ed87c7022e3864a988d3d256611a470841178a1a0fcc1f68d7b2832380a041d79b0106102408b4b15874e0ee4b564a878f8e506208bce251c3a0f3c700804d1c4217c4a9884a727da03ec368850f032e068c3648117272e499c6768a870e0635a41999600822f51ec08a80e909c6045c36a86df0bf62c546ad84f11ad554c628b95550a321b54a3d95ee810738741e78e01009a142c28680831c32145caaa85190dae51ec0d48e11094254c2041c3cf1c025e6c712804d0a1e142c2868e210be2020c6ae8d63096a4dacb3b974881075e6c7128e210be2142c286840d01065e946b74083af3638941e78e011c4217c46c8804d074e35d425a878f2f5214dc6bd97ad086a0f84016808301ba) (q (ReplayFast.packedGroup 6 0x5a6232cc5c1086a4eb420087030a1a35222e0c4010dfa10d49d697690e161b3c0cf81970d921964aaa85c08cb31b3c0cf81970d9213e42e0caf9199e343c53284371a0910d6200870b0b8210d428587b7124a12d432c47b788021c2c2e084350a161434491870b2ed21966536833319a9170621a850d08021c1c28586591ade1c2c67d843900a617042ad8e1f0b022e6232cc4010e0e142c32c8d27096a5da232cc4010e1610d4368850b0d921f0425384b50cb220fc3db8cd5032e1b241cb47c188021c2c21a831b00a6142cbb48cd50b8215842ad84391186346a21cc6d1032e1b242f884388b83100437e84350ca20c6c3148052886b100421a850b0a1a1c0c6b844358802142c38184352ed234a22b1c1d30a3110d620087030a1612d4694431b88021b6436b80530a16183430585630e061bf438585c1094e202421a83d51a52170402984010c1a158c38186fd0e16129c404850b0f820c349058a5f06660c6c5254a5f94be0c8464847c188021bf438180530b8218342b1870b094e202436b86d90c1610d41ea850b0f823352404c6d10a16065c364850d1ae633ec6b88a7d124a35fa2e0c4010e161c0c2b185c1101129f6285850d06ea0da458f91c71991291e35193332d312026286850b1ae233ec54789250a1a142c3e084af1ad91f0636881970d9252022e0c4010dfa1c1c381856300a6182c36c86d7086a0f5425092030352146427486d10d9e142c3648d1b1a52349c6958c9d14da0c8425786591c2620d42f896a68ac7100436a86d900a6182c27384090ac64fcc8eb84e3034e06c422087030e0e1bf438585190b820f5457c8053094e170430687c124160c3468788091a8229fcad48ce49013129c36881970d92196441f87b7101229f452b8a512d35202625386d1032e068c3649601020220223e0c4a7032e1b24b6b87c11a862a046aa8cab02020cccb2a47c18d9e067c0cb86c906ea1f045238d411b1a29fa523c4a70da235123e0cca3195259cc523469187da29ba2e0c50d1a7635246d38b0889cf10ec273843e8ac74eb420080530d661c2c2b184f90f821434bda8d4a8ac7100402986b30c161b6436a86d7086a0f54273843f08121444901870309f234b46824435af4e1102207c55b0b81100620784350a3e06a40d593070802142c68d93ad1a0910d625a84010a16346c9d68808881f1004285850d1ada5ec4200c401195a4b246cc8401086a32b46f88053081e1b7c348851d27da069c6ba93b309c6182c94d80292a7a15842b14d758da2142c0cb81a30d9214344929645151d1a4665684010a16143427b97ae881f32b421a84010a161434348830d081e13dc92c8922881f1a442008435195a37c432880530a2e14749f681a7035606b421f84412efa12f41d583d707da158c4928689081e138cbab854a924b142c286892399f60ccc5474563a7da014c28581a30d9214342b1855b2db2248c9d68c8719f65444547492383461b242868c6f19be544453c4691995a014c348855b268a32b402985630ac2156cb6c843508021b44285819703461b242868c872cda2a3a348ccad0802142c286869127da08d4bd74691995a1004029850b0a1a37d467d8925124613dc3488d75081e1474303854b035615e42204df58da210d43648401195a37c432c883f0f6e065c1cb4df18a16143425384af0a2e13dc5474d458636597a656c4010a161434656926726063512656c4011b3232b49d68435080214346d386d1032e068c364850d2486129c53c8dab82025d84b004cad80a610d4328862d0802142c2868d731b5633ec547966b195a37b619b92589b5759cc5474da799be352cb398a789b33142c2868b1f275a2c226cbc6090c16475a427c169264a118c4274d2382d2213e34a835e8e9b213c3db8394886b1004285850d086a348c9218517244e365c3a697af1ae5365e200850d275a13dcbd98a7908021b3c0cf81970d9214345848d8d06ea2fca691c50b0a1a12ecbdb8d70886b100469184349aeb1a2427b86e91abb06b428e4d23a75a5e7a21bc3751b1910d669184018a1610040d58435086e147c25a84b71a51356ea2985fa927335741fa4437880206ac28f84a7096a10d406186d10a16065c0d186c914da276449c95c100e62df221ac40103561b3c0cf81970d9210dc9d6851f260612d425b851d09ee10d421d84932456365a21ac43509964f7c696cd0f192e299457c966b1a1910e61cb94850cad10de20081b50dc610e425184b7275a1b8c20081b50872128c2538437035606c4368819703461b2498184b52afe29946868af91a1e0404b399601199e0c341ce4aff8352061a205c5370a9218a2200c4011ab612d42059303275a1b3c0cf81970d922bfc21e848d264a365a57fc4011ab634b420593ad096a4c0c25386cf033e065c3648d7508822bfc6cb4d8d89e236326cbcd0f15f2299465c84f106de36369d487949aeb4eb4368819703461b242198d0f15f2299408096732c02333c19093ed03aa4bbc64b4d5b9a5a102c9d68401096a12dc98184a70da2065c0d186c9046a569457c964514c934b6200840b275a12d425b8d0c95ff124c219922a94df15841e0440b880212d420084a70a1612dc6948a6d081624e618683332d423352205c50b1a521b440cb81a30d92102a3eac5e107be1102258c1830229102eb00810115fe) (ReplayFast.packedGroup 6 0x490c9fe88092bba5dfc03e83f512720e9c93585610a9a14c4299853726c2104422f860504ee094c06081bb10921c3c1a2834305ea0bc415482e30d423d4c8d091af20a6428487d80e50076088c10446a1a33241547aa865780765e8a302c6050cae35242558a7e8caf12a42578a788c0b29dc69d84ad1a81170606d81ba8b5f09ac13b456baaaa14b62818bfc8a4b078cb9c43c5aaaa140c1d2c07f17f90e8e0d7818686a3480c8ea428d87161c1c2ed86e88517190c1834207a6c2061a102c04f0aca0f120f5c52d1b4a15ac0f58d8728ca00ec1458d95284e04fc1c482b5040e08145d9428b8a5a36946c3803b28ca07ac2b5813f070e0e249dd8dd7040e08145d982ad1bfe50346ee420583b20a2c1418201040a232438c420787120e2c5d08283174507ae6c382a90a5a369401d81eb28ba07ca0f5d465070a0e241038bcd07162e8c154856b0a5a36941c3875f0ec647c441181eb1ba24a1ca14824b1bde37ec2c4855729724c3c20385ab269e0da433f835083d707ac6eb856b0692379a103c1eb1bae0aa46f3856b051a0a2c2968da5070e0e2c1c283491ba24a1ca14824b1bde37ec6c385890746155c97c803b261e1d7c3b48369040e2e9a0f5c1eb1b2a0b346ff41eb87120aa40f58b290a5a1db46d241eb8a5a369409f852507120e1ca1b8df3074a14b46d2813f1afa00eca3280e303b20e2c0f5875f0e1a0814592456b8ad604fc1c3838b174915ae1c48387179514b62968dd7027e16bc6ee82e5071215ac59445af8b5e0b446ff45af87160e1413a8877037115ae09f82271bed14b66c58dfe896700e40b980ae88ab155ca379504879b15bc2c2434f870e0e24162829e869b039c9bd42eb8b2216ba174d35728450b06a5d80de857f076c049870c833f013cb9f419b803621420c9c0d52b5905569cf882a82a75bb444d41098aa608bc90c9349295d016e18a82830c721a0437682eb0b82064c3c88833108a20bc16082bf2b3a195c35186a1007e075c25384770a9e13a417487a3262e48bc1a7834d033606640cf815302aa1644aac86d30f321e742f5856b0d9208bc11183cd02121ce439d87ff09661b3c3ad870d0c0a121402d43cd894e12b436783cd0f9a1f2438b84550a591b3e28d86ce879b0f343f4875908ab115430243cd8f02003c120805b0ba60f32367c89d124e073c93c46c9807e37240f74659902e1612174c6810dda0a0c18a85c1108a1a8c27486391066195c3c8959d094e0afc1758193105e1e5c17495190446146c5034193862a0a0c0c945c18f261e7cb5b4515a47a0334bc544e389d6211a24ec4ed274d10e640187ea886f13b492f874b108d10d6320849c83471b1c36284510912131c0cbc8050fed062e38e814483130e2c2f186e880a7143c02981890a1610e42868d1480a710e425381890da2143c0cb81a30d92143421b84f527da014c25a84bb1aae33a46af8a83066610d4b008b1101f6073c0af818a80a7143c0c4843709ea4fb4668843909c612dc21b84f500a614549648d970c5215842ad842a8a2b062428786590a2a170457d46598312143c53345c18872138c25b81890da2143c0cb81a30d92170468b44e38312143c2868d12886f24ac21b84e327da0624368850f032e068c3648b0514ea34bc66d85c11a6d138e21c8189096e5e6221bc43903121b44367850f033e065c0d186c90a1a13e427b843709c612dc68944e38a1a1b240d18197033e143c36786d1031210e427c84f7086e2bec27b84e30f6d170619984348a2b06242878d1089c710e436481a3032e143c3688189094e29d46978dab1a6d10de25384b5097635845888d571506357c6d5843719d110e602984e30872170427a85148b8319642b085190a2e069c381943b0b81145621c88090cb2490c0c486cf0a1e067c0cb86c90f8110e60c486cf0a1e142c0cf81970d9210e46998d59248633ac28085031186359a271d24303121b3c287850b033e065c36484e319d610e428a8d671ab21c5428188c3962610dc54247158312143c2858d328a2b0624287850b2f5910e628781890a16490c67586cf032e1b24aaa8517150a2c4c38187070dfa35946b184391acd138e921818900a61b3c287819f032e1b2432c84e30ab614543db842b0e291ede0c486cf0a1e067c0cb86c909ea1c5228ac8090312143c28a84f51609145602984e30312143c404855b08562c12271c8090cb2490c0c486cf0a1e067c0cb86c90a1a14542718ce90f6e2c42404c4f92aa91ede6b087b71aad138e02986070c16182432c924303121b3c287819f032e1b2425081af09c613e427a87c18e2a2c1228ac5150cb31bf427b85168a2b1b240cb819f0a1e1b3c02981890a2a490c31487030a2e13d438a86588f6f10dc541471599b634e453a84371a5d19660e781890a1e2c122e0c4e30daa145a28ac51f0a325774359862882c7059c0b14435820212bcb0044018e9a1a8218dc5610c51062618d805308021b5421a87030dfa1c2c2888515031212d425393ad0da2065c3648d0d199e5694a404189a75a14346a48d3b0b8236640af91d726be06222e0c50d1b4d0c6e21a93ad08021c2c37e87070e060c6c02986cf032e1b2428685c10cb2351c66f8d4b0f6e13a427c8629161215841ba8d07148e0fd419887148f6f1b3c0cb86c90a1a555453c8b0908730ccc1ba8439298e))))) (q (q (q (ReplayFast.packedGroup 6 0x1272492c4a90cb91c8609287212a31248e12480c72f21248629885410c6123d611795c291932b2c5748af715bd230e04a950a91730cdc10d48b7a6a20a9a45ac2612461126e24d83ea913b4f1c1af868f0c611d4e1c081250ea521f60d7835e82fb1bc40a884ef02f921ee323830906160a5c1a248518976490a417c41f0d85202611282290cb91ffe117971c8fd71c143f4c1d1073904be124824b004604ba3e6d0490ce11f26297853b0c611f0610b82150a7255b23dbc7052a65016e1b6805a8f47141c360479f8492027604e967e8f3b0cdc94747998676190c33b4791899a117a32bc5570cad0e96b7d8fac82b31c2ca998791074a082438596310d4209b41c281592592073c06d834117fa12d403f807d2d1a1e7410385350a8e18a410a879911de250cb0a88fc8f3b077c0f2840b05bd1e6645b88b9040d1e46385963129462ff23c0d71b087d0e9638583a52a6504be29c8541054a04ba36dc0f727bd1a861f99386874b082419d86a125920cdc186870b2c6209b41c28159039e09cc1d246a180fa018c25e86a127be03dcaca43a5aaf6056c0ae81af27b201bc1d286db0d4201fc3a58781182a2cc460b961f181d1e0647a88f7040d1b6e18597012e8e4c721d2c15b02ba0794aa19649074a00b20acc1cf02b20e2436d925901b60cdc1a646db82b20e240e786db00c2017c8f2818325a61b5c381959506121db616283448e9721f443d802c8db708243a586db25a61b6494983f107e65dfc2128195075600949ca47198b0208da36dc6db0e964b4c38180451242247c9b088490e311b6e3a592d30e06212436d47598eb2594c53f4759864e0ccc51b46db8e964b4c381804501f6082425392c900de1b6c43e887b26c21c663a592d30e0605641c4804501f6082425392c9039e021c25a87188e9705641c480fb0412129c96481cf0a06060c94984b50976212438cc06f01b606ec08f8719028e1d0c3fa86db19be33846728cdd08a24f9236dc6db0dcd1c6653b8a7914fe2a0453d863708a25674a9284888dcf051c0e393848db71bc437a8d548d43190c1f0c64d09790f16072979685831b8ca50830882b308240e781590a3a060c16084b500fa0f841e244138b32105a1f0c38501b61c721e2c20905820fc403e84bb096a0f840e781590a3a060cb18816d068620c406d871d0dce0f146c18441012a104c6ef45c1838e5d92160c1cf02b21474b18938707c2060c0228209259205b406d86db0e321a841a1962303d60e1c25e838b0dca06dc3a584a5007a50e407692b326f615042e08251058220c46f28dd51b9e519c6ed46a1839e01140ac851d03061b6c06d96310412129c964806f096e021c02f93d1191a341c6678a651a1e1a84b04474b8d42361238ed5d303751c66aae82088db70e1495a43e184120f8425a959a87c3073c0ac851d0412008c05e801b011a060c0b681350376566c1e2c38501a212ec1f983431062378c0f58d830aa202a601e83b5273a02a20acc1cf0db605641e2801b004602f496043c582b21c2c10485110e061c1c36d86d92592073c25e83f107e60d0cbbf80db2d1a039c9bd819508260e8c9ca81df07890e8e29a8547117225444a689490b0218a48ce4195884a5d3421541598e161c0c36d86d904124b240e784b5074606bc0d8815902b64dec1a18195239e11041f088b508d20f160f2840b05b10656381870b074608240ad815d096a1444383804501f6129c964806f2e921a840ca83c48d43343c667836919710f16253806f10623e021d1c6db039e47941d1419594ca04940ca8ca92d92323a0cac195028e04943a28ca9191e1ec4b4c43a3841212d49494209839e555428f88090dae1b6c1e282090746060c38c81332aaa0e8c0e788090a3e1b5c36d83c50412060c38c81b5069a047c28192c90dd6490caee806f06861a840fc82c91062471c3878c0f0e3a1db467246a1901255541d181cf259257749fe92430a06147c37583c50dae082436d81830e32047c0da834d0eb20d0c09691e528c21b54350862905b221b413b46a1839e4b24aee851f27fa490caaa8503078a1b5c10488090d420e8c36d81830e3206d41a686eb023e2fbc2e386d50e960d7c16685668edb12bc52b4759a6ba2fbc3a5c06f0e3b1c7439dcc190e730da45f045c181ee504416c43a39012073c28f86d7078a082436d83a30b811c765f78c17181e28845ae84af0d711706a3084a10946018c2e080f52cfa4d8238cc4a10e3215249594719a8c212840dd80ed27e11c5e87982b51f851c562ac8553223d1b4e2aa855123711b262a8905c8d434e1c8f783ef0a665792104d5550a064ff496485c70411029e01d81f3283a029a2b5d4ef015908262b595550a062024068816d04120fbc36486a1235e45fc2a88f53007a0ed43e287bd0e6a1f740548449011a02542168413232d1a862b592432aaa140c0e795dd078a0824364884907de01f4068917d0d42447489d8f270da317c4367c03d1c4a1132350c3a9039e147c36b92432bba0d141a186a1036a0304061923d293e0c2c29f82c5040d1a8692181cf2bba0d0c28f86d5068a590415481cf1012555428f86db22fa0ea436c850324864ff4aee92c904ee14949b081bb05ea09ac1df976d293e14bc29d81f90c521a82364c1cf2aaa140caee8604841315ac1e281cf0a3e1b6c36c95550a06) (ReplayFast.packedGroup 6 0x369410e89431292142c275805b27be251c31b96c508a2138c8d188030f561444422893d10221a7c4a685cd0b4e17ea02dc21d128625c408d8da50a8e150c1a388d90d2e237429a862911160eac1d688fd0ea6219c02d93ff0745016e43c8da5129223f431c8dfb128e1d4c433805b11ee0d1c0158547054e13ac28586ed0d020dfc1d590fb0642567441988350eba20a42e68e132c36496c1fb894c8ea736944a4815709d6142c3768879074e0eb44af888f258a43ec31c81c506421d4c41f959c911f21e40158021004e006407d874b038a5b5210ec8d91b16046e08d88d9074e25c446e88a511a20da42a385350c520eb48208928823700ac00c811511ba0e344438893114a151c29a88d90c5200841d3853d075a046c44b821d213e0804447411b91ba21ac2a3853511b218a4452811b11160e9c1d68337074a0cd4447411b92e2237445285470a6a2364314802b074e00641d6811b112a0db449443f78042009c44388d1070a1c2413986e925624b7406783f705be125c94a4dfb91ca065c271497191ba23644578d8b12a523b64ae8dd712e1237646c88dd11d936ae26f896d834e1b5428e496987520eac1d693ad2f5210ec4b385cd23c1258e2878df491bb23741b7816d0a8e14d446c862900560e9c00c83ad022a24a2409c6371026211a4adc1c72d95254637a833320c9236648088d89157222c1d483ad115524f637983a9075a384c40886370c7237ec4a34901874e0eac280842491cb114464148ab8c6e18e4480488b8a8e14d44a88dab0a0213d4314896d1156222c4b448ab91ca25449b5896310f200ac00c81151bfe12d449e488b91ca25449b588ab12c6375c4ad8451233a3f14080888a9f8b0ea41d583ad1f9610bc7e2519d91ca25449b5904091cb25448ce850111c946862d39338a33b0e9c1d5842512a121760df81c510b945fe1948335178d44e6384953292cf1434285896690eb0eac1d68874a1431604bb54e0d866e0a4c16d48bd866a22f247fc3a9075a23fc9ef895692130ea41d68127024a24226f7c3a9075a18dc31c8dee9beb174ca4b490590f20ea41d694572caa259c9ef890482fb0dd40be4937a24611ac89c487990f224da4afc0b7016a383243cc95f10f212ac49a495fa33a45fc2538df4926f42844af84a70a8e14d42a1853d110612bc4b489371beb528c6fa519d895a12a4440517f92c612ac445517da87a5b4287dc02b0042009c00c886b0a061d2a850c4a728c21b5c1d483ad093f56dc24f417b838605440bd504b8cfe1bc435150418056006408a503d85a604627c0c64306093dce3b58e048fa710bc64887d329713d260ae835a9c4b0af47ee4c4da64a1422574cc4d15d1387e1d383a907e9386e01a855728de07ba43ec293060a0c0c36e887c87ef0fdc46a4e158aaa20aa709c5d10b9e383647784431281382e2aa85ab21c220aa703d58100f138162b995c89bff0e9c1d691811bfb3f7423991a29bf31b7435d490992124f7c4b54df3894e5cb26c5c5031b15375e1d483ab1b19221e443826d11a1247627b8dd691cb150c29a85c3074e0eac21348db85ee086a443c91d1be637e422188db04de11144724875910e4c9443a47ff8ffe5c4a6fdd3df11f937e61378df90a02219a6fcc5350a860e9c1d585c3084e219a6fbc1a7073937d695883f69be74fb448e4df1839a4a726f7c89727be229a6f3c33d24b137763798ddb8b0253426ebc3ab075a3d226e8c0731c9d36ae1d383ab0849369e082960c9b4b13e46ca4d9989762c4248ec3a707524ac41fc891c888717941d483ab019a110a6cbc1ab04d536560af93b29b1b176421d4d8ba6d6108a6c3c3a9075a0494093890192024f7c4af4d858cfe4aa437688032c7535fe309845e9afb12e46d74c4d86ea2322574c8c915d231326bac3392bf535ce3668f7b056640426b8c6e909ae297a6b7c6b50d5e1ba26b6c41f087d359e31286749acb13d42324d6385260d126b0c5790c9a36ca6afc0a10831356626686969aaf1764b6f4b5383a65772189c32506262d4a6a3c55b0cdd34e62ca85970dd134de1968b469a5b1564a624d2b8c1618c2665c2b722d52c86169834495e71b0c1a84ae595e62c84572837519952c861b38b209a5314c4a264ce1825a03c4670851e9a4f18ec09395eb263d345e38192269a2b40f482584731ee52f2e0968bca9a27182c2324cfb8dc61b6433b4cebae0e56fc820854f207d33a630d86210a951e66382879899c31b5c25040c58716031466ac0a1037532de1bb8cb699a31bfca594cc99fd211e48d94cad849a09242d1835e9957028c2134c9d8af219041f54c91807a0ed2647c52b05212f2e32084a085ab0b545e582d1227611e47d44bcb9fce11e48d842d5859e0b548a34ba59eee0acc8064b99aa760b5a5aec04107692c7e01e8b138aa215bcaba4b118dfa140428b4b0984a648f2085c46d02152c1677f81751eed2b7e01e809301561cac39a91eb0f8a090429183b49597010423d926c951f12b409395eb2bb12a16a51808095071764b4a4071878601c41e04a818e0612dc9f44a7f965e26bc0398a1e94fb1934afc4a7ba732559238bc717208529e62b7931086a30d449704a6d8b42134420b4a67814616941264a5faf0a1192525c5610c61249e30584cb08c91b3636682b5057a43ba366cfbb05623e6a24ec4510d9a)) (q (ReplayFast.packedGroup 6 0x229a454c1df03c25bba453c1e503be0cf4a9882d6914b231c466836b1121224e46388eb06da2332446cf79055e403a42fc6fb26fd1d2e84091450446408a292d07b044644ea012c8c5111a14dc01285450e96224c42f932f03a603042e185250db24b4c28f84f50832037ca048426914722441b388cc91430724b65485f90be231438588a490bf1d2c462889310be218e280965690bf1d2c4628863111e228425d840b111a499c44981df03c2229c4518e5710bd228ea9881df11465ba41a048a7918a22963a5889304fd228e4468ded114a217e451885e914b07940ef81e12dde35cc46348a3917e111445d48a1911a1524014801f0a7e145c28f83fb09ea06a40d583eb08ca149437184a0912f490c13f489589ea1062431c88d112624cc43184451275224e44685490a6e15140f0853f03c609c42ed826b0356223c46987070a3a007c29f95fd07d6547c1fc488f803e005c04047ff8ffe38ac71448658e0614723a5c8c510ca09b406085250db2247c014801f004a005c9f484a7125e528c25a894f10921d2c2e0894490cb24bc43288c503c2078c449894b0bb609ac0d5888e912723144468445127d223e1378f4b2bfa247c424894f0c0a5dec4a2488d819a1794292488b832e211a443c2231e71220e0398146910354649f193168a6b05a429a46c58bbe09aa354c3ad0cea190c19f46a78d521b14353487f866e54ca43cc6dd0dae37dc1af4875891a4c4a435c0190e024a62434d76b2a4a5762433c25b04ed217633086670dd1211690a83b4906b15bc2a982230b0d204637186d90cdd1ff631f857e8ebb4b1c6f98dfc810b0124042469f8de252fc1c845ff86e62c322a3c229213d150e74a86031d9914f61b78c5a8a6b07940f1869506c5138e271837306e22c72271cc8506ea2b5224fc273068512263f381868033006446a4443838e4abca9f44318182037a211d32f04fd0fde7d485f11f550eb6380866e8033006425d8e1e875701ccb7c43a98c7623921d3c6b70b91062e37c96c2823706a41ce405b86fa0544a4c402b8c860c22013c50b004d008601b8e0680330ea41d6801902361bf401084b5093d009e080818a8043046c48089308033046c48092c9074e016c4a088a1128600ac010802700321d2c08a81011f89016e08d890100b64b244508151074e251c48e8967111600ac010802700320ea41d584432d2210f4477886701660e0c0e0874b024e1ff21d3c9432392016e02d83ab075a243499289488747114410ec489033248ea08dc11b12ca250c0298d8b114a24d41d683ab00b62444992896102a219fc44586ed1156250c43c83a7075222046c381bf043a25541d188f1110e0dd4199936526550e8e1c18df4843b06fc6c383a90756110c21e88f101660e0c4b4411b8a8e14d4314888b043a0fdc211811b09d217fc218847309ea138c21783a30a7a1bcc37688ec8a7b016c44583a9075614f44ac88752d22217445e89048a7b00ac00c81150a8e14d4314805b1116150c29e83a9075611444b5891312ae229c44196912ce659ac42e88d11206583c706837711f1138e239802b00320ea408a8fc88863222c21883a90a8e14d431483ad231608742178423023617fc1d184e28bff016c1d583ad0d3d138e1d6802b003204547ea888b0dda0ea48c5842f1c1e13a402d83a7075613d42ff867f09c6131c40188452ef21d4e2d384268bff22a4080887489c71bb402983a90756054433f88a310d637bc453843b27ca17346e544318752151c29a8629075a462c10e842f0846016c44583ab123622bc992896f02a222bc02983a907560e8c4ae896b08865a4421e88f310d202cc1c181c1111a24243fe411b88460fdc2a385350c5200ac1d38019075a10c4237811a886300ac00c83ad234a11ec08a8fd488470fdc10e85470a6a18a41d483ab075a10c40e793970a3a1b6421d8423085e462c237918c8847108c4a0443182da138c281821d00a6151c29a8629111621e41d483ab075a254c4a486ed0cfe17fc228894727be5ea447e894121f60e0431c8321086255ba2ffc05311160ea41d583ad2316383c21789411bae5ea44a6894721f624f43fd93e489c7016c1d583ad09c50fde02d83ab075a0fdc3a984e30ea60fdc2a385350c520e9c1d483ab075a17fc8bd875d08a220444a097a9128d20461fb85030ea51d7628189488ea70fdc10e85470a6a18a41d383a907560eb46ca91830bfe45ec260894912b2375c21143f7843a151c29a862907ee1d4c3ae83a7075a460c8bd84c1115213c4b38475d8a8e14d4314805b074e246c48a84eb23051d4e2a385350c52016c1d383a907560eb499293a50bfe243a1fbc05b07560eb41fb869f989a24321fbc5470a6a18a41d383ad22f60e9c2a385350c520eac1d485ff00b6222c015801909ea0e8c34f8451115204541fb88748d3f0e9c2a3802b0a6a150c29e8019114e045444183f782023f0a1d1c3a907560eb424197a911fe2574451966b10fd08762a385350c520e9c1d591790a8e14d4314805b07560eb41d1919308de08741fb84e389fa4c9448643f78a8e14d431483ad0756464c237821d10f246641d18503129224c422884b5128d0e8e2a385350c5200ac00c83ab075a464c23981151f9908761d5919a82370454962405b911625c437686810a8e14d446c862906fe21e41d483ad0236) (q (ReplayFast.packedGroup 6 0x364ca974a93a6a20a8a425c84b15253b062d0841889b7136c45f4e718d3a16b2737c4dd083138ae8aa839684a30d641284e21812a25ba70fc42f2ecd384e7ee82b521f9383e0b28e0d82c200b2703c0a1082d37fe09580f8823b080418f811c9bfb239c06f4dfba95203da6fbc0d51d7137d636690369be701cc0e2832f265222826f7d77f2cc937ae1c0812529d5046e149811a9baf0f6c1fa46a789e21a9a6e5c0c904d5371e12d8a669b7707f48ba4da98fba11324aac03712a9369606e81ba9b474fac09584668947128cba992fe825b128409681189b3b3f8c7ea846f1f8536562ec843f0d86584a6c5c0cd2379361e25793229af3190caf84d6d8b020cd432d4ce9839a4ba2672c1bb11fe47d2641c55b292624843038609127e170a626c10115ef12bcb6a454983860dc4bba85488b6f078435586b10b6e4a942a54ae98e0612dc6ce4a57807600e47b3460f8a76183c98e830a94a3149c20249f5a862537a4b8c173014d25be97c803b286125ae3b0881728d525a6301829092cf00d46dc4965806a08849fb49618046093a4afc46d090a25646dd941492bb2574194832314a92576504832516d1044e022811292b312149124957abde1f424aac0d502a9254e4539564929f00fc760494d84d609d24a5c013004604623acc75919ca295c1968c509293150429985c4928f46842fd4945870e1bf4345890092870f0c1e080110a5e0f9a462c4f725a521e6aa288c4909b04fc6f582231b45212e52889f506d227da1d1c84d0f56212c3fc83a2860f18ec641411b866e21e4b3c83070daa046a4a0c70502360a2a49fc5f91c4124f62da893b8b76152a49ac5b70b7e23ea499c6250c3a152a498c3850e125e12497c0eb059a046248fd4a9054d13ee34484fa8ce71904339491d895a581a48dc70324cd2436277890c9233040437349178e16499a48ac06b2a911e06a7e925b0f025a4436c83f127d11e06061878129f9102eb20829311b2102a489c2a523852446065802c921f0d8c0dd826725e524360a8923b2b6656d2485d23d0d865e2a484c6890d75241e37186d90ce1241608183250956049caed838e92070134a0947cf8f9e3812480c5752e95222e44583a880330064674468d80321a320b1c01902c5081e00c820691ff00649b048fd80325dba47dc0192ee523e600c977691ef006499346178032185a479c0192dc923c600c96e691df0064a9e48ed80325542475c0192729239e00c93f0852b006414a48e5803249f2471c019271d214e00c885291c3006497148df80324b42436c01910d9237600c924a832300640c8468780321a1a46cc01923b1172e00c85ca805b0064016454b8032152a46bc613099a119a014c029002e046246ac4f51231234e67d8dbe91a30e7c648803d25ad233e7d482231ecd233680296f11cb1232e0e3954082af055c21348c794fa0d0a462c13f1b52089c6d048c19e0a088c79548bf83661ba2449c4af112522f60e483968fa715543e948bb808a40f2459c38d15d122c60618d6c915f00f41d948a9827e5df2453c22528c5126e2bc849a8f23184c3c846c98ab21b22452c4b72669228e31e975a869f03ac1a740c98032094c01280c891330e04acc46a586de1a92449c32d2c41222601d94328f2b06fc3ca4873845e58d2438c3352c3d21be378961a90c30e049e0479b845e488239bc36515ed1a8e2de96b28a93070cb31440b8dba0c2a0abc42b09fa106200fc01f2592055a00fc89102ae007c99788d6803f2184068801f08150bb637e9344803f007c1768367119d0bb60f281e302ae4b5400f88a31215036628e81a90615007e0ab81e503c64b544529259061a070401280b501a207940f1815725aa0e0c00f81e1002e37b445380810a9223ec459891710e618e41008073024a0bb46bc879b0e6e06940b780d88a93034400f80170102229c6f681c1004a07940f0814f0a92241c4608889040201cc35183491ce115266f688cb01a2007c00b80810a920d2445488b10d4700940f081e3040201cc73745498a9214dc2a2853f10e2009405a838300a61c8229ac4f52061055e449853502ae22bc0b6889911d621bc46788cd0de2495c34093ff0f5e13a441486a2915f235c0ab802504a609dc9b588909127055c012825304e921be012825304ed14d647581e503c60d6c0ae889102ae14d41ba88ce8a6b22ec0f281e306b605741ae867b0a6a055c46788b111c2224418b84ef0d3d055e01281e5005207840f1801702ae22bc45888eb04021bbc4498f4906ba224433d886f1152231c1bb80ff02263dfa449c15711d61bbc01288af116208040f281e1119a1a044378893118e0a0c834486f804a22c410085d10706078445388e710de160431c93e11b8e4ed2457c8af117722ec46548af919600940ab85d1070607940f08a7d116223ac43788cd11be1bbc340850d115e239c31b880f106e160419a976a915f07940f088ae82af055c13988e2917707940f081e306ba0d6c36e95de915f0cec7c048a98a9214dc2a2853f10e1055e0ab88ea911f13d49f6415782ae102e44788a91161055e0ab889106ee231c453840a82af22c4012838303ca007c0f081e3002e3d24449892b1bda229c04088cd10c22384465886f11ce02d42858157040201cc0e288af0e41102e0ef840b2dd122be1a48e6e9157094c7d248a7aee2) (ReplayFast.packedGroup 6 0x225421555b3a9464ff4ae4833904e612dcad955c980de55ac186827329465722b04c4d9099e5d0ab03c93f2c0334e42ad86ab0b914ca62ea85d7265157e60d78c570e3a0b7a1c7c1c704b248d41c755e5a7fa074cafe95e4aa3f4ffc383951eabcb2cf41398b2d094e5792af8c03b13e957be323857eabd72cb459e95e59402577e19995d2abb7576c5fc832f1459576e19883351439574e5968b3d1402170459b55c997da2f3ca758a1eab871bb460c4117808a045aadfc5a903e523f647e863f031556de2ea85d71266241aadac1ff042e4a9609f92a4ab67287c5f68bb918062414600525f8df622b492f8c92ab33463c310886aab1f1becb7088a30bf618fc470558194fa48f49ef52a3a546309aabfc901268955d66058a1f17da2adcad48c00aae717644588c92aadf17ec649954caadb018c6ab83e928be17ea84dc22f0442426aab5c4a727f9523e20e948e920b071c4825415944230440938a2111962fba9e8ca2117de304460b81c7151d2956a0a8a55066229c214ec6472bc10a6e14d829d067d41c683882232221492600f818d031e011447f44fdaaf214ec00f84fd0d2e05749e880a52af6011492446e183661b82aacd0311d6608bc8b641678a76059c26a802d02c2498aaa8c1af014a2362aa4c1af02ce1854185554580465506050918aaa7b23fc38e553185260d6aa97c2df08c61d729b2c66326c954961ab80f3054d44268848e9720261e6c88855198b7216cc2fc88fb244e1aac49f55118ab618a20b3c16702ca1a5aa85c38911b200b40dd80f3061554262ad94dc9e0f3c1c3679084a2830b7c97482a6992b2dcc18e8c94a03f3a8c8a0822f203d0f7e1ef88aca9df1544a848582a9d7049446553659a7224ca0dcc7e703724d928c5d1e523152e7e1008258973b2e7c5098b73173a0ccc2e051fba3f64f2400d83eaa9bb5df43145365a9fa4d92a66c55129ba0ec2a65c0411db552e68bf94b906460cac53054b9a9722f1a6b2cd6527bd13ce02484f28c9319242bf52ef8c924bbaa63d073202a088c88f54c5844e08b47f954bf843e42a2a5cc335066228ca460c8c11de552be09388caa7ef1574a1a4b7b94124fdc0938b7aa93f0e1c0dd54999d7245cca4bc229212152162a98fdc893f55cc24f5461a0e251848834d6b950635aa824c6d720915206184830b05860d126f0c011003637840fc4d638612358c185546d8772237a142ce05050a201aa34c5510d9d518e021856f28c55196338940b0ced518e111900ea87b154ca1e5461806e3f72a2ec2f506855136154862ca87b00d4a1e4fdd84523f72823d0471cc52166a728858a85b55aca16544b8a5e14ec314543d845e206aa19c41909a610aaa18c2a92885509e2ac82212b45507646c83428f97540421787caa82b0cd41978cd6a823164c04d842f28d25402a06c05504425a1a9fdd6e316e9374e217844ba972374c22553f796d2232c50453f1813e00b29f1c24925321e7a81ec915207a06ea9e3c64d02660c241618a7ca7830e24099864d03760d6437453bb87124eea9dfca03140e0c9c50853bb8266573c90553b582661934149830aa7671bec35d53a9aefa4d4416f53a78b6616e4343932aa74b0134ba0539d885613d4a6553998c8e0c2a9cac09f049d1976379865c8d1b5df4317436386c61a3c3464fe3a5a23f8a97fc3870dd248b691692fea71f23ec33740f9891e03e29c3cd390b854e1634a958ea6ff34e434b4d298ab634a42e14545aefa4efa29bc5450a6e170a94cc01b25314d9648a83ea8ea303fc3a85361af0a4a6a9afc40d087d35e63828d78a68b24541f45335a37e0852999d4cd07cd351631c8d44a657191c374490f8526243a994c81119f624cc19f50e5a04643947d553278df25e3a8e3d1dd03ee00448e3532585ea074c0dd53238bb6094c012838b0e0223ec3744b5f86322d7a98fd2a504354c5e37492a50c8e086a988c2f70dd14c3e23d8d9c9a8f1b746a393078b2e4bfe347854aa5e74d54324854a9c27384c82a52ef87b615fa834c5db04a600941c585b920d14b8e34b86e88d1b1a4c2a5445d8d1a117296ec4731e9d4b5ebc291e6a5a311e423b9182a58f24041f346478c96191c2a552c189264b82524c63914914ad62d086e8a56312bcace50e5856a4392957c6630cd21ba2954c59b0a954a660118134a52b5e2407c486182a22182319d3510c654a06332866d0dd149f630f9642a4bf2404470524ba22a45cc329916aa493172caa7522f8b921a142a5522791f619c2910cd391ade172290dc3f9092a0ff28ecc64f1add475e8d086dd0315473e3218670a393157ca7051c78a5e086a46dc57b11b5469683485c285fb07fc09f935105fa468e69c854aa343188c8cec6f90d75466e36e86d50ce1464e90d8344a31b17a4a3547cb8f96112a8c5c13503750e9e2ad83a6a2ab15b480750fba3aa0fe2834c8fb11b94196358977ca08340ac2179028a07b12541f2500f8aa255d2802c551289632427eec0550ade51b2422c8452a013f56a5286750ab623ea7e5c8ff037534ae2b08d2a92e73f2c7ea8979020a25ca7eac101020626127e5c97f138a03fc4c54fc59f8a3c042a78efe9f8b154c2ab8f5a9f4b4a04a1044df8d1a137a62bc0ef02691b8637084e4988f315c51e8319188d367e01d8d9e823b18e408e42bfa8420afc3954d93a5f2)))) (q (q (ReplayFast.packedGroup 6 0x566c20944c38e0e02f41c7801f0986183c1978323062e4dfc7e58a1714324dac1c395b70c8617ecb0386708c1f4ff400f80bd0986129c18382732aea0c1c2e0d36b17f90f7e37d838f003e09cc2ec83df192623842dc864525fe5632261c70109861704338861b0c424dd446f88792a3217ea2e0c6e52a324122183c27327fe4ff438394a3094e12d4aed830717f228745f88bf3024e18dc2e0883d2b3a2fec462850517ea2ad422881bf24391706093860e860f09cca5195db27fa12d42538707071e007c138837d144620244628307038e35945d886f5175e355c1cb87ad0f06096410085c1157e2f5c1b8942d17812ec65d88c2d183e2b1461393b7186535969fe967711590c1e38388c527fa129c1c7801f145a27c45138a2514521bd41b881c308a2285c1cb942d0f6228643fc83069013288c13994a32bb64ff425a84a7071e09c4a2e937f246a4ecc39d81c7072e1ec43d688370f0653f44438d57175e18dc4048258910f221c6134a2384e6528caed93fd096a129c05e82712cea4dacaab9393246a53f451181c7072e1ec43d688370f06305c6ab8d65175f071cbb28bae9acb576c12c81ff1cae49ac1fc83cb27a208a432d4d57838e5d9460e48fda7ce2ac2261c8fd23ad02f613980bd17da09cc05e8a1d09862fe41a28343061a007c9fe942d094e12d45fd8bf117e61bb409393dd107a183e3fd874727ca11445fa9557156a127e0df8d86817b09cc261834506860c3400f849f1aca55aca169575003e09cc1a18345285a1c1c0e981330c9a0e241389303017a036c66681bb1aae4f7c07b860f08c9355e91e8d5710f6497c2fd4fcb945e0da450d4d65893e074cafe4c2f8396036c03e807f1f95127e261849f2d3d1cee55f8375185d127e00f827309860d0c1a2942d03a655ac1c4830d071e517405e93b3093e35941fc8707003e09cc2618343068a50b49ff838f2d7621ec39d946d2a3d1cee1a1887b24d60d14a4c90491ac61ceaa4cc3890bee533c2ae945324420bcc16f449f84e6130c1a18389003e0e3c1a293ff03a602f4383942d27fa09c491e849f07da0d0c1c483452d7606e443d852f0af224049f586291ac61e4416296eb17c502f6b5d87e701be061caa380bd28c3043c088802ca8bb55ac1c7806f27264ecaa16c70727fe0e2430f85fb274e192c6b753b3a6fe071c91a83970f621d140a48127185a2afc617967318414e4e9fe83f1115a01fc03e806f03a655ac00f82712cea555c10380fb14461b9c91ac6f50de230e2511c37d144e28545168a23145e28a428686370dea174c33f9668a0e3049c9c944c3a94609cc5f692350985300e03087fc898741c4456956b29461c041c7827304e24ff4332866b18061e149d984c298074ffc4568701071e09cc13885f70986141433c958c89870c345d48a1f18062ffcaba8c0b038e049c98183730de230145dc839709860ce431d8bcea76f02ec0938026a6ff28bc1ba89f0a4bf06cc45f815d26fd41c68389235896e4ff2838d4a320e253f41f280bf2e1941c638094a32b3636cc29c94ad1c064ffcab9956d118a105a737c7e727f11f366058375156d13f61b98371158d0e3e1c78b2f071e57941c794a3165d0e3e3e684fd04e217a40689071071d1f3627e82730f9a576c78f827101a24444737910724d6012442694e507e655ac8864e6f807a154464887c50e6a02aca1080952166299c88547cda9461f341c7c4fd04e617a40688bed1cde287c197838e8f9b528c38084fd003e09cc13887cd10f221340ff923d2942500c45685fb2f1e169ca8c867b17da2ea45ff8c0b04b21bc49db50719cde48f41fc926b207b40f4838903304563ad2838c22d0462397a81ed111202608bc74b4e6f9cae49ac7378f079e0e3ad4112908c9e0f08c41138e749cdf44448838e970aa251822b5c03d0ad51f3638094bb2a461f32426c84d20263fc41139032909b41c4116821f211913f6ad98273068a213427e830d071e5bbc16894989b771bd41c8488797f228b456295a91871213627e95b3110e0fe493596ef109a3596139834305ee0fe43f3827127fe074c38391bf2e0a48c42fd951f0dd21abca2f488784e213f4ad9923d2dde127e44396bb04e60d141618271247a0d0c9e3849f27d641241f58011252d221e138923d07ae5aec701827306860e241a2801f093e21ec36e904924be24f42cc855f0b9113f6ad9827304e213f44568343068a36ec6b2888729760b0c23490492b29359618681ff18122fb45d48bff0dea096491a8390910f4ff46dd8ccd2b3656cc139834309fa007c13885e901a2221c02483c3283a21ec9ff8d65097936eead9827327fa0d1413885e901a20fcc73794bb2a3a0b0c6dd87850a9a14c4a16844d0fba20849028f110d9e430a737d3fd07e601fc03e82732b660d0c1c484fd01b6037400f82710bd203449ff8707110e528498e82f728ba1ba42fd853903761abc0b348879f8239bc2ac86cf110e3c1a737cff120663bd48148551192200f43e587c520561cd45339421200513f606d80dd2b6609cc138923d00c64ff41f8846906860d14acd8ccd2eb2355c6b093ff0e0e1ba4ae485fb0b2e1abca569579207a4f24a2f8a7d1cde135427e829302d55726701957314d956ce18695b327fa19aca519499071f09cc13881ff247a22b45ff8a1f17da0e3c5d44895884e) (q (ReplayFast.packedGroup 6 0x2bcc91e56418a124fb2ac5d58b063a2f6a936c04124d958feae5802c8933126424883f4a7fb4ff42e34a1d943a1cec5af86f304661ddc41d90a0ac77480c1f893deac6b02f4ad985c6a58b4bbc3434d9d927a281e2eb857e88e34b142388d9c940b1c0c37e862c861f28141878a06ac572d241968a08ac472cbc6048581180d58867d49021056a438a189c3290625587e2ad8d390d56170ab0dc2130ff9527e95a841089b7136c5d84a43ad261834077c0f301de527c1504323978e2d242c08c6686230ca419183111485564e59e95931401585637c8670ac1f13d439f560d94d2318407f8afca56b167495a56019d825534bc755fba9425dfa2d0c59d0b424a02af2c4cb08c152e62c88fa4a95b06fcb134e1d8de60714b134d65970a2e34222899c88b720d42a9845a92bb35944ae8e1d189d34666908cd31a3231845348373295d4efea568db30bc2496a5b8d4b9277e2dc469bc3332ca52dc669b8b70abbf5e3c98f55dbab2a0cfaaeacb3106522882ae4c6b71a5156de1c486431a7155aeab58a66aa8f010caa347cd8f9a2fb2995c3892655293e1978317149d51eea3d93deab67187c6b7552dae4a54b2ad7ca6d0dd113fe27f818eaae7171c1c488db27fa5bf2509ca1314c555b634e81792ebd55ae9e685b0879f011c1e7808097d7168c5f5824ea99700f4a655547807600fc77151a1a5be4682337c6dd0daa19ba671cce3161554fe1df8d23269554b65fb8c3514562474615552589ea498aa8fc5532b5d300e00f80811806152a322c6f90c892b8e5718b1d06d22bbaa4cc66926c9522e29985c2a9032cd4a3ecb3f14022cf4594966b152d51b6400842491032d645cb8aa111022d92a2ec8ef088150ce5ba8d0d0b02342aa16c6dd0dbe15fa8d3c03d234d4d6652a935893eb024c4fa53ff85260d7c36e8d62a7fb156c3588d390b894f9e9319288a7bb00e44fa53c19a822e1c2c08d3ea76f5114b7b52ab99ba350453b8d3b123b1bd448e4d538c8e23da6a6c0152555338e6a98ce3121a35329d9cc151662160460b5393a7260af41588f96a72743b415a8fb68edb4b343b647998e020e243cc86432f1e0ce4b0086a8a6ff2abc5e4836f17694d560da887b12791db60cd8045010223dc3b69594989b06fc62645b78b7e16da909c54f242525c615e897092cf08bc4b3491d866624721d1c4eb0745016e0e1805a95ef1bb457b4207803e081a91ac1c7246948760df921c86a30d44bc547878dae1e1a834c5b320d149f605e927ca61f155c17552f38c1a247a968c60d2a59231637e88c492830cec4a0493d803e24f230ac6152a49126e035849aa54b16e42d9801f0a954a260ff92a4a4bf02f413a517d838245f2013c1bf004d055601b815481630c7c05849638706258a02dc50b00b5369e1bb8da69c171644705472187021c8244ec15d113948d62549764a43b049c90e4951895e25426c2c4ed1b0915ae2a8856a886f0dac21b48eb803e23aa14ad63f052923c600f88f098871b0c91e494f8ade253a61dc8df0afd2b266218ac906de30ea8ebc3430336007c02392bd283a52027fec2bd1f591cee39d8bf29fc7576c7fe447588ea3f8a8bdd18125a23f0a3a0c0410e820eca897d433084d1d460df87509f975654a854e1d865e28d2701c039057d11c6238930f22f5361e29c801b24612db65ca8b6d066628321a8c3f106a135964ae8b48948f1bb452348f7ac7e23da6abc32d19ed2a361938325151932de88e91271e4e44f43e9912e992b007c4734c49953e2e0c1ba8b6898671c043384b618c1a0d7a5afcb611865298e64a8a6294272d7c5094b6196c20dd41b38b6698672aacaea8a9c985b0a641ad4bf985360d721c9c1c30de20e4a29ec53d18912fae1aa82de8e6f1cdc65b44dfaf0a137a484c90902d5249631b892497672b3c627837518d12ec60788a5e91c316e437d88e10d0e4d525d7d2f30dd10c1e5e48307176d288e5f5948a943b3f2c50e44fd89fa58ac5fd48ad8df61afa404c04b1c391e1e0f086dd0c8e215a322c8fb271e1aac374460f8c160b7a282c1152df911fe9bf8a1c8753057c92f438f82022ac2139c20117a109c61008bb2817b0ea413980bd165a0e3c5008271167e1bec23f8a9706ce0dc45958b27250a1a2caf1861f034e06c499393c1167a55acaef447f817a09c4b3a8b3e84e30ea413980bd165a09c4592838f06e60dd41b48b27152e2cac0e5815d2c820a4c36a86df0d2a1a4c1ad8b3925ce08ec53393c125d24a247018b37166a03ec2748b3308a212ac9a787870fde11fa1d4c0bd165209c4592838304e62cb41c78a01038e0c6409293ff27fa1c1c253860f167e23142828b39152e2cd41b38371004e04045958b27017654fc30f8b330e8619e445687f509260ea459b460fa7fa129c0e9812504e602f45968319038e0e3c1ba86f106d22a5c1cb8b2b0f621d14a9f80fb25d1130e91e83f886630c8c1988bc687bf0d9ca3e430786ea2aba05ec273060e2fb4183827327fe4ff426195db017a141425e83df143e071c9ff85050e0e23149fe84a706fa0e3c00f827117522adc5ff8c01180a0dc405d802717720494a168bce817b0c1c1c787cd098648d413995db060e02f41c782712d3e183c50f81c7072e1eb43c18ba918162ffc1b9836904b22ee45ef82012bf62f3a307c70726064dac7018c9329fa) (ReplayFast.packedGroup 6 0x60438c883b255a19a49cb483b86a20fd438c84a7030218f43b6801f107523aeb7b9042907717e42fb8343061a01bcb7e82df05e60a4c2bf93a708691db62fc85f70686066c00f85bb0b6a497c323932b0eda2facb7e826b0afe4d523ccd71f213d18f60c08351067212ecaee8703035609fc00f83ad231e4ca433783f50c7a18fc2ae88570a96166c4a64775a19e45e484b941122ed1ce62de827e8e33060413f4669808a06140c193888c3334ec53b94af19b916be38c85810eee20ec32e439196de33f42c091b0846f0e443d887750e3208dc4ff8d4f1aaa17c499b45678ace16bc25484ad144916be53084ab19ed159e67e8a5d095e33c2208c4af141d06066d78181003e01fc03e80dd01b602f4186806f0f3200b404f81bb082223aca518343026609dc12282090a064b24253843598322fbc39c94148823037406d818100fe01f41a880bd13f6007c3cc802d013e06ec19c95f9097210d413b8245286e5af20c0c07f00fa037406d8567040e039c08c85af01b6007c03e807f0ace23fc06e820701ce00b40528c2f11d602f413b82c508220d0c17c813305ea579413586df0c3223940c082088823007c03e807f0ace23fc06e820701b6039c01680a511d60d4405e8277279a0ce43348af3198a10d4265841108360fd22b3c5671b5f528c1a24567a9460d0c03f801f01b603743cc80bd0b5e09dc6d783f30ace0454b7e82df04d60a5c4724daf868601fc03e801f005a02f413b80dd01b6147c36c826b2a1a5bf2662c539254e1b124a7d0072dee40e4a08903a8b5f16bc03f807d01ba036c05e8351003e081c4758c2f11fe3314433859b04ee097c4a78343068a0be42819634929f039c00f894f09724dec19c871c998b01fc03e801f01ba036c2d7820701ce00b447594cf11fe30bc1a880a5083e0fd49bd8af306860be4b1a4af3897219a22d7c07f00fa037406d85af294627ee00f8343068a2bcc3cc96bc929f0fd43fe855d234916be00f807f00fa037406d835129460d0c1a28799005a16bc099963b28f64b642fac0f705bd16be03f80db01ba528c1a28799068602f408a96fd0bea16bc05e85c68beb01fc03e801f01b60374a5183450f3200b41a1811505be0bc40dd80a108c60a4cb7e82a90b4e0d4418689fb129e0fcc21285112a92173446e80bd00de2d7c57285f5276e3c3478481730d4616048c345f5998a2b8c51286f30b0217d24fdc0bd0b5f187c2d7494f80fe036c06e94a3068a1e641a181152dfa02f428f86d90b5d237646e94452292452c8429411218517d60df85f510aa33c246ed02920063fc4a08902a90db586c46e4669803e0ce43cc954100590e3e082810313f50d464368351129e19a41c78d7384ea4c0413f445788ae3144568837518e922ee03f820701ce22ea693c0bd04ed345603f8ce781b64e424a7c3f106a20e3c8c7827f10db528c1a8479981ce572c16f438f86a2528c1c745ffab9621b2235cd731be9115e22b8ce706ee2bb222bc3710bfd0e3e0318081005e4b2c6a6819b003e0d4432883f109e60f2c186806f04fe17a438085f70f32475419f82a92752563c6d7929b229a198cb03949925a215a422b894f24f2345c0de873b08d611fc2558d27071e3ef2235d4451a2a11e42358f831ee2518c7e8494fae623b8c4a7847908d63ed222bc6511f7e115a1d4c3a9030d115e2f497ab24f213d40d3965506b6375c1cf83b3299a1eec8198fb721da45842ac80e10c06115a8a6c4f307e209fc38085f727520eb4a97863f127a303a7dfcd171e8330a479fcbf106ea2af26ebd027129f454c7d7894f210936be3808dd726ca36ba3ccc7010c860ce43cc978f075a16f430494929e334e4c81943c5aa8e5984a22875f0ece1e3439980ab1e7e0f1478c4ee39ed211e48134af58ace0b7c14b92be943b43a41e2914c8a0b14147a081771dc51a8e5738af48a0b05e40b98fbe86a31a8c1a183f109e6018c13b827f04a6036c06e807f04124fa401286d70a0a33ac9e8842706a2096c051950a86a313cc13f842700c60d0c13b80db01ba08249f486d50db21bf4129802501a20d14154830d00de09ac0ff82f505de58b4062835d005a03c4670952d06a210b4224806f0fb61f848f587692cc259d450e8be8aceb400c77a956120695986aa381f2a7a3018c1a186a304ee09fc06d80dd00fe0fc49f486d904a600941e5830d00de59841358af314fa4f42b30c06306861a8c13b827f01b601fc1f882090ac64fa437e8253004a4c940b185088a0b4fa437e86d90dae158c1a283432c6a22c4b3d84f52cc251d4670813324061194282887aace3498c48056658d621aac995554985e2572c17981bb005a34e4aa486e8acbf1794b4a556f877e1b0a9f8d07d2d292bce17895cb27e206ea351c063017a4b2c6a6819b003e0d141a183f109e65eac93c87070356599435184f52ade17dc2dd85b5083e597c92f8a5f26562bcc5f5826aaadf55bc2135665817a5994b36d0490f0a0a3413a566587e249e40d581a700c602f4965819b068a0d0c2fb80bd04ea599436e82f705e60d7cb34d4f304d559962fb8707051a581c5f596fd04d5598e0e28a8eacbf17e42dd94dcacab16d434b893e95ff06bc57f56538bf2156c9d4960729ba192c95256518d864b82b24d4f32685177621e977f0bba54e2b22c5f10f95534637994d095e7))) (q (ReplayFast.packedGroup 6 0x36c068830d0536190c19c830b26f60a941a9835729524f3c1358d5f1022129c3bc835122ea114c52d958713e228942a48a2888a73ecc7db8fb11dc200060008e1e86a32f245df8bb70e32285a14dc03f01120374acd9735199a0324024802d23ca0f1c2b0853129ca02f413b80db067e0a6c408866f04d6093c1a99585022e0b7a14dc66d094e00fc064804907860c349339574819300fc04480dd01b63334acd830d01920d0c1a2829b16420b1c229861f06a2382404444538112037406d8ccd08a6133c32681332772128453e81bb1216182c26c846488a7022405e947504ee037406d8ccd00de129c25e864d14fa098c229890b0bea10ac0c788868beb129cacd85110dd229b4934957488a704cc0dd864d094e4f349ef84530c1611940af8886853703241a28343007e022406e80db199a566c14d861f1c120d4625e86fd118a4b2432681330dd206ec345816a8537032401f8089061a0a6c10496292ae90a6e01f835100c6021c022829b01920d0c1a28089017a09dc06d84bd092a17d435486c30faa5bf457a826a8d530a6c6b08089017a09dc06d959b2af25e2c29c8d632c8d17d60318087008a0a6c6b08089017a09dc06d959b2dfa358cb34435181920d0c01f8089061a0d449dc84cf84123494aba435181920d141a1803f0112037406d959b2e6a12f43268351008a0b14a738fca86a300fc04480bd04ee4f340648351068612f432680db01ba04cc0dd845327be129c1a2830d00de221c0dd815f0be9114e215842709a6114a1a8c089017a0d0c06e80db199a171c33e840b097a0d44600440b82664f7c0dd8465078b133c26c842486a30d141a18089017a09dc06d8ccd2b365cd433e929b0eba011416294e7022e50742059648819300fc04480c90cd62d4a0c0c42b084e134476040c9807e022405e82772b365cd4064833f0c862d4c38184b725a60d44acb8181265e5c0c993886d14da4efa0c0c03f01121c0c9698b53094e12dc064833f199a4dec05e827701b6566c186806f078a0a6c6d99313277e5e3c13584d124c629b41aa926703010f1601f808906a2032419f80bd04ee566c9e68bfd0e06583c3544351807e02243818b53094e0324acd830d078a0d4499792c9011202f4037888686a3022438192d316a6129c25b8ccd26f60cfc05e82772b360c3403785c70cfa583c933841f08ca0d44a79825f2f1e0d540c0c46b03010d46666937b06a20cfa3bcc4fd179211fc5df8bb70e3356a455746a9ac02109a14dd07d2dbd032619c803f0112037406d8ccd0d522d4c38184b725a6462c064803f0112037406d8339199a2d4c25b918b2b2e129c05e82772b365cd4186806f2342185494085df20fa239444a829b08691aa601f8089017a09dc18686a90b8e1cfc5a98503094e55d2354c3390112037406d8ccd2b365cd430f86a905be238ca73811704d60574a7946a98df24b7c45b88570dd209ac3208353231519f62a0948a899313245718cb119f118f61b983711605159eb3883e8890b18f44754181830234621e2c06325a612dc9df83e9083e29b44804351861a01bc68c818108d60bbc84f86a917062da41b98b7a830331946348c4f18c62b3c228890c81930b7c0c18116807f00fc0648163817a59b2064c18106a200fc05e827501922c841a283430bb6156c2fc977d2ca604ae2ed801f0b6a24f432382130afd00fe0c08351061a01bc13f80d101b6037403e807f0e320d0c1a28b2105c60aa4163801f117600fc095827710ce29f448c83f50ac2058c94385631c1213a48ef84f52d6a0f142b387cf090a19f43cc4163803e210c1228162878b4a1c3bc83c52a59246638c834303020d1401f827706a24f3413f801f0256036c06e807d11760c3403784a707e6212c443cc1517de288455c8c0f0dee2462425d39d084d1f3e2b38ae7099212a4257884a8cfb20fc242854f0be211343ee88210b5619f42d64485a2ba423cb9b9163090a1f3a41fcb5f15ca16045734779a0a246bc7a8865723290f1606885f1232e3d4c7ed9053012a4f720b1c6471f9504ae2ad859b29c249f4b32403f84fe036c0c080dd00fa1c6445d801f068a0b1c154834305c62c8403f80d106a20c3403795e7129a09dc01f826b26861b6436f861f02562364aa892d30a3e0d74493808d094e0fcca9688872ba633ac2c0865b078a20fc3bc8238807f0d440c0871904fe253413b93cd0686579c06d80dd00fa22ec00f8345058e0aa4590807f01a20c3403781ff05ee0bd40dd8163129e4fa42b18e0907ea1b54284835d083654b44fd803f0be21e6201fd035219245c47dc8f3b007e27d24ffd1690be2459a4fdc73b17d22d7c5f18637095216ba4a7c3f308a62fbc5108c17182248d46074453884e10ac2298d5e929b060438c8b21068a0d0c13f807d01b6156c13b927d04d655cc99794748cfb19f434f4799a2be3ce471090328e33528c13f40c98cd6198c1fa80490ac20204064861d0c1a576a064c08100c23534064801f11ca4abc13585a318051aa64a7863da13e5ccc3cc418183020d1438c84bb0d5106061a881810c7a579c1a144c9998e2b8a14eca5309922a2a0c0c181053a09d241dc5fb19265a1214ec719053a1db6824878505190a760c083510c7a1c6413a85f7068635340cd801f0eda20ec024855d01020324030826b0b36093c14e85c89077) (q (ReplayFast.packedGroup 6 0x1f3c995864726a20a4c34b830909ea5962621c9bd12ee26ccb3589aa985f123c6b84225874a5be4112909e81631bb40584c0385365462200c6f108012fae5338424952b0d5454a4a1b86de286a5f4cab706de2f7a5d9c591141d114e2298bb297c743841da4b81817a17a458f899c96ff0c141818647036a1664aa847cf803e212441885b50f9d2dbe0da9550963f2dfc5b780d51d322c7c7394b6f9c5e3c8401b8b6f1e092dfe75280d51e552dbe2b78b6e96f74d44bbe82da96df3cac8078f2096db4194355890125492d268a3908304523aa25a1c57f25fd2cb614b88de9643315cae74af5824a009a573c8330ca927d64fa8b3095c7405c8008fef2822406249bc937227d283e2ab946f03e528365c98a0d095a2e52420cb6d1082289419a8cf691c33a541568e6c865700441f4431186562da45a4832717010c3e188830f168516a62d481ee9087033c07347db90861f6c5a988968fb7210c3ed8a0e90871f6c57a8843003e3f542da8bfc908702f457387db8fb6528c44b8af507fa15743ed801f0e0619dc47d859b24f2075457182748fb7490c13a8fe307fa0fec93583cb1086395c5968b3d14021bd40e383970f621fe4aec8b370fb62bd492183fb07b60ff42ae8275003e0a6c57185db2f5623842cd92f090872bd492182750536098c42182612e1a09fa57acaf3248609d43edd70f04fd007600e87da95e702f4383927903aa35ca507d2432c523f8c5074ae7a48629fc7f196291d412b964d88b3100e62882531c9b118222ae46098c0f17762f840e08436949f26c460a84451819284e5318a4f14251e2e3c5934e95c70a6c2fb92791086365a54ac5a30d2d2a2e5bc8a09095e2e02538d66b170110c6218827492335e2c48c4a61ab960a8a52ecd390c9a0faa529c29b2a11102e205913e8663084413a432b8662335c1958c4e908717e44214a1d943a38ba518ccab00592876795822f1de5283eb11913a93f74074a22911c93eb305c19a8a20929f136c0dd431fab1628b418f8a18929b191c1844919a51e0f8caa7857906111dbea7b957d0edd23be2f288ee917722ec504490d863a0cd464f4843803e0ff41fd855d0afa475491e8843274e4b84a4786c291df033413548bb96aa0c845c04887a68e152a436c25b0f8209d408d824b1b0e0922421c3fb07b6475417e920a8f83096c3e0483f948a0c7c53848118dd2240432747db803605ac8df47d5802236423e7c64706091d0600587408f6709d413f80c104d51de69e6827880eb00dc03a47778aa215548a24719806e010472346ebab960a9a354cc4325c11a8e137923c8c7b156c4a4862e8beb492c5e343138cfa524a187c313061d0c5e12f968086230c442fa8a33062e28c22fac32f063a31122d7c8ef24b5136626c917f14e20cac51a429b870a0a6a2a4c5f116fd13eeac9917f145a0cac50b44d9ac562e0221ac705086911d60609612886b1c0413f440b999641521e7d5cb05490a76b4e8fc0846f3c040b98f78846707f411981731ede3db4a088f6284673bec77794111df107f677681731ec1031601f887705860a742058343018a022423480dd2b2a1b5c28f40c588160d0c14e8275071600fc43b82c32a3a14c4297804724d607d40ef830d079e02f406d80dd00fa0fd41038e0927d2158c37586d50db213a41a880c503fa496c1f58ce1278e04ccb1d802d03fe113c96c8ce32e7601bc598823717dd07f636c838b2a724a1c992826a818b00fc0ef804704ea21dc16183cf00fa0a749f486d506a21b6470480dd03ea081c06d80bd01a2102c1a182e307160aa4a8e85310a9a49ac0fe94bb03ce0c34213928704d607fc17a9325018a44bc016842d2ec603c4119875d08920ec63ed87dd0f1a1ef41d88a1c86a30d441ae43cf853a00fc93583ce88170a7401f840b16a60222205d26b29460f3a1a8c35f048a383214ec03f10ee011c0fa830d086a0d0c23a829d06a253949e384bc86a3037405e84a7008e01bc03e8207110d0a7623a80dd01b602f40688435068600fc6768275279a129c1c5825310ee0b0ca8e85330a6249ac0fa81fd29760c34037842708560ffc274884b265e13d42889631112a357c01180c506b6102caf2811f06a20a7426c892919e90d4605e83512d122f8a26cd1750be2454c8638adf1e7111d621a803f297609fc82491d6886b00fc13a84a7071621dca5d830d00de19b419c8d732602036c06e8475097612dc666918b110e4b240ae843488eb00fca5d8ced04ea4f34a8e853124d612ecacd8894872344bc8f2435196be2b9441f858108e908ce0378ae516be1f3c11987770f660d4423a84d907210d46572883f2d963d4487c8fd921a646bc0e1835089b318dc2d744cf837e258a23ac6a3196a0dbc680429d919645d423a8dbb0f6a1eac494829c88eb45cc2f88a9488a718f466c837715d50d4601c9466807f00fc14dc38b04eb349c13a4277856a43a2064c47522f500fe01f808901ba3334acd9735061a03242798049078600b4a7291e504ee0d0c14d93b9265e3494aba820901110a6e25e8a7d27be582407b4277807e022406e959b2e6a33340648049005a47941e385610a6202f413b84f3279a5d041e1829b0df213ec6af84290a0e52cc0b5429b807e022406e959b2e6a33340648049005a479402f83c70ac214cc29894e5017a09dc27993cd2e82) (ReplayFast.packedGroup 6 0x21564d18bc704fe49641869243096a21544e14b0d81ee117c2328a7d04c203c2530cb27177e2c345e249a38b8e434c98a846b215203dc1a08a611346480c3024a61a62a42a423585c70dfa0d0476285c50aba25241a282f305e2298486982ef01ee12d46b28485142129861c28279073217940668f088547166c99e961314c2592a150c2a3054203cc9454bb7ac9e2eda869c6fd09ee5e6a864d2c90b8d431641883a4a15342a467b903705723dea854d1151ffb3ff481246e58dae1b9284dc03d29fd411e97d8b6787ea0ff403192ca95372a6c5b3836b15553b068098dc1220d3896983836099ef0aec15b8fba973735047694a1199ee289242aca37169601cc42a49a5ab960a7a4d1d16b1c4a41524d0c049208e3b0484d810c932b26044d18995134a25d44d084510c724872208c411173612ac50844118952104268bc4bb1a2d426652084ab191133ce67990289e6f3cdc06a8eb2a11f48e4970826a964700540268b228dc30f5c2f0843a89bf14ec37084de9d8b0e241798d389bef37dc79e41b79f8206dca1c8ec4810b01840424f578d8648f47ab5087895a18dc0939527091541662768d5084cf099c10a4d81af161b0c6c05053a94e14eca5a4e07802a56ea364ce070d92410a4a7c491091e253a828c4ad15ad0e1e1c393072501031e0638440a09f18e409295c0a0770e1c14f5039805a031c9af500d8af24d8a803cd1d0b02347a7edc5751b6538760d5851e954f1bf49694997954e2aa455089ef1c3a2a8a4b9c975134e25cc4d289811fb6265a5a2cb5115322d3c2788a032cce2d127edc1bf0d4b1bb43524b45978e264c54c8b51168a1bb40e086a4961b1604b444a8f80e62a3a488c91116193f2e088953c9f8337d45d74fbf858a348a7dec703271d3ed628895ae9f0759441fc4da38a7648fc6d14f8188c6357416f4f71a39a1f527b7c2ef28553d8e117932c9b034c4c9018d809eaf10f421d80cb2e093d4e8df82f52c2d3d460d881ab030d23664a5811911b203ac1854f0d85e20bcc784c357117e06ea721c8c919e12a6e1bb8a9a99e33b5c11090a8919308bc1118e809167394439bc2231c8514f629e88c911661cda29ec8b30a7a232254dc36d15352c36586836d15c1234604988d0910f007c204945d110e498a657ccf119f124461bb836b1985031e063891095db3144576836b195d3beeae588b69ddf05cc7bb4ee38de631326ddd6ef1b7633e2762c6e509413aee8068fed0452396a73bc38904c20bd48e64e63896e0d126fdc3771bf5356635786131ab1396673b82231d7534ee379811c998b33147344ca39dde035472c4c419cc6035477d4861960e31044ee8d3d194634ec4be80b510c1172e05285ca9d833b1411090988d3f0da434f48c781aa15aa26ac4d503751af616288c68433475410c932a8d0f1a1c35e435783760d5c1e74e1f891a5aa26bfc6891afd38360b98f569c0f1b242a991869bf740dc99691569beb1b7c9624dd7a7ce48c2237c46f20b136ee1588e95045e440a237c46f208536be1178d409b2f3b4c82c822f236936464ee807314ed361e25d84b707c9346e6908afd09de346a6b1c0d51de93576bc292a097075cf48c34a7196aa2e0c54f8a71141125b61ae896d06b53556818944522a13506b918ebe9a4f29a45bc807313ad3466a5480f706ba0d6c30995c49a030b14a5e4cfda89233f2373c0730dcd335e1628cd708e1136e91e8217266a15dc2bd81af0362136c2524cfd842e4cd430a928899f339b482e82291ffd11be237904e96332c6451244e398aa2b546428c810386138c99b4c739b823daa42aca37138631bc5a58c73038a1604379885499ef35049e08d3f13ba2e1ca688d3a96332c6c58b8b1913162c743768dda99eb596c9d4488191022e52679d15b0446421a678d4451ed500fe19e803e99c7088c99646e58dba1b8c3728bae99c3166470340ef81de0a8a66ed3cd23aa23ba66cc3370189335e6fd9436999740c47b481751de9183e07b860f08c9331e8ea83f4998b511475d4cb59c5208c477f4cb1826619344a793de98a72f1c51c833318a52f8e5f185aa995708ac118905692c3168c1aa8961116d31a65e88c1117c2222c6094c459dd64b747a24b8181aa3f725a4c3a32ef1221e0d8835a8ffb16442c790c48f9f010401b8e488ce34d4c44342258f9e1ff463482250e0e007c2d985b9244e54641d38d5c844b496438387cf0ffa2c7c63482251692156c338864319192d262e495b719192cb632095bc8ffb1f3c63485bb003e1c1c2da92270b7a2cb41c48f81005618340d4893d11be524c28e87fd120221f4a924b2d8f9e496458f8c8d04492c7e25d83fc90932fbc5108ab91832303cb398c168f9f089492c87cf10912bbe24988108f9f31a4112801f0b7649644188b710f9e2cb4622431f863e5622112cb1f170231a42fb8b1f17fa31a472b855f03f20054a7887db05362c7c38384bb096a0fe49b08aef16da08946074b1f98d202f42f4936b0b7a2d2458f87db1302266c4ba89a7037e12ec25a89a5133e268437695f6969331a42fb85bb0b7a4dac383829b0fb6129c5a492592ae92d2625d8aefa9ba2d224f5caef19e613bc67c49e9931627a427789ea993f2dac5ba8b8f141612d45c49235170d31a63b68c63a4b209d262bc50126dd3116418838916e21c1c00f85bd0b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c91b923d0afa5bf42ed893d252e004c212829925c21c1c14684092f0a19ec2388bf085330f5422e819484e705140a0834307fa0fe41398707096a14740d381a903564ffc14c82df08c611c426496ef170d0a662af864b0b921664bce427387120bdcb7e855f0b92165c49f414584e64dac00f8141068609cc2dd85b50c8e0e241fc8145052e0a4c313870709ea4b8a0a2c141068609cc14c801f0b7616d4323841f07fa129c1fc83cb061a0b7c07d84b509ea1aa4185811f2bd65bbc23f873b130e05143a187f52bb24a8c2434299803e05041a182730b7616d4323841f07120ff425383f9061a169c94b82c3248e004400a82990e0e12d427a86e926c21aa433d8bf10a8e57aa139c14106860e241fc945f04e60eac26a82df05e60a4caab85f90bee24fc930922089ab0d0c1c4810f0222135435e8853229913561a18389030a060c48a83eb2aae09d473b8f088757157c92385c91ea21664bce85f90c9509cea2f814106860e241fe83f904e60eac17982f10a1212d42898275127e48e426a43aba8be0e2416f84b50a1254343ea8a8307d6348ca7982750d8623bc17b8fb484e736241c483fd07f24a5c2af80152ace17242cc85970a121c1c25a864b26c2139a0a0d3ed04e64dac13983ab02820b141fc833723aa0f2c1fe830d096a14fc14084a708c61a9427a89948a7f0aa4657414184e60eac19b82a9061a0b7c137936b07f203ec20f91d507fa129c1e5950d279212d427a94810ffe5bbc029888101ae035406988b9198a05bc476853f028228b45178a27142a286451486ed0c720e0c2e9963882834f6c6f5814107062e8a29fc53f04463102476ca251bd62f52440c9b3130626ac4de88ed13750eae13985bb066e0c3494b82c3248e4fb49b5801f07f20ff42dd8011053209bc00a91d50e120f2c2d384b5070a129c9b084f5075626044408aa115562a8c5548aa50c6e1bb45a448818a8e289458b8881163526064c0854713150eae1d594810a8e2894039965d2571151eb7c85472d110eae62183aa91db59ac4bb48b9958a2afc54789f0910301ccb31429991da12345414273a7da0fe41fe83850e120cdc6c485f7141a17242af826f0732517c13984b52aae20448fd86971e920a6416291408d4b28945ca8b5917262d6c975427389d20fe41fe83850e120cdc6c485f7141a17242af826f28be169c284888101f60b1425a8d232a1a1f5432791fb1f6a0fac216827328fa28944cf8b9516ca2a845cb81c50d4909ce1fc91d5055222e45648273188122061fc83fd070a1c246c485f7141a17242af854d28be475415485e905be46ec14084b508c6193c9158caf11025be462296891702427a440c881144928362cb8aef1a71192e1c4945f252e157c0088a5d0b910626325818893ef308c59349a7a70a0bcc9154999959a27da208c411141925d62538975133e26044d395a913312636275898ca0c71a0433f8cbe9fdb23ec6194ed19c923edc1178f6881b303641a14e67a13632425c1cb8323692e665cc82e08cef1c0c25d8676995732ac768822d1ccd3bc61eb945c9cb70fe491e822499473edc7b48f8b1c923b842a9819290870dbc65e41ed8aa607b42c34667aa1a210c08a440fa8b6103c33386611a7131066209445212641acb47906298833fdc7f5968f1fd914fe6208ca30fae0d2477880d51cb5059e29f81669df70e2477d40c9894e0322258c0e9096145e605e85c48bc7178cb0d5177866648d2065c0cb2701099e03282669ab3165c6ac4b2d8e062cb279fc1e32551243e1c4890e97f31a3c5fc41678a72059a77dc6fb274d351e36a8d4685fb079417e4eb3895a4c226fdc31929d530a64cb8abc98472cfc6fd8a96892f125c44b4c1b8bca24a68bb90388eeb42a48ed91c2892f215424b850127da1ce224bc4b510aa24a4154827f2cf619f414d82791bda1c2c92c93ed0c9e499c20f84f508424e1c361845f0abe308c61483f1255a0b7c24b8c1b090a23aca2187749837306c4d98445184930a625a827904fe37b492c8c2308be0c341fc83eb0faa3bec24289959d662652611d2a71f052fc66148abd18462fc479f84ef072545de1ec80c691730fe4b77903d00da22e2441c3351105172e0d781b50b9545ae887817902ee3b7a1d5cc27167a28b41d589ba9633489490a8c909253215498a827f070a422c1a084b50e164fb40ea926709ea1084280808b04f219f4586892914c329845e3492988d60bbc4948485144a2c6407f89971efe3da41118fb6932f0ddc6144929932e45447dd892901fe28928a8c377167d265e4cb8980a117496413f4eb3988a0354b7c48ff91fe06323b7ceb322a2422c3b7916ca2c7004c8f4515d8db20e72887cf9d221e05d478f5047a38a448a508c503031d21565089047142221544a485c725f609fc1c286ff259212d49f68ded0faa4ab4357827907f2597c408514d8cd2486c8e64daf97de2ae4b9d8c17144225446074d9788de365c6d78b82a297166cb25933c94232154a2c89490b8e1bf4869827f070a37b492193ed096a09e422f864f1a7235bc2e282630aba157c50890f9890a2cc277dca25166a2af461289b3184e01cc2c092ce892f09e41cc825f04ba432477d864f092e573a870d3d9228143264b086e89e1355bc4774d658d6a1abc5778d6e90ab2154864808a93475a24475822f2df1) (ReplayFast.packedGroup 6 0x36da417c25b10da4dca33cc38b04a6007c2af859b29d24c54935929729760b441618013002a53cc6918a95017a176c06c882f0e020cf419c938f11f60e1c99187c10cf22d0c29d835925ce172403581bb0a26284423284710edf3d0468d876e80d71254035482fa4d62a5405e80d9105e24462de8bfc905f53a498a9297002653cc54a859b04de096c55085f90abe49ac05e80d90bb6007c2e4882f034e0d6428f932b094e2442417c5db0586157cab886dd260e2d0c1a193eb276a06a4aa7882f0a392a8657f815d27fe0d0a1c9c7cd156e302c1c98bec9537007c9958342952b4a5c00993150586157ca7994e1253e069c9b68dac9527342c4ea84451a051a1e02e80ce821b3b240868e38842f0bdc10b45bf8dfa14042df8686899f073c9eb414f817a280459e8b2b16522cfc54b8b2516762ccc37986390d02053c09284ce951f02f499794fd2cf62922541c52f149125fe0e5818d021e04444bf4a6bacf6538446e4a5dadb64112244c1cb091129261f384b507d514deb3d855d0a6e53841b14a15a40e17c473f406b80d604d24fbc5f11fb9214e17888530375269eb198bf68c33593c30c8bb6892312448f3471181c21c424cfd351152a1ba24cad43f17f51c461d080570e21262e64d8a6b025229124c0d2b32cb6297a4bfcc95239925d64a4945923b125ce9ca826a8d771bf435d48bf94fa4fac1f544d58aae135226ec0a109ba22fa128c09f117e168c12843e387ca0f8c0089716880f0254203493b9f0a42742399094923f401c5bc46db8db6482a488cbcf17da302455b8d4518152426729822f1ef123b62b096ac91bb007c71244158142105245cccab203d137626e8416916f408479591451c4244c2443ccd112112186131931090a7027c1a99251079d129637284a48e771b4c8c3854f231113f673682b11d290c1e27e830684ef09dc8134075806e4fd403a46bda2965382354cbe918151a9629c85410c9e4ad2325cc17182230545d58d3b17a1192610f90948c4f4e4c5d28f188c332f741b58ab48a7f4c4c13588ef19fd139e36e86d52c3d132626488e889ab41742a9854f20bd132682b821f2149121e33492f488cf15e41f5445d8c6e2922209c229212d0ec62eb92ee875316e42d995ef1df50a660e381c912fd09ce81d8a92836f0a6c9c340d981b206dc42880c4836f2c7c06c41458d6e4fb206cc145036e1adc06c9656836f0364a3a8145892e03662fb85f9053603640a286b716da0fe49f680c4828b036414d85f92a11050692180c481b317dc00f814101b20a6c2dc85b30df60d141a083990c8e35bc28e40d981b20ff466c8cc729762d9c0a085b90b661bec00f82df028a17dc0db414581b22d9c1fe94bb05be33641fa806302821bec541900d0cf20a6c6a688b681b305042de85b90b661bec186801f053617dc06c94bb19b20d0c6a6826f28063f0486992c914be4ab416f828121f2218206cc3f90bee0a6c0a085bd0b7216cc37d801f028a0d0c323932b1df635bc34488851bea368c13982c501b109ce238818f160e29dc4ee8dd1170d051600f81410df617dc14d85b30b720fe4137923d1f820cdc1cc84a70b7a05141628298828b007c1fc923d1f820cdc1e584a7061a0ea49d4814505be43846b285790502432466b82730d490ea619b84a705860a66b2590d327da13a4119cc69181d05060a08233068905060a08cd9068608ce92181411a9a08cc9bd814104660d0406285f70bf20e6414d8d4d07e252ec00f8299096a4fb49b083a9075711ac1ab43a98bee17e41798ec52a8648ac1d493510afe24ea1d4c5f70bf236241d4850886af2efc2428b26853305041198341018a09bc0cd93c90bee17e41cc829b07e252ec037830d263a0bdc17780610a76517c94483a908d60a640678cb1178e2f244d48bc1142e2abc37681c11d650a6629d852f110e3632119c141018a0e6414d8233008a4e2c146c4b127d908ce0a080c504de33640cd93c90bee17e41cc829b1a9a52ec9d482df123e08cc49e90e12c8108ce2fb8d4d053617e4a5d82df116e4ea413794030552066c9e483f10a7219242bf84670dba4f0c1b093cf237a357ca40848518e62af411988dc828b4ea432791a2828305041a28145039a1c241c2834107f20c342fb826f247a0a64146864d07aa486c1ee8a7d12961ba4067935106ad0a369b583f90796305c5108c19051a304214cc14526d60fe40a08345028a09bc91e87090bee07341c2931519d24f64aa1846b195e2d2a146c6ed210d05160a0808b02820d140a293ec84e739ecb779489157105160a0834507fa0fe40a2841f096a1aa427a93150e120e142fb8e1f13ee5bbc6578485185105160a083fd07f212d41a2826f247a1424a2f84e90e120d0498a85a70bee47ec4d38273028a2eea139c973168a2a6c6fb414592225bba0a0c145272e05140a0834307120b8c15483fd07f217a4186801f04e607d4162950d0faa1b2438384b515063e0414685b50b76191c06c857d25c24bfc21682991b2e2d7c6fb8974853313241d88446851b1c1c28e81ab094e517c1f5979d0826348c64f8d970992364430c4273828a05041a1838907fa0fe400f82730b6a16ec323828d0e0e12d428e80d9034e06ac14b829308c624f4313890124be1a5c135928709c10a3600f8141068609cc2dd85b50c8e05141c483f9061a)) (q (ReplayFast.packedGroup 6 0x2afc1cb8409158a0eb44c18703003212ec1ee88a1117a2b0c37897ab0bf61adc56343dd82662afc55a8409158a0f7422783ad1306071c3d8874508664c62227c32f152d10260e384ad0c6e0ccca4143898e065e3c1c494a324b64b4cbbf84d1262621f42b34397952e04cc55f8abd072e2b148bb8ab50e1607542048983038a18dc2558073066a4c643a187470fea20f49f292b108a22b1c56084f70a3910261cb8ac5157a04cc55f80bd15861bcc8bb8ab5152e160419a8925107a1fec9f284511582235455c4397872e260c1d6d4a3156d0e5e1cb830d02922ab40e28133157e2af42558a9700e64c643a1879304ea35e447e4397956e06b625d867482932adc1d68983152e01cc0d68ab5065e071c0998abf024e0f746f9814915861d0c3a287f50f620e5c36386f509162b141e584bb07f60fd4bd596ff0ed90f760998abf09562af21d6c1ad156a04cc55f80bd15861bdc54b832f12b61ec441b8ab72946428456241ad835a09bc56183ad07b72b14099879f157d0eb692184bb156d06b61368982826706b45618133158a2adca51898300320da42cf41ad82662b144488019156e12dc3208703294a3d2c6be97ab0bf622940d481ad255e35648b28d46826704cc5618707156e12d49f48983038a00641b488912486147c28b8ab5035206b427486f506660e5c3d887af106e20a455c8b1109ea0eb455e8ac7158218d443784a10dd22accbbc978514be1a4c2d38023162a22521d6d243156a0ccc1d6413382662ae21b4c4b507aa5da470e8440826704cc558863906d22ad4199895b0f6220dc55b84b5075b2c4456392b1157904ce1b48ab50666256c3d788290f6a1eac3d887ef156e12d4af3972f0266480c1ed83dd1576113c222898327d2074c36a86fd0ac62b1c2748ab909ea2af456080f7095e5a8c437923b117e2abc559814d121d0da63dc8ab680332adc36c85cd13e2102455d850f00320da456186f3157a1e84563886913064fa425a83ad157e13a4445819d8c6e19fc22893e50fee1fe4402880f033a48ea434c40915760da42228ac28f432af455c850107590da655e8ab9075a13d4560850113e20eb42748019095e176c556838308122aec28785cd158e1bb433f8369156a0754afe8abf0c6e1144a764369958e02f44c181c50bb6175436f838d0666520c523863906d20c1c5588ab3052659321d6c01913e21b649f68517156a12d48bb8abe803327c43718891158a21a425d85d50bae5eac1d6885109d200644998ab5158e2abc3d0867f11172b0427a8ab890d32b0c56294a3130610242cfc4451575102626289f10bb22b0c55f859f158a1bcc3cf898301862a5c2c0833510d20f2c21e840915711e7e379879e8b3f17642f2859e8f3f376c54b44c587aa222a219c073152d10263cf8ac508122b0421989f1157a222c55f845122ee4f9455a87f727da20142748501098a2b1a445c6d90dc612d4adc479f8bca176455b859fa946214413d44c587fe1024560867f0989136e558811b15650d6602581d1070a0d649c840ed81da060c9f640ed84da043c26d833728060b4c154801f01da07d40b6814f03a20e1406888e3011a566c92183f30d923c0c05480a72085136e076804b0231043e025801f01da07446fe40ed83ea0e6c136814f03a20e14073810f01da03ac06d958109b60d042cf866b097236ec5dc4359a396022a0a7d3ed00960d6400f814f021e239c0e884f902b2037a0a7c04b2d5e0d6413682c5066e012c07d81d1070a0c34a868115195a039c1ad80b30186490c253814f14122d045bb8a9f16aa2d8c0df83830a1e57320a7c35903a20e14025811501ce490c25380c304da0b4c19e833709d212d40a78b3516562ca459b90d311162ce22cfc04b2826480c1a08bcb02310d66045870b2c622cc2138c79f06b209442cf964c82233334acd828d11c5012e138811100960e6c045963116e90446138804b008a09b41868337067a0b4c0888a8b29fa28245a08b5516f22a7c5bb8383024a29c405d90d3004e2df2138cb0700960e6c022804d002600441fe81d1070a4904524852f0a72240453581811661012e022826d13020e6c009838500960934b4085a30a721ba49f481d1092606e2025d243009612d413843e78302109c91986e884e3490c0228981073601340098011070a09c496383e70a5e14e4535818117f929ae05e8a8f0b8909c602281d12481012e92184a7008a09b44c0923d0736012c026802f002a004c00881d1070a02f492087e72d7606e43ff88cd2d2a14bc29d85791202024c1388a6b066e4fb457795b307792bbe05e80d1105a06042c88a150c9529ae46687ff017a03441a088bf054a0d1c9458a6b297220b2138c04504da260491e804b0ffe0e6c026801501a20cf419d866b15de09cc364816d1b76029c73382711fe5260602281d12482490c583839b13020cf4045963117f926064c08b0709792606583839b04da00541c280bd096e2bd419b93df011624ac4c04af5894e0114136804b00220744186821506825bbc0888b1701be02cc6008a1f17522adc6028bcf07062bd258bc34105a604447df90d30d512c1e022804d07f12bbe19e808a959b0cec0624271974209c459342438b22090a564d28f054d2aa6aa394ca954b07ac6c18da12dba373a551cd6f154d2a8604487da924f03c44934a95806a) (q (ReplayFast.packedGroup 6 0x47c43b384050a4607ca45ec55b10ba22962cb922e8b0b478c28c456782e604721deccd9254d0c562ad83bd2c864abc69440a7ad564f8203dc07b2022029c8379103062a3a5402a8f1d069b0354439431580f6404418a803b1e390c5678e807b2022440c053906f044615bc2a983150b0a20743b488072a0a159a18ad1030bd217c4882831521ee16641a690f30ca7157420e85c4869b029c837910300f6338c8084315a20617c4882834d21ce01ec8088653014e41bc111856f0aa622948798c910f761ef43e388172a0249fc53c831521e9229688185f1220a01ec80880a720de088c2ae94f5014e41bc3af87c72a02370c87a4653869a439c053906f220615bc03d90110446154c4038db90ece194c3e190fd192243cc2c3c55d2811159e882834d23850c56196831521fa0fc45228d610609082e06a942683db015cbca40a7a2063c7403d901103da3a541178553014e096c85894b10ece1ccc45e41ed83da029c12d90b104a61e6c78e41ed80f640442a980a704b642c41299105069a439c11681ed05523c7410594b10ebe1d848f588170482149c2b3858683db0184053825b216244141a6807b2022439c11688a5010e154c1298f1d041652c43af876723d61f0c120852703da194c87e8c9107e643ca452d0e700f640440228f9b05ba54aa3cdd56123d6207c90944fb8aa608bc4b592188607154c4b595aa814f2294181807b20223c7401d91030aa61e6c74a940304ea35e427d90e7014e0d3485890ef08d64414a6f80af0ec5029e3cd8e9500c222947cd8f1d041601ec80891030aa60f4c877846b033605cc06880a6914b229474a879ba20601ec808923d21ea486447a876101a21e6a452c3031bb2011496680dd19cd0c0e03d82df05523c74105910300f640441818e95259a0344af843038552440c03d9011114a034418148a58552440c03d90112a261d843cdc81711490c0e3cd8302917b01ec808803b01aa5082452d10300f640441178553247a43d48c682789117190cb0a4303a47a43d2105c0950126229487b407b8606082c877807b11161edc08e8f1d02e6022c7cd488b8606082c27d90e680f7440c18188771d2a09d40fd90f3041601ec2f4822504b64c548588e0b220901ee10590e7060621dc74a823103f643cc2a8950704fe3e6c068813b00f51cc61da80af0f7d0c0e181926b21e50c0e10590e706063a543988725220a3c741818e9511160354b4348a59b8e42c2445c3031d2a3c74392910500ae015487a906f247a094c82d886d21610c0e39291050416439c02388a522060c0c2f881f9167628ac2978227065e41bc5fb826d26390c0e44588a5008e082c95e808100be0c0c873827f063e1edc956488ba2061c94882854f114a011c78e820b21ce49ac0fc90f30a5e222c3dd91eb117a41bc98e882f04a6558485848bd844e17c459d48a5817a17a478e820b21ce54742b290f3220600f495e906f044e2c4a450c0d513ed1d06935822480eb1d0403a473d8842171a398c23122051c9610594f105b5083600986788417083487782cf1f36082c78e8173069a1c94244811c8e4b082c78e872524d603644d74725869a035474a46798cf24f22106d315041707d48778f9b0e4a083474a91051e3a05cc39890f30aaa399c4158009012a024c3dd90f721621dac6e3937320de440c129822904151cc60fd8725841a3a5415482cf1f3643bc78e88a121e61cc439290fc8e6343bc78e9105033e4adc1f6910321ea17c406a8dd32ada43dc20d90fe8e4b05cc083c033027a035486b87310e5a1cf439296f5020d22861678f9b21de3c740b99105041a3a542aa882b0f8a1cd486b420d90ee0834882488b96ba3e6a106c2cf1f3649ac87991030a9e083441287c316b908361678f9b008e43bc78e8173220637640fc811d0a622bfc4458891049e4e54106819a912333a4062488ba42642c23bec21519b25e4a1a6c77d069a02223bec34d01b21cbe1f98140869b376406880bd220652ec06d80dd018a404478e826d0aa600ec17594df0ece1ccc3e18c9121e6157435e942121610bae154834d08d5083606d8da4815f024c3be872f104649ec057836f05d507c62b787d10f8e1c7c3b48815041a07c418a883486e70dcc1bb8375168d0dce54c8373153921f6020886f807a3baa199ca2506662a346ab4333978e0ccc62a47a7a3d61e9a434c3f10a52445a3fdc1cb00fe01f410347f78dae37e23f7c34925051e867a993348f3f250cbc582248b53155c2d4432b87820f0c297832a8e8f124cabf47439a7e34bc22289dc8d8f372c13c4693ad524a5233bc491037518d625284bc8b3f19acaad45678ca213ea286c399037513264748e6b09910a8e15188532295136e0d8815d12e51346183924a81df3c3407744c58d6e5422245c5f117c510ce49c83c086d313141b443dd897619dc6b388fa875b054494843978bb6590a0a4d5230fb504ce05e8088823b27c400cc133157e0f7400c8983017a2b0c55e811d09562adca5193ed158a13dc379925915820c342289528823b00644c183ad02662afc55e84ab0032260c05e8ac3158e1bbc0a48aad0ba20f741cb850d158a18b431b8a971ada1604419811d2802136a1edc66b24b100661ee8397003210cc22783db1585113e38583852efa356c9f643db87b610ce55b885107bb2adc55a844f0266) (ReplayFast.packedGroup 6 0x79406d80dd2b9600b427980bd01c60a7c136929d0cfa171c22d82c1054d038e2cd809d04961b0c12f849b08b635bc212945912920bfa050d4bb015213cc0f2812f121e037406d807d00fe034438a87fd2b9600b405080e3261a572c05e873d06c20a7c94e845bacf619f417fcac907d50a7eae580bd0f664fc494786eb053e14cc93e40e381520fc405e8e108153038c097890f01ba036c03e807f01a20bfc24880db01ba1c54068856b20fe44a48a291310152540422d8957204115ae06d80dd0e2a03442b5912b210244cc393d501085e1f7a2b5c0db01ba1c5406880a908b615aa38ac1e5280e028cb1f456b8a9e000401d95052ad21c9c892449183ca3cac7918d831e5a3c142f895cb0f9600b40518f248153079406e80db01a20a6c0fc926b1012572c2a6802d011a028c21380a91e563c8c7968f052c8a3c92054c0bd01a202a42489129223e1f4c89840a9a242444c7d58173015112462f88c1488b7079443c88c12b9600b404680a30e96116c000902088b700ec055872b0e6a1f1c413845b20fe44a4a80913088b7088c906907685ff038c0f2812f121e037406d807d00fe52ec14d95cb005a0234051845b07e60bfc46094c7007a124428cd021202e3fbc80c85511089124646094c7007a034438a42ff88b60fcc06e80e3121e0a6c03f81e500fa036cae5802d013a02f417f8dad1292171c2ad8a0b017a2e34253811f01ba036c5c384912df6110cb8c8b6a85ff116c071807f03ca01f406d80dd0536572c01680a32d2201fc0f2807d01b60374ae5802d01460fcc212809d0b3602f4997851109ea12d42e1868305fe267c12f8cb288b717fc1fa40e380fe01f4487812f01c6116c1f980dd0ad6108428c456b81c601fc03e890f025e35dc22dd4bb03ca037406d80d10ffa572c016845b0ad6531c06d80dd297603443fe95cb03ca00b422d808d007a215c81085512741215e01e8715a73e226a2b5c1e52b9600b406888130ad60b8c38a84832316383c05089a528622b8a38ac8130e2a408480b8fef0aa22c6238ac715113656b493a4813a23e4054b6690b48ad715ac81090171fde15447028d8f192115ae38a889b2b5a1eec8308f73216d116e4608ef31e463c3c7828f212822226c79287bb01421f1c3b592251c0a120c171918a87ef00ec111845a859342a45e34119817a2cea071c90f07ee038ca8b914681c7243c06880e31e1e212479640e3921e0fdc06880db01ba01fc0718dcf218242dc85995cb0be2374cab690b9217a0b2408c8f888593243c85980bd01a203ec0b987fb0ad62c2c20d90b481c7243c1fb80d101b60374097807f012621248958de521020e8402c95cb102602ac15f872b0f8e489424181191f56038c231913682330b2408c4813807a00e489088131f5521262c88a1490270b240fd47fd90f22a921fbc07f00fa036c06e812f07ee0aa40f280bd0536572c39e87fd035e383c67294c921511ff6154836129920464854473d8daa1b7c1ce87b287ef243c0f2812f01ba036c03e807f01a21cf4ae5802d011a18141fb962d03ca034439e95cb005a023430284e30a0623fa271c0bd01a22cc460a88c10be2138a39ec13f1b42378c6c18ff91b9d18168a28f2d2be2408a1fbc3f71e56138e4b7902087ef17c41fb83d31e450fde52b95f10156400439a882724250f4e4608ef306063b7a0b3c591091504bea0280dd00fa02f40b3886704b621b41e9809d0f820e7498e82fb06021b5429c964d025d059e03e80dd2e02501448780db00fe0fdca5d85ff02ce4b2437e8aa7118a4cbcb168bb10d6e34d485483a518d9059e1fb85ff2976169c92c827502ce204ca02890f01ba036c03e807f017a19f42e3947509c6492428c962d2d8e12d485491e714c1138e92c84e909ea140c586962d2d8e0e9485484e28bff02f41f98e0908ff1cf42b143f79026501448780dd01b601fc2ff847f07e608242b180bd023a496406883f710924444889841b0ffa285223fc5ff121e496413a82531026037403e80bd01a2215c23f92490856212408e447fa4b2204ca02890f01ba036c03e807f017a0fdc10389430a0603ec8e6860517de288460a811f08850fde92c80bd023a58b44d38f4108fe04041fb48579e3e42cc56f9106909330645988bef182a305c1ba970a8bff496440981e100fa01fc9648aa7265e13a46d7857b9c1e4a2a0b3c81300fa0374b80940501b601fc10a821b19ba09b42bd85ff198e12d44ad816725921bf4553932f10ae13a43458dae82cf086ca0289630a22215c0b381bb23161c7494c93d9030221224b1d249085621224adc0bd154659ea2ffc07d0436085496d940503c2243c06e80db00fe0fcc29d826d04a602f4104851f1c121b54b3d85ff06a2256c01680e705ae288c78f90b32026444c86c924c92b702f4b3d80d1011a543416b8a231e3e404c88990d912dd250e25a82088003408c779901700024062491c9232c222a62491c0ff2ccd05660ac840d89f24fb2160c923005a40e42068b6f0581243ebb088131fc523f61bf8366902701fc03e8a848d074a6404e42178dba1b5c94482168a171b5c179827286cf1a0c285881286cb2bb41b38ae106ca2b421b3c36706e2312a1a5c50f024a18e44b180bb06961c82474d27319f6577a461c6b7074e3624a2f8595117a514a45fc03b085e0254461872b0e66)))) (q (q (ReplayFast.packedGroup 6 0x7c0f582152a8a0a0c14f8b3b167a28045948ee316690a7e9d9864a850702f408e82a919d6034499784f529025a3414e8aa9288a0ed40f287bd2cba1f74475944b05065534142c42d08910a0e22093a90c9e0f9a122cbbb182a2cc4100cc17144221c460741fd828200020f5cfcb2c5907960fe8ff083b3109c5e88bab04022cc209fc72f000104be1f9924281df4d4407740a1803e4f8c3418e0f164232b2001d4e10d7a0b1c151400181ba01fc000800307e61612001c00129760284487800321c6408488f911101e30ac4a2240e380765082001c00129760284097890f01ba036c03f80031e2e23047798f2103ca510a001c00129760284487807d00fe03440019015007a15441da87c50e6a038ca10900081c752ec05e81e3204a156ca708dad22961adc355842506a24a1a001c0e30142243c068803b04465b34001932d21b5000e071822300060004a5d80a1121e037406d807d00fe04fc0ec889b28861ef41588817053620d432880f1225a0fc489f41d9a23a0fc488b413f81c6088c00080a1121e02f4253813f03d642d40f1859b2246156ca70914b03b21aac358841104be2eba09fc0e3044615bc00094bb0142243c06e80db00fa01fca21939b05520ac415a8651053603c49c88fac81e30aa405e95c9249247d486c40e380060004a5d812f121e02f40688f0520ea13cc0719083001f156c6d6932f29c1000e097890f000252ec0078fef027e0f2c05080dd01b601f403f80d1003e09140789077085e000cbd09072848b419c7f7907f1e0a0f2c05e80d120c2024c071855d04922dfcb489077085e57c45e982830fad038e7f79061012641fc2a98244801f0f2c00094bb014204bc48780dd01b601f403f80bd001e360c4608ef301c603c479295010fa21f1c38f87bb10b6094c9e4933d013e4a7c29b889b1e41038e48780a1000252ec007812f1182037405e80e283cb360c15482b527223b7a071cf0f1e2e3c7c1a480e2801f0f2c00094bb0142243c06e80db00fa01fc00790e32012088c0f28dd501a203c4b6690ac83cb034439390de801f0f2c00094bb025e243c06e80db00fa01fc0f2829b01e217fc00741d999f61912007c3cb049600ec02c81d907420a7c44d911f298e446404a95010fa21c7c3b48285001d0a7e01d87bb0f8a1f1c3b495012262088ca7a424ba02a00f428c40f18b36078c0518a67250e55ac01693cd083e03c490042498b32194a0f2c0012976243c06e80db00fa01fc068801f03ca40046e790bf21660ac411195f12a3e02340b9802d01ce3e220f2c001297604bc48780d103ca4444809884d2d9907960498001297604bc48780d10692079400194c7007a4e8c2918fa483cb028409780dd017a038e39e835d1655000e2ff8001825e243c00183f309e60004895926b227a420479691450e96408c2a983f7296219443af87c7244a120c2084001800613cc1f980a1025e243c06e80db00fa01fc071800121c6419c86e810b24d64022000c0e324d6077406881e507420004049824920fe3fbc2f8854f0ada57c401d80a9051252e2124c093074201644249021007625bc15f8287297107968949075202e17c42a7856f04463724a82400181a2000409f907f1fde418483d85f103c6374c83b80a3005a039c0788f7d20f20ad42368d92800303440008de3217e408489d81e303ca0aa49c8962083cb378c4b792f9011a1d7c01687c701e2256489a40018216368480e90010002078c051802d01ce03c47b3895f2035042e111956881c703447918f2b0a9e17c47828d830f963c9473f92051e1e078c051802d01ce49ac1e94003825e243c0018f2b1e5a3c1479085f128c63bcca91890f00063cba054c59124224812001c90f0142037406d807d00fe034405480e30006023404a810b0eee0ed43e28735015a079403f807d01b6037448780a103c600b414f824b01ce05b416b82491c1e4a7c656826d060e4702124d2870492109c885826d06c90a7e12580e7053d0b061c0837d17990a7e43b952305b507963bb81e48497501c6ef41e581a21b3a085c12f014201fc03e80db01ba243c05481e301c6023401680032242436c88f907303d6039c0788f9f2236180c0f29015298e0ad4a8283f710d227ec085876683cb548c89140e3817a034414f82c101c602ac6d4872c81c707ac0f180391f3e039c5188c1481530344054829f2242436c85a911f2426207c8f5941f220d02a60688093217e42d486085510da10286097890f01ba036c03e807f01a2079405484f30142038c38a824b011a00b4ae58d830126373a125c24b05820a7c79585f11e590b0689085f1223d092e12595171e5e448c14fc7772745092e67582451e563c1479094631de509169d194c71025038e054890f01420fc409780dd00fa01fc12580e30d86496c8ae827481c7079406d80dd0536572c016808d09e6109c07183eb035e14bc29d80a52a3a09141e782a901a2138c302424585360d5412289010e1609d2125c07f03ca01f406d80dd121e0a6cae5802d015213cc050842707e204bc94783d501c6172c24c824b0536037406d80bd01a21bac4d285330c1a0aa4a8e8675126e4f0445b40e383ca06ec70780e3251e119c18440e38dd650dc29d861109420faa050c0a10152079409780dd01b601f403f829b2b9600b40718e0f014a092e1228c6281c7) (q (ReplayFast.packedGroup 6 0x3fa40f7830904923f32184cfe724d63dec90c87670e660c2477583ff079507f604a803101aa07f4acf41098aa60c241f381091f91116e7758fe724d63dec220c22f24321d8440b83d482ab560c004815487a74d5c90241ef87a63f9c0f78e55045e08a47bd8f8708823fa40f78e550bd249ac4178fc31c163e42220c1ef1caa02f41e98fe7045e08c47bd8fad24d63bac06c80d5135d0f4e77581ef1caa035405e899083df02f40788088821308bc02b8035152a07bc911810909f607143af86f328ae2a1a1aac1691ef63f9c44d87c50e6a11040688eeb01c63e442248fe907a63f340518a67101609b47c380c504460d52220cfe708823fa4224c5f1180d11065fe83d31f9a107cb2b43f7813607f21f3c57d1fce01b41f3822d045e086c7d68e55077a0bbc07886cd17710f9e2a994b10ece1ccc3e18c911f860f2c20e83e687973f341e58d9f01aa39521f3c55d03c222942cc82490bf208621eac5530be2474c22a435583fe0c2472a80f11f5a079c1aa80d12d9a3e44533826d05c225721e9c3ff07a30f2c1e88f8680b3088c2a9805887a305a47bd8fe7044603c459743cb9f9a03c47ab890b1f920d962178bfe86ab05a47bd8355265a3f0a1aac0f11ad23bac7f38fc9009205a47bd95692e823fa2078c0f11f860124000836506aa20743b48fe702d23dec2a9822329623baa1aacfe701e23f0c024800102d23dec1aa822306cb4aec7c343559fce03c47e183ef1f9205a47bd83f30002154c0f8d46b0bd2225a02cc05903e25402078c1691ef63f9c1aa822d01e23eb21aac169265a3dea078c00102d23dec7f38d4d1f760d54008932d01e2088ca22807b1f0e0aa48294355800205a47bd8fe701024cb403082231f0d05a67f38047252e3fa42f8816886a321f4398416986aa301c9358fc32a3a14c41aa8fe7008e4a5c7f4854f03be366c000827904fe21f41a883b51f221ef43df882f04be205c4118f87079a15bc11385831f5a19441cc819b1a9a4e2412793b3241224a40b48d5f1f990d567f385e924d63f0ca8e853106aa3e444178f870ade0d947d6822710fa403a1b2c0bd0336093413780c486ab011c94b8fe91fce153c2f4926b1f860d462c8887d17c50d3612d82532ac23e42184cf8700aa0d347754305896e5d4a17fc0d52b450bae58290568547482c17e928e853f063c08e428385a6022c100d2c9290d07f68f887c700ae10bc52883d083d74c4c47797090a7d06ce2dd8c3b1279059e384826f1bad04fe970830481e7411c8a140c7a55a0114063819b1a9a4b340b391cb036604fc13a81eb0b36091c07941eba396133c0d9413fa69a04fc12741b3831a54cc89c86d90d8d063613f82750bb609aa079c24f0b4604fc13f88ad01e504fe2a085311be21edc31440f3803e04fa063c16701e6031c215818580022ff2063c167039606340d980f3018d059e00f8183030a059c0f58001199a566c14d88e283d751cc3344167817a051614d8668827f14c42a0886b0c5103ce97b940b2e41031e8e891cb003e011496481cf272e5554495851d01ce06ecaae86d902b6103c0638194814b2ec423280dd1c0d02869ca818680ff482404a942480fb089c1168ff4805b5314a6340038aba0ff2000c001003e03141c280dd01b601f403f8003005a3364b1680ed03d500b600080c5070a037468a400382ce007c05e80a1000614ec33e85bf1291000e050800302ce52ec000801f018a0e1406e80db00fa01fc016857b014a336437582de814b00b40508003017a00040628167297604fc1cd826d070a037406d807d00fe029417580f328b24c741ab82352b6103ce997802c814b007cae582a501de383c9a0402d82ce000406280bd0b8e00b4136967b263a028400194bb027e007c1c280dd01b601f403f94a324864fb427a8341096a107cb468b6f06ae06ec1758e0f01e60a92016c0a10006000406281672976007c1c280dd01b601f403f8cd905be572c375802d1c1e029408fc41f27d9028600080c502ce0e6c1c2855b01420cf493e950902ce00040a280c4814302f400080c5070a059c0a283148007059c00080c504da0e1406e80db017a02842ad86bd0c1a000a050c0dd000203141c2816704da4f2404e87fb023a04fc06d807d00fe047c17880a100021ee4062411f81ba03141c2826d2792027408f859b267a299c11d94bb01b602f416f914b1a4659341758a171742171c5e186df037e10944588151177a36c43c54167827e0004062826d070a037406d807d00fe07f41f8820129aa1df40fa81f910ee0b0c3fd854d19b204740b384b50141059e068828322ea059c7d7914921d242148618f31074201640708e0282cf0a7c7708f391e2201040b3429f81a24e8c04990ca85070344141829f1ebe05cc8d38f8e853f0a7c01e8173076a1efc0578f90853f3bac0208f1502ce3d72141cf4502e63f0a122c6f31125080603e807f150a07f409f8001018a0e6c1c280dd01b601f403f806f017a12d49f6828306824e443fd811d048a0a7c100932f09ea18b4b4682a305d62982151c0ef05e2335430b429f817a2cec59e8a01164e2cd459b86f32959080603780bd1776080460a4245817a109c1224283800203149f681fd096a0fc4253813f003e0e6c136838501ba036c03e807f017a33640f587fb0506109c14f8b30850702f408e80db01ba) (ReplayFast.packedGroup 6 0x2cbc037830d017a301c062833d04da588c6048ba9047206843b941e38a320b0c16894bb03c649ac29b80d90a9a3ae4746811d1e922f7c1a487248a9b0b4423485192976152675c81731c7d15062388c008a7f0cf425e45198a3201bc29bc50d0a15146693585188a475e1c4c4451981b229fa286c39924820292285d70f04e9138e06a946889630e64920801888d30b44167802087cf0efc691928686cf00f4a204359a4d63eba179c41b2a7d02ee4f4898f09da27b2013cacf146a0404630401997fa0c3413680bd143e301c5ff8ba9070602ec92193ed265e23542818019094e302c6008c05037e1bbc0a8867f004e369c092960483eb004c44a4161a5922be20a7d1e508d1043e17a933481bf109c1c29243112a12d435240b1817a2cec59985cf0a1e28040e8924327da2cc459784e926da235425a8851166a2cfc59c8b37167a1bbc0ce40a5814a043c59740a583ea4cbc0fa80b12976053c06d8161021e0e6c13681d1017a0e1433e967b062a0f9c98e80ef08d658bc46a80a5090a3182058c1f5073602c421092d28163043c0e880df017a0bccb3d806502c212240fa80b1029e5bbc5dc8c0b06ee0472058c10f03a2037c05e82f32cf6019433e8161073609b41c281e7262a53542af833d066e4e1c3279243094e123c2a38d21123e326461f80b11a3d0bce99781f5821e2ff20b0c10f17fa07d41cd814f06b2140c045410f8736074405e800101be02fc0b081f505e6053c1ac94cf07f2022c08785072cf60faa179c16103a2000406f80bf017a51649218a4925f60fe20b0c1d100021f9c007801f073609b405e8385096251642e3963702c24a2c271924327da12d411a8aa3118613a44ba82f31bda11ac1b38bc689c70e144a4926b262a157c1fc83fd066e28342e244b183a2000406f80bf24864fb454796be82c3000406f80bf017a0f9c0b08665097234e40dc96972349058600183fb234a327469c414f87364b4c13680bd070a0e6c0a78cf5066e0cf40e8842109620584666940326da499c46a945308ca138c5388b7889c7121460041618842003c00f826d03a20e1406f87e709120144473933502c2143459744b183a212c20a7c1d10a16533c0a784b18002138c1fc80df017e2a3a0a7c14f0a16012c1628337003e07441c28519199a566c25888e28a33003c13681d1070a1f9cb5d933512fe0d6c286d6ef26da1aa2285c39b25a506863c18793034113ee5dd837718310d661ac87e886cf2ed45d08bc517862efc5e0837f0ba21bcc1b3402b867200aa0fec05703f90de693787a706f10d3e1a78632875b13b41d643538daa0d4a271c00107f9133e371850a829353540a4406580ca22d2263c3af155105860b08c2c801f02f400744a1809e268224cc411173911d60278b228433078410c402980522362236cc2f26c1116e2aa8be28817007c338438b8ac21a32095c5bb02550d4e36f8960861f06c42ee424d8ab659920cbc4c7032e4f92106c09d049904c60df81c1038625ea089d28708da53ca007c59b03a6003c23a80de801f0004089800f041a4cbc5a99243239253849f4856304125bfc36b86d909ea22c40988d25018a1f34387914f205e102c52a9442841b044c70841e3841a4a5a0e5c0c52e1d044e089970f0931044e00794bb00021264acd94f304da03140e5838b01ba3334089830f265e116c553411383c6044c16c835311c50c3ea70855d0cfa171c8e4849904b609b412f80c10716072c00781d3061e037c28884f500020314052811721520b841ab430f8b8e53842ae91c9093209b406081cb001e5c9cb87873f03a6000406284bd022e4eec85482e1061e0c8c183911086e70dcc5b98b5106e22aaa24dd16b221e3ca40b98fa68933166cb09824d2e1a0004acd41cba592072c2cd85c70a064f5a248c001010d11b6009974288cf50a4832860d04be452a22dcd352152317222ac55d049216ba1f3c5950bcd0e460e8838500025474a5d84692b3649ac298839086ab1574a47434d831e3d02184c29b25ce096c40587c104ea027c17a850c83df0c6422141698c9240fa084c5e124b61b8404440f18e0e17ec910851c80433f9c0108f7b06123f0c9969445045e08b41118e551f5a3e1c078940305de11aa078c3091f8603c40848fe90aaa3bac1da87bb23d60d32010c021061204247f481ef02d239541aa8f871fce08a41fe854886ab20bc7c881091fd20c247e185551dd60d447dd402182123fa40108fcd0b1e0c247e180f10aaa122c7f340f1861221bc7e140219fce04247f483091f86155407883551caa20ac3df8823094e17c40108f871b8e48147c8435586123f0c0f783f106a903c6078830902123fa40f78fe707f21122078c3091f8607bc07843d185de54fa010c055006e1554ab282290ade1eec5899583004229ec3b585ef038a5b549f741558aa20552084ceeb1fce04240b48e5501aa0c247e180372aca1f1439a83e71f5a4a5c009867907a10f9e1848fc3021205a472a855101aa08c40aa43d1a8423e42084c3091f8607bc08480f181e20d52084cf7b1caa04247d6822b06123f0c8549442821339541868fe702123baa1e5cdc523fe038a184ceeb061239541e881ef04923fa47f383091caa05a47bd80490796088c7c3806101e2021a1e5cfe70be20c2472a81691ef6154ca8284550ec2149c32c430988b6))) (q (ReplayFast.packedGroup 6 0x4c024880b1f5e3e2c1da87c50e6a020c071428f851e3b840058e4929763da47db80d1001e5b347c5428f8016022472441ed9f6e002c72494bb1ed207b47ce822d166107b60058e4917fa0ae42ae936680173b840378fb7003e0b0c7b4855f059e3ebc2a880d519221eec3e2878d0e524a5c143931500223e743ed82a90462254cac181ed1efe002c7d891d50afa0b8c16885990a9617f414b828f1f250b462be8f5714910b3e161926b1ed10b0e01080d51f6e0b0c2ae822f0aa6079c018806f19460b3c7d8881b03fa17a41248fb2859f0a6c7db82cf1efe3f742f484e729c2119c35889011e7d0b3e2cd801f101615f441c809f0a964c1c5b042c39f6e08bc2a981e700de3ebc06a820b2b063dfc651805729863ec215cc2b9050e3da215ccfaf01b2003c7c580d111361f1439a80e31dc1083614d820c85570adc15582b91ec90a46520837513e50a1e003931484874d6c1fc41fb944a27bc0828a02826304c44c3899883c73e9414382be83bb15446484177919e3df2083d23d2bf5038603094e700024b2a065c701260102e600381fa81331834525407982ee3ee477481791fc1013e06283992711010643b8007852211a4020800703c60b4402792b723723d7c0b988c72311013e0278041000e2b92027c007256e078c16880d1009e0a44234804106a2001c16182a9061a01e404c81731eba1cec253848a81330b4423481e3000e0d44020829101a20b0c027807905521cec253830d0132122c7ae409981a202b439a87c5105501e601991871e8a05cc3f790cf105e104c598404f80f20b440278291019611a41548f4502e6041a03cc46900820d4407081e305a20b3c15483af00f246cc664813d0e764b0a03cc30d059e0b4423480cb000e0d4402082910aaa0ebc1cf803301c20774154836f08f20b540a78e171c320d248cc858f1c2a1eec3e291eb0ed61ca412190d5105e428c2b780550a6e08a4a7b82e70eb61c342f785eb0172180404c8079027204dc8f04349875e1d7420c90d51a320d241d783fd19710dbe2aa80e124da4b0c0b9813d1ea90a461688f3d05a2013c8ab804122e655943e2873503c645d423480330a1d07e6129905a8083078c065804105a23b62020c2d101963ae4020846906a2038400380cb05a20b3c1548e3f02e64adc75f81f91d1a15545658e671da6025420c8ec68083001c95b82d101960b0c2a1846906a203840f182cf05521cecb7c82911d7e01041db926d0f760dbcabb429185a2032c16796f90586150c234835101c2001c1548ebf1d9a01041db87bb0f7e1e343f18823052211641a484bf1d1a52441df8ec68833132c1df435185860b4403d408dac7a5d52027c04f23da001e0f1846905860b4403d8351006649ac39d800722ae461c8c48f4502e6519c86785f101aa3f7420c400785a211a40f1835124d61cec5ae87c50a921cd401980070119143e2f8924f0a6e143a003c2a905a211a40f182c306a249ac39d800716ba1f142a4873501960c341fe84a70a7e122e0298b5d0f7e208c3de88170f761e34019807b01c2122c7af45498e6a45cc7ae853f82e6435a1a8c2d101963b5c0f18eb908d20b0c00382a9061a49ac1fe84a71db2153c75f8b5d0f7e208c3de88170f761e340208d7b00f60384245400781960b44003835124d63afa1a8c351000e0b440cf918686a3067c16881e306a2001c29f8c0b22ae462434e85f12306140c58080bd0a4514feb1e87a32eaa067c58085f1231110664179096882b17c4b8890d6800f078c16886d308d201040658b5d0f8a1cd400391731d7202368ba85f10a6e424441790cb249e3cf2003c46905860b4403d80e100820aa41a881e30da6032c5ae87c50e6a1eec3e3926d08e62b2c0ee839f059e10542a48ed91c4646dc66491ab0a7e464402b8007283252dc386919f090610b404684cb097a168420c453f891a21d429f8791097a42ac35d866d24ce08a4624454986a2078c16886d308d22d743e28735082a11a416182d100f6038402082a916ba1efc41187bd102e1eec3c6926d08f2014c186848b8be2122c2d685270a56162c2c6869b0b060a4414786392b3a0dfca6b441586a2032c1688ed721ae3d72121c3490136090a1a8c0cb03c611a416182d10552067c20a83508a6f08a4589441580821cec20a8b5d0f761efc3c688230a9214dc0b9807b1ebe03842f885ad06de323c24545378e763cf45ae87c50e6a010406a91750be2493c7ee850fa19620bc8484415a2e605cc7ae4177882a05dc0b98f58882b3cec0ba916e86a30b441a88f44870b206441185ac86a30b44234817322ad0c3e187817702ea3ce2187ce0d22d9041e8c08f45020e3afa0fcc55506a107360e681868343070ca3f414fa2f6032423d91ac8197068429b8ced018a0e141cc80cb000200640a7830f27d9032e0d08537018a0e141cd839919da129c02381f90a62336403781e3061a0224040819b27120534065841510761de2065c0cb17a2303451089b10702143c05b8125038a4eba29bc0c5073614dc9f480888a6f146493583f48a33011c0318e010473000404041a1808e07e4298926b03c6079c0d08001018a0e14040819b00ba017c1cc81bb04724dc48974239818a0e641c281e703c6011c93581f90a620684000808100be01740dd8d4d0336077c13c8c1b225d06860448cd9179e) (q (ReplayFast.packedGroup 6 0x5cc7b640df8112066c13c93cd01bd038e0628001017a020c19e8007009e588c14d811d06ae0314027808301fa0a6c08e80bd00020cf4b11826d0032566c0619383066e500c06880070552080c350829d293a1d9c39980e2853705640624203818a020c07e826d066e500c00382a9009e1a8414e8a210202370207ec0c5010609b400080192b360e6c0619383066e500c66680bd01a20cf400382a9009e19dcb1188d52c62047414e84c706ae37042ac96610ece1ccc071860f01fa24ea071c29b01c63e3207ec39f020211cc07e8a191e9a434410182be86af3bfc7779032810719c4062808304da000400c959b0736030c9c1810710ee013c33b88d52c624cbcb0e811d290e002c1ab80f71a3211ac9bf4357890a265c1ab467789e65a4420d93ec8ce30614041429b9dba3b6c1118ee6810703141cd808907e20fcc06c8083279a324c13c410f8536043a336c29b0dd519a614d962c81e30a6c0784271853609c204ec29b0139199e14d86928cbb0a6c3a344c58536131232cc29b1185194e14d88bc8c970a6c4744649853625fa322c29b10a503be14d80ee8c730a6c49346338536267a315c29b10c1121e14d8486881f0a6c20746178536199a308c29b129d181614d8d5c8c070a6c7b8460185363ed22ffc29b1c3d17be14d91cc88db0a6c23645e785365aa21a9c29b06a5178614d8b7a87170a6c1c545df853620422eec29b26c10f3e14d83ce803b0a6c00e45a185361682273c29b09cd174614d92b48b970a6ca4f45c58536577a2dfc29b27f916de14d8bb08b5f0a6c32245a3853653722cec29b2931165614d918a8b1b0a6c9d4458b85364d122a2c29b0a89161614d931e8aff0a6c957457b85364a022b7c29b266915ae14d92208a9b0a6c6414549853616da2a1c29b122914fe14d93888a6f0a6c480450f853624fa267c29b10b912e614d8d3888c70a6c6b8440b8536297a1d5c29b1add0d7614d871c86b30a6c9c8430b85365a32152c29b2f090a3614d977c84d30a6c9a841bb85364792073c29b01cd05ae14d86e8819f0a6c0dd4083853602241f980d90336013c06283990106061c9c4804702d61b7c08880cf04be177c1b0828d0239033e14d816b02221b7c062839901064e2402391e5009e061c0cd808907e6036406781bb04d20bc41af8279023a1754146c29d112a28845dd8be101fe0dac14b42698536353404480c507320a341a0416b853603141cc8083033602246a6816b0f4209840dd82f5096a462a0b5c29b01120fcc06c80c507360e640419389008e013c0c393ed07e235340b5826904e6133caa1833b0dd215fc3459591081509a61ad84bb05360d0453e9361075618b4afa84f714c505ae14d80c50732020c9c480470736013c0cd808907e64fb46a68269037603bc0b58acd051b12e48c5416b853603641cd85fb06820be40b581810dd109a612e968282d70a6c53e874326c212140b593772a2905ae3a184850d5a18b2041c28d022203141cc81af036202240278851068209a437183f301b20e6c0cd93ed1a9a05ac25a830b08c60d64a6482a50a66020c2428c0e86b313a467494a9182e28846088c0f2c3a1fb4609426984d2097c1ac428d85360314044804f10a20e641cd8d4d03360fcc06c93ed02d617ec0d880ef10ee2eec9d9862682d70a6c0d884f524ce44bc0c08427109605ac2ce80ef06b9044613194a0809f0a6c02280c50732007c088829b018a0114000828d009d132e14d92d689170a6c98b41ef9316342c6678c9703de2992234c29b0ced119e16691da88b3541c003839c883311ec0104413855a0aec7cb42a185424b521efc11d07be26521eac2b300410ede36e922c871f18e41b791f70cb90dbe0df95d686b357443d2435181fe002a1a4c29b294a22f4619431582da022c16f82e78c5a008216fc16d05be29dc1c78a3685bf03fc0808c6c85b70a6c18a42d588f20082168c2b1241d0b0e16f800705b5020e00392e480173edc16180831da23da40058fb91dc20b3e1ea93492a09020e04182971f5e0b441f782cf1f61020e14b8faf00920b0c7b4808304464aec7bf42d19dc20b0c7b482971f5e020c0058fb91ad202147d8810b1efd0b3e1618f6900163ee4ab48ee085870d6414bc00b1f720b0c7db8ee103ba1efc41192131f1620bc0058fb91f6e3b840ee87bf1046484c7c587bd102e1f143b485f1052e392416180610aaa3da499692f90b5616b411682a904b6149c34c8f9d2462500c2c1852f0a760bbc328862b08d50b0e7db8ee100163ee42f88f7f0ade0b0c14b8e49200a089c7ce846910ed0b0e7bf800b1f723da415c8fb6852f0a5c7b4800b1f721554770882b0f8a1cd49278f8b105e3dfc7db800b1f72155441587bd102e1eec3b582971ed208a42b788a727de49fc7ce82e30ca2001c1a042b98be2518a14bc1e700de3b44996411980de1f6a041c083052e00040058fb91f6e3b442f88118852f020c0008e4901a2002c7dc926b1f5e155441587c50e6a3b849278f8b105e3dfc02a968704523eda0f6c5652a39020e05e800b1f7211247db400b80163924a5d8f69052e020c9968fae8107002c7248083000207b41f984212f56225a14bc00b1c92020c00094bb1ed23edc11682231f3a3dfc15c8061051f0124040408380163924a5d8f691dc200ec7db8553051e088c7bf8061010e) (ReplayFast.packedGroup 6 0x21520eec0d904ea1084ba897ab267e0d0c1f681a910f604aa05dc1d926d6036421093ed003e15740d9853b267e069c2fc85f704d20d8c1ef841d09be5eac25a97510b4602e406281dd2ab237dc05d41dd8932264459a811d09e23cda0d9c0d9084207642fb97ab07da16d42fc93ed2ea2157400f854b03ba1b740d9834324be0bbc92e41ddaea24fb454d40bb93d202ec278898c83b303640c9c4212cad05de000850c82ab1174526863b1521042e174920481fb48144559560810b3b7c0aa8f9f01fa391c0ec8fa901fa391c0428fab02aa3e7c02484f31f42042c7be806103da021a07ecfa902aa3e7c07e81771f5503f60c981551f3e0354018855d24d603f47b38fa3287a52142cc801f1f423df48ea857d0c8e1b3a0c9c1551f3e17a42f88fab01fa09247d140fd82aa3e7c9358f67045e154c06a806f07fe064c07e8f89001e1a944cd41559dbe3ea42a881dd1f560214723882b0f8a1cd41b3871901aa05541148f7d105e50847c443679ece07747d580851c8e3d8c7d441dd83ba17c47d441dd9dbe07747d4428f812615644aa41dd875e07743df882306ce02147d59213051e3e24030949b1f46028c389436789c6391a147cf9f1efa0ae47b38047285e00820f8c0471bc202020f6cfab03da391c0bb8ede83db3eac024800107de3e8495d8edf02ee391c7be810b03b307b47b34177888249ac7b34085a97605dc01081111f521b847c4806129763d9c2e285f9010a48c434186ab28be1bac1548edf29be51143af8f9f23e21b7a042c11103fe17142fc88a90dc23e240f094bb1ece098476f808503b20a3c2da8fd50cc251940f886ea810b52ec7b386e11f123b7c08885c5017a3ea40428f9f03ba2ff41b387c50ed21ba2147c1ff1152156c0ec885f0b4507c615494451f3d07662ad81e103e2166440087870b923bc40ec41f1817a01847d1979d03e20a3a2e2c5c51f5207fc38e88a927661524a3a471d8d6251d22e2c4e700c21c0c2e241f183e230343bf842f101a2c247d046e98ab2024c4aa8e47003e166402181f3055200842ad87870dd2098c38ac6eb09ce170c386c6b102d51bae2de854c8dd30184a509403246209343e443679dbe010c2ac83af084a1adc0f8876703e60aa42a641f18ab20d9a0bbc17703e11b86007819b10150a3e1478f9e8dbf10742798fa328a23e820f8c1f11f3e52ec9968f6683e358bca5d8f671f52154c0f894b11dbd07c61f78fa107e60004a5d8f671f52154c3b0881703e11b4e04580208da300f401b80431c51141e2838cf71d51141e72e95531c81119e233850713f11b3e20e855d0492229428746cd81aa155ca5892230ece002490b413fa4160fac2bc813e865b0cb467746c9803e585460187f68d8f049caf646bd8bee23c2198c01100360cc447b41898bb61becbaa81891df50d2634d83488d4b0fb43ed469da8be194a242c0010fb50d262ec87011b9a4dc413a8d8b0d860f5c2cc834920d23f5436e864306aa0fc4242469b817a373406c82751b161b0c1eb906906a91a4e25c85c88c0753eca4d457397ca451a113c2271ffd141e08081051469119e0808103159d083e2b9820e859b4bdc026860d08ce0b342838a4a83bf017402f86028293077c32c814883f7248c0fd468d803e40e2343c0351c95177e24985de8d074a249184679803e237a0cec253004a2392029c053033919de02991e08ce7014c9d5467180a61c82307c05329b1181602988988bc7014c40745cb80a61d5220cc0530ead069602981a485334e949e9878f2e8a10a20a7c62b06850326064917b029e10647eb40e3817a038c1d28c55190a0a644a34571a3361712016c0a7005914fe304850e89931c0433184b90cd6156c00f861b11be16ba263c2750bc60cfa242c5850449118617795b4888f03bc23544238d6e133ca8843e58d6e171a0a2c14525590e7e2ae843286530a9430292b3091e13340b54301896e1c0c33942f9807a494a15fc30105f2089214ec47102d10a6e3819630831724d40c5424b8c92073210fce99265a397203ed6c12bfe1182016c07d0059080e2a183e483fb228cacc41e58af60fea0b4cbad02d230020ecc16b0d12172a0b4c0c100025c320abc4b527d1037e62b80de81fb3e840fe8fa281c71b3481240dfabea108a063d2650041020e3f5895c80fb0614027808907e201f404187bb0f8e037c83f912929a65404216913103361c6a041c04f297601f404183af003e22bc648889b0d921964264847b018e3dda06fd4bb00fa02241f8819b01be5754a2240df9ff64114a69842d0e36297203ec08901c609e42f494bb009e020c01e8551076a1ef43ee881707e20ebc0cd807d01be10b4223407d80fa15b42c1865113e9038e04494bb009e020c01e8551076a1eec8f883f1075e4f340cd871b01be01f411682271fee10bc6e28a751fd60c74197832929e6328466d811b18d5037e38d824b044641d483b842f1819029e1f993f68107020c460402da98e00b40b440838106087c1168f0a81073bfc1138eec809f038c04483f301b20fc40cd80c501060cdc19e80070552013c1cd839901be029c13c93cd149d029e98085fb107617340ec8a21182e2f444d88bab014e15c206fcceb0336353406f8c93260217ec2ea8687280644bc0ab853f0b2a04740178483053a0ed4a2287bb03ca1f1c9128cf31df2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a103c0130036252c10342a78c5a4bdc2b092b717310a7e000924085335c142fd40878392021a138c64311ed091605c83fc833f26cc05e8c2482b3305405e89b0828b587436941098dea1bcc5fb40878de21d34825403f8032001c43b84b08033006406181d1096233340438109159a00fc92193ed02b22a0402785a101160474b0e8595164e002ca9c936d22a1042625880bd2c4601bc05e830d24860564253804f023a280459e8b3b037e1bcc8fc8b29066e2c9c4498b34810f12c40378019017a5a440848db31502588c04383372486013c5008b27167a2cd41228b3a810f12c400c925b0682187c9218159010d02763e0825b04ea038481e82f505ee0bbc1cd8399013a09c4656405f81f613a40ba829e80bb52ec42684490281001600283e900b9001602f81450aca00120afc0e110990516a8e805f0009045e5cc862c80bf1cbc02e400580ba0fbc1f98001009202046a6819b00c2017c00282e12d8e0514aaa4005909a15848ef811702be45644ff9167205e0014181892f0015057e208955f162218a208bccfb1b7e214413f405f80ba0004024808100c2017c1f783f329f2057c2b091df0946067c67d8116833f213431784110c1a00120afd24b0cea0b22002c119211245648b39169205e43ac0af87e50a520ab4172852b102a0014a3c415fa2b2459c9989168822f2814588828d1495017604480bd00ba01243c785332e82505c0cf811700920f0c02e8a10822f3334005961d05c20b0c01f8cd9018a0a9cb14962319a2459c043c04f2901017608b8049078613cc043801b00be01742f7808927f2057c14c8def0db2499a224c04f1099111ea058f391e3e3bd41168f31265a3bd2157c00b21b20aec157900a84af10643c48256847308e404343ff808e4af4030849081f3022c07c8666814b0294b8c43e18cd654421d5c6ab0e1907660c78e4f023902ee1f08177075607649b580bb01150fa62c380028177036402683551b1a0fa40ee886d01750fa63ea826f0732185a1f2c39b04fd0f860bb80d907da000a1d5c17725f603620bbc00102ee142a188d5f11112431a180d2590b7a09fc11ec501047a055c1809719191908f618883ab02ae382405e823d07c10c460ab83012e321adc483861f0621055e00086b502ae074c1f2852f0aba06e41fc43e58d6a055ca51850100020c04b8c86b722f214e41e383f9299e4adc1708758878f074c0dc43b1811602141d3c4672c190c062808bfd0d6e0c0433a83a7090a2152180cbfd096a0ec425d830087630e9c35b83b110aa2ff21d8c3a72592516435b80d1001e5c6425e80010a261f9c0dc928b07f2533c95b90a91a6a2edc88443a7a5920e9c48885b30b72007c357850f0dca191c35b8c0307620f1c17082d9299e403407593d507f10f1e00f85b30b721abc28786470bee300c35a94bb0fb653c493585e10bbe0fe21d8c08b010a04740b99114805b00b459843a78d6e3cba180d41b24b21adc86983010a02007c37c8675120e222c60184a70bce3414b7d81ee86d758740458084847b171c32185bf1115046608c8ea10e1e44ec1e3911d047a44f41b5907b05720ec21b5d13b047a44f42f883c7223a154408c8ea10e1e547480e889b07ca1efa11ecf27078e447408c8ea12976407444d87c50e6a1eec8f583e9074e09e412983ff0dc242ec021823d284651141b5910c87ff0f1c88e81191d4252ec80e852526590fa61d381191d4202241e3911d02323a84387951d203a44ec2f4946320f6511415485f900c2192c2fb801f198e0fd42be8efb0a8a44fa1e3c1191d421c3c1d881191d4201241d3913b0e1e3c9c1f4913d078e0fbc8939569257614921f4c1191d42012438780030f1d0f9641192052176530c6e38cb68763547480e43a7a2760464750870f01a2547480e8f27074e154c00790bb01260ec49d1911c87630e9c08c8ea10e1e0004a1a84210ac50e9e08c8ea1000202f489d844922790e5e018854f11410d9e56d808b00150d8e6d584e086a70bbc6ff432ba2ee31ba174c2a9088e42a213dcec7085e3b0a102c2bd004106ce1f6931b040a06cc34891ab07da01c2102c3ed091a0caa0d9c3ed040a1a441e083c300e24f4c35091bb0a5e00441f4848d05d206cc13d42e99dfa399482680d50be2342c05e89d484f709ec1678f4e84f73d343668eca836746a411785f104463934a558e7929862ecc74440e38552244a001c2e9003e000ca5d81b324f21c1c2fb81cf03aa03141a983f501c6018c9668cc70afa192c77d8a5304f5038e0d9927903aa038c13a43538366000cb7f97aa84f742a417084d1178d038e0d997ab00065bfc0d99279034e17dc38382e90006066c0d5826b29e64d4c0ea80c5003e166c7ea8d4d039e06a4bd594bb07ea2d9c13d80e3127a0e9c17090a908ae17d2071c59b09d21c1c29783b10a6e253433d88d706a620c4a258b99060e038a13dc945254906ce174889680070ba400183fb07fa490c0d997ab24f21c1c2fb8421035615ac13a85790bee000c00f87db04f636d40c6806d11b509ee77d9069068506ce92182e904f606cc1cb80df2e2906ce174924304f60d8c1748249248609ec36183670b8e5384b3d867d28ea06cc596908e86cf1bf435b851686c70ba412486c3003e125c3818fbd15d219bc29b859b211d0ba605e80011c1211fc1fe41ed87ca) (ReplayFast.packedGroup 6 0x30dc08e816517ee59cc6124165823a042461b8165178a0ddc1b34165a4b2042461b811d066e0cf45ec8c352cd63092084c47f178a04240b28de717ed05961c68a8104fd04266128c35023a0404257810917b20c841b787450f62068423c41098dfa30d423a847f178a04740df81651bda2fdc0849725090a0e5427687b118621d142274485ad1625420b2c68b2bc65784942816b02ca5a92227cc35095e047408086fd08ea11fc5e2868902d6187c22789b886df0c841b74475823a19343208bd9186a0494190847517ee06843d88745093e309223fc2a906ce0eac23ccbf708eb57d460a4469896a301a232c11d186e13c45fb86f1134e58645f3444f91062cea223c3f5005a0fe2219ccf119f1108e33e92550b8d0f864eb8d1d088a34420b3c1011441007600e8166853f5c64058c1d1007e0a7c05843dd875a1b2c1d442b5856a3a421e2c26124790cc6010807b056645ca14ac33105290ede35e975487570dc408e43a989561b1a1d2c5d90d190d262ab920486471b541db410f835e043a184c59b0611077e36e81de863b174426e41e183c20312152c0430d0d076e2b0865e8153076c054429d8dfe221a11ec7d50c2d014e2758052821b012408641df8dae1972053c6492af5020630884ca805b029c11e802d0002011404081df272e4ab2016c31d005a52ec062829d05c242a4593429d805a52ec18e80c5044e029c0008d4d047a0c7401694bb0bf217dc1f980c500de01842b8829d1082115415292ab1ffa0b8463642a58bf21ce49338f4121523b0214ec5f90bee0c8c22a85dc847b029c000831d04fd04ce2fc85f7054a11941d485dc814f04cc18e827504a600b413f80dd01b6566c1a4806129ca0384b808049014e2a9c2e3867d053a21d4bbf8195078a11a2053c31d04fe0d24a72804900c25c040708ccd04ea094c06294bb005a08f428885c72cf613d4953816908160b848e780a686930c7413f80db01ba003c13a8253018a00b43d986d9120e1474b7f823d005e171c33e84bd09ea4a3c0b496cf21890c7692c831d07e60782191c3a52d1208b4475431f8b6a16ec27a86972655089e2b98349045a089a053c3a52d1223ac67b8322805f077c949402d805a029c2ad940b2e6a022405e964302360baa016d40b063a00bc00084bb0312496439c802c831351d40c49510863b03140f0800101b1078601f80888313181c29f402f8312078401780a685d719f42e3967b28d907860c481110ab6502c0f085990b8602f4017808883c310941d5418982220784a0586b70cb2153408d80bd0bf216d404480d907ba131208dc6b70cfa139c211402f82220004070940b01b201840c7802f023a126c5988a21066a0c740f08bd1182e062434e402f8222502c2ad8425005e16643c38714805f03840c7940b00020364a9182d70c1a0aa40308239005e07842ad8549084a166440085c30ad217a408d831f07c2403ca2182eb02390f86282811c863f502c18f411b8552548ca05811b063f002c1f084468237063c154811b023a1414a2283568237063c08e849b0a0a53bc32883351fc60c7c517811b14350f8602f8d548313078435886ab0d06062484540a78d621adc053402d8d621adc01680a7a5a60222016c0a700020364a91802c8757007c2ad945f0b92194ca3b43a9899a123c287439f8cda0b0a1bcc28d10010d26a5f905c867311447e985f11fa10b26000850a8503047423f90591a8509ce92b837526d21e520f2c11d01160b220d6c4bb000504d6026866881c72ff425d8bfd0cea158423c87da814b4c6c0718135035a038c052855d003e04d4601945f0bee194c242413581c602942fc855d026a198c2648692826b029400f931b01c604d42ae91ef0092005400892fb1afa02e42fc85f703ca35e4139828083cb17dc2ae834906721724a2f859707d6079219cc2750bee15742d990690b5e06cc26341358aba47bc00a92fb1afa02e42fc85f7067a0b0c2c683390d3609d423a81350a72517c96f9322826b15748f78011070e0fac21940e3814a02f42ae813506f210cc05380e3263604d4935849081c7029405e813506f249ac2fc85f70aba0e7c05392fb01c60d545cc85a31b1a42a463589c304f6092606a928c81c715748f7801524d6029400f82490d161a1435580e305c22eea1cfc0a5017a04d41cf8379836635a43ed4135a63604d40d98002826b1574219926b014a17e42fb855d25f647bc008813511b612e42b585c907564fb48c94135a5f649ac052931b0bf2157425a81350b923624a2f83e10972193c76282c3050311ac5dd4135814a02f498d855d23de004c24c8d8d0bf200542fb84b50bba004497d80a724d6007c1d492c906860d0409a811d071a09bc1cc844f055216344be93c92d060b0c23a80cf05020d1c0a68379133a2e145c78a0b16ae02dc33843798d321ffcb7788cd06f2128224cc59906aa1c6c20b84f72f19124672b8b8f170e12d45058b8922ee49645b54485a6ce1f6a22ac4b5000509262fc85f70aba16cc6de848a83db07b498d40a5803e171c4a4824908aa029413a970f00024fda124c27904921b0c527447989e624e215bc5610b3d046608c847901090a5e15d82b7052d11fe27884ef1a79117631f8a0688931b449bc8e6100623bda208d2c912410fbe01f80c486070c1c00242f78ac2183433c42c985be)) (q (ReplayFast.packedGroup 6 0xb6c0f584b705ee398c1a182c528c2084453e42f782b605740e7818305b60bdc0f542db85920b6a0f5c27503d64a1c18b824f0a72589217bc1cf2aba12d424a82f7060b09d406080cd04fe4dac3cf42f7819e17bc3f382dba67e09fa152c54f23a616a2143c94b10150396072896884f70bbc1cc839b19f909366df82f7231d086e3848394842b0c9c54441ed85aa410a0eec32d18a50456446902280b30aec1568f9880471574a04802307da2cba011ce6d014a008c00e85071c7e108420e8ed31d863b1c45f8eb8804739b400e8ea91c7e00ec2ae96ad07da029420e8ed71d863b1c02c80951d02008c3ec8769100e0aa407588e08047029420e8ec70aba5ab41f6827b08423b4c0268dc5080a100c7468589097e130440588391d9a008c48192b326ba04520e0c24d143906de02287d5047106be38b82d51c2506a615281f2831b01cc598414f8b4a1b1200dc01b002608e2099c5572b7d044e19b839e81f3487c0f940d981b21c149338c0e81b3379c06c885115f9036651280d901fe214463040f5a75a31da06cc08b01b2289400580f5163a265c64240f5977e0d4408e40d9abea303a063c0c303a619a402294fc817700743ed4051ac160472013c0030976125a00ec051003a1194431802680a3007400f80c72cf601442ce82da80a30074232827f27da007406387030b8e036433281b70aba2ba423280bb01120a1c211841f0a0609fc19e808b04f21b0c02840d9803a119444b40c7818e0074a3a40c7803a119413f80bb165e119405d801d0b8e245c0a283372cf6022414380c70faa086cb118432818f007405d85c7122e4fb427a84650842051420f8089050e09e416186c301ee014606c83e0804f02ec5fe401d81762ff405d85bd26d60a1c00e8027018a1f3407a40278176300438385bd0b76009c92181d50bee0144016826f09ea1084143936b0b6a02ec06393c925ce54342db80d8818f1c1c2de85bb004e490c2fb8051005a13d4210828726d602ec23280c70bfe036407d808b067a0cdc4d78a1f023a302c6048bcf03822bda063d243005a0074143936b0b7616f405d80c7035e0d8435480f5adde2cba063c7070b7a16ec01392430bee014400e828726d616d405d801f018e022c194833d0c69031e2fb9243005a13d4210936b0b7a1c1c00f80d91262346407b81331b3a0c7c16180f501f1007605d8c0126d6009c063826f022607542da810f041a490c0168421017613d414385bb0b7a1c1c2fb814f003a1a3c68c948d01b1044e3ea808b1bda0852063c309018d04365f68c0b266e301206cc9a3165d031e2de936b004e13d438380bb018e13a418685a717f224f4944867b0725031e05d8c01143e04745f68c0b197609ca013d33f035606a49f685bb0b6a16f438380bb08ca007c2fb8027031a044c06c86472456031a06cc0d9004e17dc9f6827501764cfc0d58465031a044c1298707018a5eac143936b0b7616d42de801f06860cfc3289323089e19ac1c382a90d2a179c2b4876f173611bc4b38b8281b302ec99f81ab08ca4fb4013818d022617dc0d487072f5616ec2da85bd003e10743c78d952616004406383431b0e11741c340c78c8e18cc9cc40278bee5eac2dd85bd0e0e009c028c66b0b45009ebd587070bee053c18493ed018a0a1c9b585bd0176119406380271a0225b421283df1802014430984d72565014622a8a7f1a81009e06397ab0e0e17dc0a7933f034e16d405d80d9004e0144bc684690a8101468ea887506a5009e14393ed018a031c02880bb004e5e2c03683a4804f119405d8707018e17dcbd5814f0dba036423184711a4e16f49f6834d04ea4cfc0d484a7050e4dac2dd85b5003e0c3401384a5131629a44658cd281b31094063d7ab0e0e17dc0a793ed04ea4cfc0d480c5050e4dac2dd85bd0176119420e96ad0f1e242c00a802706860c142ee8363018e349c68d810c818f29fc06340278b7a04ac34783df2dfa0f1c013800a8177119406c8003097602e40f6846d01be108405d93ed03ba06248c9446d814a03620f6c4650006036425d9657084207b20a7c16b0af6085c137814e88d311b426b952086b752a4670835a88cb055c0e5c03f039609d20b4c0c902d11156aac8b2e85cf1a64173435186ee0d42227c4b7289d0f763618274878f11ac2fc85f704d2529a1cac3170bf503be1cc80ee83f707ec3694125824a19ca1b7c15104e503660ab80d886cf13d428b400d96ba1f1439a817309660034936417787be54c41834157800205dc1fc80bd02ae59ec0008455078d05de0bb842106cd05de05e85c702af05dc0ab8aa686cf4fb4164436186c250b446e424d996a08b41158e3a81d703ac9e541a18ab609342e14109821230520bdc6810d3d04266038367186e042461a891b10a25d4408e89a717ee13d40bd8c30821328ac0848c2b03422fdc38593ed24ce13a427a8c25023a30c408087ec8343042461581a114550d9e6038a2b021230ac6cc95f5186a2fdc0d0d177184905ee3788a2b037e0e543da87ab0f621fe40848c2b07ba3092084c10914550596190904e8213042460a84692e41042608e8109186e05945fb89a724ae1ed43a781a117b20c6461296732b5230d425384f1023a04040bd8c31182a13d4a2741a1834230d40848c37023a05945fb92570f5e20a44d38c2508ca35d41b341a18212) (q (ReplayFast.packedGroup 6 0x2342012cbed267e06f400e8025165e22e42788c00804b000c13a93cd003a08942128dc70bf217dc2de87cd0b6a16ec00f85e90b4e53c494b80110026122c0ca867b2672002c0ba802480cb0074013802d044a01b413a82610bf217dc5fe85bd0b821f3427480bd0b4e144c27a8c0101022cbc0358065038253c479a406d803a4962012c0251e6501ae4c489d113b627640e1933680cb1f3406b810c804f007492c8bfd0bf217dc2dd96ad24d6009c134893d000616f421085870b6a09d4095806526765444a608013002a4c8c22e974f10164bcc33d933f037a1f340ae4065a4d616f400e82e102c10096a54958d1e723c7c7188f31046200dc8aa40198db612f2001c019004a008c064945f000600741f883ed00ca0892012c01d00325e2c07982250aba5ab401280c90e820b8408b8b2d07c500960018019003a00b498a802507da0894064802328be01960368a48804b0064064801d2f1624641129741274a004400a933303050066001802d00ca17640648003017a007c00e85f9018615f403693132462475448586a329865684012849305460de42dd831d00d600640bb9359222901ae989857d003a17e48ea82a30abe16ec00f890b06f20324036923129861a8c28a96fd00d62cc2061c5f9003a0894052841d018501962fc801d00060fb411283d70bb2007c35183dd00ca0de401180c90b3217242af8003003a0fb411294c323aa396c3518b31207a01ac16c82932dfa00641ef406b803a16642e4855f207a0c1c511806b06b6073c93b40c98006007c00e85b90b7a1bec2d981b301921764079822500da221424540f3805a000a064c0030b7a06cc00e80c9005a0892064c0030b724b04442850e8007000c0ad40c3af3a06ac1ce83dc804717e42fb80230b6a16f42dd801f003a111c06180c903ee151408886a30afa01b410c91d50a96019417e83230c2604fcbce8a2316e2107c8e180f31d8104460118447003a08941f880028187008c22385f90bee16ec05e801d018608941f8951d022209a41468b6705b9044605e85bb0b6a008c061801d044a007c22383f11faa54742de951116ce0b82061c023088e17e42fb85b50b76007c00e857d043247542a582fd0c120b64a8782c28047000c2108157012e4e5c0ab80970222055c0d68097003a0fcc93580a507760624b6387750045025e04b80df0149025e0c985c6804f025c06f931b004e044404bc18307d2030c0c1801d012e0b7406087db004702f41aa83ed1b1a029400e84210bf2008c45c81c1034a03549c641a59396271427892671309008e4c9802304922d320c1c0c3003a025c16e8161814a007492c870724ce0c1c181903d165d056e05e801d1541030e00e809705ba03045dc8027812e055c0134097803a056c04b80c302b6007416b81ad01be18f20aec01d02ba284c0428c0116060404539415d803a169c2008b69117227ac27584f115e1030e061815b803a0b5c2fb85f9051a524c088c5bd0149030e00e82d72636037c18940c1803a03b406182a901820c4c078d2c9011503b615782ab010a0af415990088187007c154801d0bee17e4060828d0186300ca4940c38bf217dc06140c9803a300c2a68fec81870aa41c540c1803a470a04bc2d7062501860308097018208bc07640c181863afa030c0c1009e03243ae80ed25da044403088db01e215f491b91d5077a06bc5668bc70b02056c633800102ba05ac2668d4d0815057600083e482b71a8c06240f1809e0fd40f040eda3620b548c340c183fe03047b582d50182088c0ff80ed03fe089a076d1b1009e10ca061c2d51d9d03068128097009e39b411481ff0865025e0f690548067323413893588057030c6818ccf1442071c05e8d0b260a1eb43c180ed018230f412c81ff269e06d405987b1106e1e5c3fc87b506fa24b406880f11a0e049c0d2809702b62d4c2538c0f120a31740158c9703de0c646fd93b126422e7c019871082b7333c05e8d0b0dee288468695a528665daa078cccf1442071c05e8d0b260a03b40d881d30f5e20a45408d0d181e056c28e8aa70daa343c27280f082b728840e380bd1a164c143d7882909d2254408e816109f2343c078d2711a1103b605e8d0b2e1a03140768d07150256948e040edae1a01bc6678a21038e02f468593050f621d1448e8d0d16a6129c9fd93188187074c6678a21018610fca7e878101da1b640378111251e147c64b84a71bf503b606294fc81cf14f4005406b860e05745114067981e2884080811c80973c041178f5a805324247f240258426176c21a828b019615c42ad82fc803355740e780250e160064073925927da245c981970d003a060c2f7854300d6125417a8d6b04f23c245274019836a06c401281cf0e161164aae925900ce00640769535294606e4125804b25c20d042bc802880cf009448b806704f203345274067a4b20074385806701e25e94aa585fa81e312d46b54025aaba09d4129802501e20fb468b815b018223e4130827f068a08920adc1cf02b6033c2a181eb06ba03c41f693f104ea4b24aae82db0592140c28884f904fe35cc15f801d0ad605ac112926129863e0c17d835a81e3073c0ad854303d64fc4aae820303be162c29794fd04fe4dac07841eb82b609d41298025039e557425a84b7092a033c47c83450609056e13a8253004a073c0ad818302ba) (ReplayFast.packedGroup 6 0x40c423b813d13f900de01b8c15007a116c2c785911d5e3a14bd285b0806f00acab28e0b0f761f143e387692432400ca619029296e10b42d89040806b00ac01a95651c161f143b492192006530c1d7802b2aca1f143b4921920521eec3e394b7085a382c4259002806b00f41d7842708b616446e38e84805700dc8198035000a454c99694450056444442680e1052d00ae01a800522a600dc819932d0056013c0238b6703c1011e0238035000a454c01b9033288a0aa40158627112245cc6a694c8808f00d40029153006e40cca228055008e04740058105181d015601b8035000a454c819802b288a0aa497a4047806e00d40029153008e40cc9969445052e44440278140808f00d40029153006e40cc0158047085651141548486808f00dc00e8035000a454c819812b265900d60158035008e45c404b9153006e007481e91111d6a40cc79c828f218e510c0908296808f00dc02396ef006e169c09140479d6a011c01b90330d9a3ce2023c047006a00dc75a802b207a01540058f3901aa017c8b68057218e07e413c40578056096c13e827b0c4e0bcc3cc40558b4e0152023c03720663ad48a98047218e0a3c79c4055806e043c8194047806e454c03b96ef006a00ac8f94035800645c401b8055006a163c8af8dc72dde048a01ac00322e2015401b80470bd240cc75a80351c36283cb77809d0c4d0156023800322e217a401b90331d6a00d486385911766386c0878626808f000c8b885e91d6a00dc819804722be3ce409196ef1b8e431c92793570691011e01b9033000645c42ab85e91d6a163c9048e1b103e40f4b778111246e431c1fb915a806f49ac01b917129763ad42af800322a6017488894f1262a1f6c0058f39055204ec06a807522e611ec8b681490602590c08d4037a2a60174888802b0b4e155401b80471e7201542f4904919221efc4119205218e07c4065826f00c90156015827f00ba496201bd15300ba444401b90c7105e3ad42aa908d1e0e0bfc79c40378aaa3ad441587c50e6a026a019c003012d00ae79c802b000a3ad40199033012a45c43668037218e00cc819802b012a45c42ab80051d6a03446f4903d2dde0884a61825b22b6015c02a800b00de25bc97c8e7d011e02443b38137027210643998789015a09540808bac80df0aa4313827b29790156819802b000a043a01bc033206600ac04a91710aae001475a803101a2024cad685912972416c4b7903d2dde0d1c12982a9247a3dbc8ad90ed0742015c0f14033a4d600ae019802b1d6a00041f7911124b24fea015c0330056055c5fe402ba2a600dc037803301a245c492987c50e6a0154819940d211a01dc81e94470056431c04dd24f1e7100aea61825b07f200fc19f83d1005501de996903280ab454c79c803724a61f1439a855500de034492790c7105e423406095a28067454c068809b211a00cc75a8055284e40cc03b91712d0e0306783911100bb53548b940338136454c0688f390066003ca5d805d218e5b74819403380020fbc04d8033109a048a019c00122e2454c79c803d07de444404d908d008e146400d915b24a61eec3e394d3085a0e440194077a11a015401b806f01a200740ab91111e0e568c03b85210e461ca48b9876b0f8a49149de83b3001612241728467059643b204dc0d10182457c09f815b01363ad41ff801b1e72109c819880b0796431a04dc0c122be04fc0ad9153017a01bc3a99171003a003c86385930136054c819855f03ee1f6c212927d023645ca0adc42d085e5e2c8ad413f8182055c3a9917081830304000813f1d6903068a980bd003e3ce40609171003a003c2cc841f2222431c8b6815b1d6a0a3c819855f262a170cb8c818b26b1056e00e911129760384819800b052e558a060d1530b4e03042158eb501c2036c06e83ff07de002c8199111052e45cc6e0863908e6458209fd153006e01bc0ab83f922e2494c3e287351e72493ca6190c6818301bc06091531d6a00dc92987c50e6a1eec3b587c701a2456c02b9687027e3ad484696ef1e0e5404888915f000e00fc19f8f3905c6493c10790c704a6299a09fceb522a600dc92987c50e6a169c79c8427249e371c86340c1af16454c75a803724a61ef43ee80d10509025600e8005207a40cc75a80312222000c052841d22be025404b80d5001e431c18885931f4a0aec06083470016536c8b9412b83ce057a091cf39206645c409180050d9a3ad2091d033265a454a090c003001e025c8a98f3902421b84a2180450006003c04b859b2222007c15482ad21da45cca4a87710ab60bac6a992c922c50486001800f012e454c75a820b28864234154828682230bbc3e0410f9d6a5bbc8b8810f1d6a00d48b8915324a61f1439a9447011605b486b8f38821f043c91e94c304a6431c82d8f38821f0014026810f07f64cec8b9410f800a40f41419172821b000c46940f38e0201b206bc003076d0326001816281871c1c92c806c811b1c1c0018c9280db02f40018d7280d7000c046406596e220c40cd8294804f000c3b64025821e094406740238706095a001c0f3004a008c00180a507f100960ad802717fa129c00e802d0b82019492c85bd181616f40018275279a4cfc0de801d044a10946e387cd03fe02f40128afb113e2bac4c489f9153e148c05b86f1065e38ac35c8e991d064bf42a881210246)))) (q (q (ReplayFast.packedGroup 6 0x53f4b8680bf00ea001c05c81f715060fe203ac04b00bb18b40a2404580ba0114017405d868a00ba02cc5031cdd011e0e5802e808b001c022404398a60c940ee403792ba0ec201ad0e500b2045200bca210ac200ec95b92f7022e158401d8629006a18b401b935d28ee50ec60784e923be005c00994090366129c97b83af061a12247a88aff094a24ac0e78511082e061c2d1843d029a173402181c5008e35246a58cbd1a621bb40bd9063016e337c302887f1949011e0e28127008e32fc6608cc30346014a023c37f008e34cc6a780b70c6e354483186ed0ced011e2288847087211f2021c9e713ca277c4e789e10dda23f201bc561007654ec60784e914de129c97b83af023a142425a8a21020206fc24087f30e920a9c186805d1a46002c4218d4a806b00ec01b811d0ac250ec6078035256e502497b81d900f2059c005804305024fcc9f6973a80873f7c77284411ee900ee33580e2806f4bdc0c740358006103a016c0010111003e0078e5f24d6003c72f802d29aa3ae2016c00f1cbe00b49ba8eb8805b3a5c0078e5f005a491475c402d806a3adc755802b0a9e002c3e78b5d0f761efc718804723d6208c07e8e8510da39d4783802c806b007474b8047003a000c845400f807600d401581e71c6200140218e31007600d400780371d6d010eb778dc729863d5c75783651d5900de167802a801f003c01940358076079c00f8eab006a3adc00e80030b3640f474b9443055a0a5c75c8e910ee2156ca4a860d034236b40ce8bea806b3aac01582b91cea17c42d381e71c6200d401b403b80563a1401d8eab008601d475b85f100ef164422d407583ce007481e932c80773a1401581e700763adc00e8033207a0344b668e3080773a1401581e70be2164403b8075207a00ac03e8ead007638c203ec07d005501d601585530be216ac413876900e901f603e8e3080ef00ac2a985910b56208440b81e72dde0f3473a403b81260e842b68082804b096c10b827d066e0e641cd82670aee0092002c03b0aa6079c0028077059e11042f8903d2dde01f41fd8ead0ada180c757808f0b223a1412d934b068e02440f9875f0ec61d843c68823102e16b42c186990ca23ae40028561056e50ec74880e51d6102460028eb905060adc15a800a811f110416781e72dde01f4756856d074217c401d855303ae481c507881f10420aa43ad88170bfa160c32882431d71020e2f884410076154c2c89213176602a440f82a923d6090493d8253068e0a247b78e9080fb48f4a6182530f363a1203bc0770076001475b822f01aa01d4439876700121ccc055407782ae00ca03ac553243252c4718407180061e12032d25900ca01be06f8bfc80cb01ac00f800300ca19ac0fe40658df6000c03287850d7e1404510406580ca02f4038806f137501c600197552d7213a41cc80d7017a17a403789a9033e040c17695fd136e1fb44da406f80e6000cbaa83990df6324c06b826f017a037c96482ed248657f4045961d00fa013c72694e3181d019606f8b3080c7000cbaa405f907a196a02ec4ab23f9015e278960280ab17c4752404b805e011602b838100025aec3f380a7023a015400e830d0096074cb868045086202cc25380b1007e379c3dc882d0ffe5bbc2b3816f02e201745128155144202f408485ed0be64cbc46a8a29145e58e4513405d8702049202bc0012d761f9c053811d017a042402a801d061a012c50c8b29037e20b43ff96ef0be217cc2b3850b008a00fc6f387b9094e2f6ca2a8bd680ab000419b850a809700bc00087e70a16074413683370add01260258e3c808f0c3401740458002074c9218430805f496400cc50b000300041f78018805b17c45894019830a006414d81d310ca0004017802d074e020c042402d81b600640e995dd10ca0004017802d2e6a333400d932f2c1e2cb4381804700920114321978f28ca21640c080110711011602285948093006c935951d0a3214c4bbf8894808f2cb438186e3120e3f6ca32861d0c4a109ca2e954c808b0b5c30a84cf05c100660228049030a00642b1802d0855006600080190a0606dc0234019a6b2015492188d512320062022c185008a0124000842b0a06031c02b935900aa13641369243020e1e7425e40578002011a022c049017a00b470492432cf6011202ac8bb121a20fa022c275279a018c11c80450d86094c83e80012e6a02f401685c70cfa22c440081688093318c136805501ba012411c81bb01b60004a8d80570412161c5fe92670a061b64214814f09b5015e3e6800480ab0004853404780a20212018c0050062011c05d9034808f011c81680570056015402e807080ab40c402b903711da015202ec5f1008e015c01880051cbe106c77a8d6320560e5c6e98ff11b0240a2023c057008e0194005404780ae40dc537933b002a344c29a80fb006240bc0028e5f09d2011a02bcef5005600c40028e5f07f6358c2f883971fe211343f08735249e530c80140319dea01740189035000610842ae809700ae055cb56403180ba00c4005806f2056106c02f903080df00ac0028e5f072e3fc42f88d631ba640a41f6978b085a112a018c03120520fb403240318056001472f85f10a9e358c018881b207a0a0c81b406591da40da02ec005014a397c6b1802b206a17c40ac4057a0620156005805f1de9011e665818f0016) (q (ReplayFast.packedGroup 6 0xcf427d81e481b7035c51080c3019201940048315066e306460b8bd10dda059203fc4fd001d01de2c6811280ab048413540438b22116c5d996f280535bbc01490fa807b003c117802a80730a3418d403387a6493a00bc04318a6085452c400d801e005c751800d1d3200cc7538039010a01347178ea50a9e17c473888270ed23aa44978e8f05a2491472e4039801e005c07d8e2f031e159a00bc00d1d3200cc7538ea90ac238bc752854f0be2005c0428039001e49ac0b9810b00fe3a0c74e80a30b4a106c20b80e3023a13fc08b4017801e003474c8ea90ac201341e48e9d059a3a3c71780331d4e49ac72e82b10cad003600680171d4d00361d7803d001a4914754403d843e015472b400d875e01dc0428e990aaa3aa4717803d001e4dd4154800c80ef39740428e99007a015472b8d2c807b03ec7178e99007a1554239847b02323aa474f8ea30c160ed43dd87c723e201dc241848d1d36489402a8e7280ef117ca0784bf080e3a7202ac0551c5e3a6403b8e5d007a155406d85ad0b561a642938ea91d4a53bca2286512899036e74c88250f86226a03bce99007a20bc03b8e8281a312bc3798581066a01cc0a5404b80ca018c9648c0f0096329c6548ddd088a32946508369192d012e08e8c17021204042c084af009502d61179094814f1bb431b83a9008e0e8cbbc87f50bd62b9a04ec0c7189e000c628936b01be022c52d8c5b01ce0b9c7a584bb00e2069c08680c5163e09341af4097813a01ae052806b013612bc080816d015a029c19b80f9012e019408485810095029e05680a500d6026c2578101037e05b404580a705ce02a403281090de621c42c0962701ba3f6425a807c80d702940b6833d0116029c1a880a900c7008c03186c90229018e00e80630df20cf408740638046018c0d687f7097654da031c02300624674337802300621b04280963d00c6031c25b8023006246746bf802d00d64b2404580d901c25be2035c02301a2037c2ae83c303664674360963d002629b4035843b01f9008e05a80230a360f6c05a40d181be0f0205dc2df023902d605d80c68047008c31192c90a020792011c0230c3618840ce86790181008e356857f24b21ab437c816b0c8203c431080db0c465e3c30d82a10b4a213cb5a80b50046133c2bf80d125920dac62381072b8e285a083ca3318b2296c2558fce81e34b24280973a816b188c0784023a5920eac31086ad0df205ac06d86412f1e034430d862325921864150823b0b4a091c427811d174e0b0404e8107179a2fcc5fa80b5025205442e58023100a1272068c0d900231be400840bb8c36188433c806280bf0e349ac40598b4e1352029c0030bf5012e190838e80930cbc37340478dda014a01dcbc7016602ec20480b0802f496400b40318006007408a40178006031a008c06d018d0026510818d00890016019856125ee06cc00b9409256e477c34c91bb002200147e2800900623bfc79c8e3b1dce048c607811d057a0404187804b12ca1acc3568f131e16096c3414031a5ee00cc0d9856128124adc002800923be00448dd80170d3217c4018800f1c6a389c7148529057a07043ff81330cd6556c2c8858f1c5a38dc12d953e806317c434c803100761ffc08486fb26020a6201dcef90be20e143f240318be21a64117921926920a92004cfc523763c047748f471eb638f479d8049057a51c4a8940058ac2502401992f700620014007803b1ca500160238031256e29bc0d9803325ee0354095822f000a154c91188f5001225c47e34047806200cc97b802b1fca00ee0b9812480634adc2b09409094e4bdc1d7803b181e00c40158123023a0d5c0b98179259e1b3424080d504561fc402f808e8063005c34c92b7006617c409880d50882016401880652eaa011c068841506e201e2098c5f10a9e00ec00b8699256e1584a0492f7001e048c2d6811d104e05cc3b48e4129be0b4415493c51c8904ae01992f7006208dc092c11d02474b2400b41218c561612012c2b11f290006000802480670004019411b80025ca208ac001211504460008a4e821f00046b94107800204c207ec001152503e6000888081cb000411e40e180025e0200fc01f126503760008a7e81b7007c47d40d7800225f2068c01f11e5032e00f8190818f000413f40c1800209e205fc001138902f600089ca817700044df40b780022702059c001138d02c60008978815b00044c840ab800226ca054c0011379029e00089a8814b00044bb409d800226b204dc0011375025e00089aa812b00044d7409380022752048c0011399023e00089e4811300044ef4083800226da03ec001136901e600089c280eb00044c240598002278a023c00113a5011600089b0807f00044f3402f8002272200cc9e1000300640008059007e00bc022403fa946011a017c00129fa00bc01f8c0f294600649f684f90f72288496480bd182e30340848c19182630442e786ef00a5012e07c930e8053003c015822f0061006600c932f00ea4adc00081d3005e007405e8431007e0a7c3dc804b2946022c084811d2c3a00a460b85f3181e28845dd94ad182101d603a80191c120004b8680bf29fa29242ba88c50dfa17fcb87923d00f24cbc60781d308620a7c2a384590096022a03ccaa71c121bf435680750a6e292203ac00107f2011a00cc02f0002006401f94a32486) (ReplayFast.packedGroup 6 0x872008c04b001219440088c75009231bc04e924327da129c5108c0f062a029c08e84f918e1004600b804300224eb402580090082014c51f829113e628f46c28a4080a745dc56b8c8906de321a020c04303920e3400893ad009600243798651190a014c1998a3b18fe2b54640804120e1005e00893ad009602749218917094e022c00b8a2518fe37745a740178012194400b805719162b6408082e680af002402b8c891bba2d4202bc65105ce04040538ad6802f00243288a412c3a0b9a008c04b0012111463e8c6b18f20044274850309ea2b4c63d8c770cfe0544228819714710046025844518f219449f6809d1472005c02184ad22ee049c00884428097002422286510096317c63e8c6b0f7212d404e972115a631dcb398a38809700241b48c5d18164eb4632804b013a245c04583a705cd012e0048c0b071a010c229804b159d014e22284a72e4203d402b8053159e2b4c4f9836920a1015e6328c7b147e0da42568c8680a70dd4025c4ef010d01260238bc700861bdc1c68445001231d462e8c6b023a115c1b4925718de1ec43d788371052303c31b86a7095217c432a404780860e34222800900b65d442748047144231d4635811d01c60da492b8c6f0f621ed409387450e9e019c607817f0956012a023c0430012011c0248a3b15aa3214640817d01a6015a024c04700b6010c0e4844500120124520829113e628e451f930506d219fc3da8a3d0f560eb2024c04700b65d4427480430dee0e34222800900a631f456e8c8b06d204040a8909900920dcc8be4053808e010c029405b8086002451a8c5d159e302c0238c6106de3192021c0431a2e246c62e40438dee0df42228bc70086017cb90805b094e12d42f885ed00ca18dc2048009148228e49d6860f0cfe28fa032cbc7147a34dcb58405f944231ac60783690655016e5e386f700125c8425384b500b6290451c8a3b147a4eb431b8b49147d016e5e386f71a6e5b4c3d788292ef600246448c7918fe4eb4bbc8c8680872f1c37b8009146a3174021805f18165b4cb9093ad0f5e3194414805b0be25de4630405b894e5ac45e34057888a014c56a8c61190231dc02d8369024e31fa029c44500a60dbc5698acf06d22b5c09384ab1be62a62029cad918ca31ec92b8375020209cc1b487b10f6a066464387450e9e12ac02b804b81aa050a023d3ad09ea5d4462f4021a4b24fb419e8009008e140c04588512486521c010404790a22ff2022c8ef003d004663b80ff161d002606f802700120754008804b00124b24045811d05be07543ac83450109002602580450976303c51080091776305c01b88711661011602592c90116047406b86fd0a3a014c51084f7181e00c402284b7006e34340238092808b303c08e8c5d1a12341c0228437061603dc65c81b1253d01166078037008a342419c8d0680b30194016404b8062037c02c80230036012c60740598d76037c02c84e900da1a2c037801b248637b43dc84a70465012e964811d144237b40258037144204043798c4d012203445ab404b811e012c59e406d846a006a035c77b05f10196013804f8006013c1f88037003e02b49e695a680b34fb400d40538a0202ea023c0d116e9011608e8c0f020a3172001d2590035000600180008087000c08d403780060422019c003022100a60019622804f490c00d401f8006030200dc003018d0066158807a8007000c37d806500d9000e00f80c9004e04bc00c80c9004e000c00d870900a617540468894804f006406480c30e12014c2ea808d000600a401380b9000e07d48ee4029803e032406183990e12014c2ea826f00e2000c10d966f041a027c1af82f10f724a62013c0c90186000c02380450bd200a4013844900660aa419e8337290220b402188cc80670164014c0c9018600a4a43924280530324061801f008a000c08e8037008e17a4154833d066e0b4ca4091bb0ffe20b4466802901aa2ecc2b38e40804f0324061826f0032007c1cc808d008a0eec07280470e1201c402c833d066e0b0ca4080270ffe159c0194059808a0512023c0c901861c241378071008a09ecada8941066e0172022d36b0031010606a817c807f33e44648432804f40f423096ee803f032401680190e0e014c2ea802700e2007c9b580df27da13d408e80dd001e301450f8c0b1802302435487512cd659345dc8293179d00de03580aa803f00fc00f80370cd6010201bc01926d6496401b404180324dac0458021874e0082019c0030bd21ffc41688cd00b200cc4598e40803f1c1c02985d50bae007caf9806c80330064253803f80062bca00cc0c3061a288406d811d011a073c9648019008e0324137840d007e051c3a28c17175630646068c1300820e0c2e9867f0bc62ff431b95fd182100fe02380db023a4b2451080fb181e040c5dd803f0083570c60b403f8186032406d811d039a05341378ce9008e00fc00c808d14420cdc0208c17008a2eac6068bd117c207141a5404781b604740e78f4b17f900fe06d811d039e00fc7a58b74807f036c08e8a21167a2dd49648b91039e1c1caab95fd181e014c5c58b890b9a011a00cd2c9039e1c1c51080e11e96555cafe8c0f00a6173400c8073167a2e445c580471711006601f808f0032011c0444041801e500c020804f2e55038e031845681b7038c07980da81c7036c0b680c300ca))) (q (ReplayFast.packedGroup 6 0xe6c006841100ce1584065806f113a093c009853b051a007c00093cb009a04b407483fb008a016a000c2a900de0004032401f84c6007a009c62f00c618c2006c01507320aa400c846b009a0d641e283fa8017004ca6a801300ca02e400d80070552002c019800d0022008c19d80d92452151a011c007055200ea009c00b000e00340094015807e0192009c2a9009600fc0fd400b848a002a008c33100220f5403d4011a92e003a005c00b2a06001a005c00d000e0aa4005806300ca000401f809907f9002e006800705520194017803e80030004b7786271d760acc005400d800e0aa400680110066144c00d8019004611ac19880b9238e0bd419d84c300ca0aa413080cf23ba00dc08e8013002a160414e8a2d06a230e200bc0170985008e335802e8023001c154808b048a001c00d801105520064020400d80aa003200cc27b04c2098c02b401186764df2006c51b0035001e0088027005a006c19e8007000a0154013400b9c8208a47b04005800200a406e8e68800300c400080590fb600dc00282a90002008c0f38033008617c401a400580ca0044000805903ce395c00f886d04a60032000c065003200041548033004900060088019003e094c0058023000a00040084005807200141614039802e4f4a00cc01b004200e400f800b00b2079c01e882d006e155c023802500320ac497b8048808f00e4023805903ce00e4416801b007a0e641c6801f04a6002c3ff92f9249a1d9446687a900a24bdc02e856702e64ba41bd80a10d3251da028c06d007300dc00f826300360e6c005803d00720aa40f4801905620e2c024cc170b02014a01cc01f04c6006c1cd825300220cdc8ea80010022012400480388093002c011805900be0b0a023d44500e1002e011805903ce007c129800b0fb6011c01982a900ca395c12d800c808700440198048804b008c021822f2725002e00f825300ca01440058001855201649bc81e719d607cca22875f00e247ac000802480170194028801b0042004401e82b103d2007c02c800b0066014c1fe802880a701649bc802321e23a4c78d9101076a08843df906d015e096c857405180ca006c1cd8399003e014402982d300da0984933813480a7006c1cd8065003e014419e833700c20ee401e80230586014c13180090b45014e154801f04a601640f3882d0ffe01749268567119a4b240294061806e00a404a8c0901ba287c5e786f3038a58a4af44051807a0e6c1cc801100d600641dd83b900c2018c318828d04ca098c1ac805080c3004401e801907364d6c316828d2592098c0458050801b01640f381c100d20184006400b8046002c9c98f63008501ae0358023045e00f49c988ed003101ae011805903ce01fc476804280bf0fec9e940498046017a021c02300b2003c15e82b11c89006600c80238092183402180228093010c02480eb00860044102803d00c9014601e82bd00b9008e0248a4b00464d6a021c05903ce007c00d8003058a0b1c19e839907360194036826304c2010c9749243002e037401480511ca101a602c822d04563a2c9268ed480c301640f381c1045e451492690be8093007c02c800300c2006c1cc839b00ca00f403480490ee20d3c1318e428093004415e820500920172034c0610022019401e82bd0006006c1cc801d003e094c02c81e705de01cc416807100ba00fc46694db0b221ffc1a3806b047d00f602c803c80bb01640f3805c80c3079c001801d19d60c3400f825300b20aa416382c503521d7c8f5801b07320e6c032806d0002098413180251b82268c0408060804b0164034822f004901ce12e864480e301c411080b480e3016472c405d80ba08bc39b406faab6018ca60406d80b2390a034ce331d7a5584743406783b6008c695400b83ce002a02fc1e708265882012d18500be3d0a005c00b057a09da005c0250015019600d8b2f003e005c921405d9eee3e141108e50806700cc02ac017003d00ce00d93ed0a5a022a00bc037097612d40328055006612ec25a84a7002e0c340014017806e002400d93ed111e13a402e8069002e111460f4017806e1bcc2c080670c6e37744928a2f1452005c4194067806e111460e405580664f3436183ed097612d402780090036019c48b811f00aa4962034c037166e2cf459f8b39014e280202ec037015201b4052405580ba0aa408e838d006e025c003833723aa520441687ff0be2035466240338976002400d81d527da00cc06693cd07b2179436183d700aa033c001806911de3c2403784f900b90156385831d09a61b741df805524b101be25d84b501460f9c943860105264032036c07d0136029c0414067806e01965128c27184202ac6ee8b3480bf4934866405b8a860faa02bc39b01dd014e12f80388097002425d862c80930984521404785ae03b4008404385d201dc0084041805e11aa01dc00900b900be004862c80570ddc0154011802200da00bc451002d00b6027802c802300bc0088bc70042011c04e402f817e00445e3802f00c602f2017c011178e02dc01d802f0e0612ec1b38078807702dc0088bc70042345c04e80b106de01d2008c0490022010c0598009017a194402084a7017e02c4053802f09ea4fb401d40418082012600880788087004403c8011008212d405b40418022002405e80bf2e42490c03a809d2ce602c200bc7f51006) (q (ReplayFast.packedGroup 2 0x302c003811d005200aa002c01b00420014000c00b0002013c921400b818a000600694d50026002c00382a9000200cc00d800d07323d44674806500220f3c29981f68027000400680b9002d003600382a90002006c005800d04020052006c2a900660064100846a800309141fe801b0016001c1548399040e) (ReplayFast.packedGroup 1 0x1801d00020784004800b0002001400d80070552302ca8380dd19d2003c1b68bde8017002400d80210002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37265 : (runProg 6 (evenMask 217) (s37265,get4 s37265 0) p37265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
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
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h38 h40 h58 h70 h76 h84 h86 h88 h94 h104 h106 h112 h116
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s37265 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,Z7190,(R u1 Z3 1)⟩,⟨Z922,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z922,Z922⟩,⟨(R Z1892 u38 38),(R (R (R (R Z5375 u22 22) u36 36) u86 86) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2930 49),(R Z6567 u58 58),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4096 u76 76) u106 106),Z7341,(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5028 u38 38) u76 76),Z1235,Z1235⟩,⟨(R Z2162 u58 58),(R Z5567 u106 106),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u63 Z3128 63),(R Z6778 u58 58),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z472,(R Z4444 u106 106),(R Z7630 u116 116),Z472⟩,⟨Z1387,(R Z5154 u36 36),Z1387,Z1387⟩,⟨(R u112 Z2388 112),Z5752,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u127 Z3295 127),(R Z6915 u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z697,(R Z4751 u84 84),(R Z7762 u58 58),Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5275 u36 36) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2665,(R Z6038 u70 70),Z2665,Z2665⟩,⟨Z3525,Z7058,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3811,(R Z7235 u116 116),(R u65 Z27 65)⟩,⟨Z973,(R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86),Z973,Z973⟩,⟨Z1967,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1967,Z1967⟩,⟨Z3002,(R (R Z6707 u58 58) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),(R Z4156 u38 38),Z7390,(R u65 Z238 65)⟩,⟨Z1283,(R (R Z5066 u84 84) u106 106),Z1283,Z1283⟩,⟨(R Z2238 u111 111),(R Z5617 u38 38),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3199 u58 58),Z6824,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4520 u38 38),Z7650,(R u15 Z513 15)⟩,⟨Z1404,Z5191,Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R (R Z5773 u36 36) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3345,(R Z6972 u70 70),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z735 15),(R Z4778 u84 84),Z7835,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5313 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2743 113),Z6186,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3591,Z7109,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,Z7255,(R u1 Z44 1)⟩,⟨(R Z1046 u22 22),(R Z4978 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5474 u38 38) u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3050 127),Z6731,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4246 u84 84),Z7432,(R u79 Z334 79)⟩,⟨(R Z1311 u58 58),(R (R Z5083 u22 22) u86 86),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2300,(R Z5678 u38 38),Z2300,Z2300⟩,⟨(R Z3228 u94 94),Z6850,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z586,(R Z4592 u38 38),(R Z7682 u116 116),Z586⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5212 u36 36) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),(R (R Z5800 u38 38) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z6997 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),(R Z4816 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1759 u106 106),(R (R Z5334 u22 22) u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2800,Z6274,Z2800,Z2800⟩,⟨Z3637,(R Z7134 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3986 u22 22) u86 86),Z7295,(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),(R Z5010 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),(R (R Z5544 u36 36) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3100,Z6754,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4294 u22 22) u86 86),Z7573,(R u1 Z414 1)⟩,⟨(R Z1340 u94 94),(R Z5129 u38 38),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2343 u111 111),(R Z5720 u38 38),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3256 127),(R (R Z6890 u70 70) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4656 u106 106),(R (R Z7720 u94 94) u116 116),(R u79 Z656 79)⟩,⟨(R Z1497 u94 94),(R Z5247 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2575 113),Z5827,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,Z7037,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4871 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1809,(R (R (R Z5354 u22 22) u38 38) u86 86),Z1809,Z1809⟩,⟨(R u127 Z2849 127),Z6474,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3696,Z7168,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3746,Z7215,(R u1 Z8 1)⟩,⟨Z939,(R (R (R Z4927 u36 36) u76 76) u84 84),Z939,Z939⟩,⟨Z1899,(R (R (R Z5380 u22 22) u36 36) u86 86),Z1899,Z1899⟩,⟨(R u113 Z2943 113),(R Z6627 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4114 u76 76),(R Z7348 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1242,(R Z5034 u76 76),Z1242,Z1242⟩,⟨Z2212,Z5576,Z2212,Z2212⟩,⟨(R u127 Z3153 127),Z6787,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z481,Z4468,(R Z7634 u94 94),Z481⟩,⟨Z1392,(R Z5159 u38 38),Z1392,Z1392⟩,⟨(R Z2399 u106 106),(R (R Z5756 u36 36) u38 38),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3299 127),(R Z6922 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4758 u36 36),(R Z7768 u58 58),(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5279 u38 38) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,(R Z6078 u70 70),Z2700,Z2700⟩,⟨Z3540,Z7070,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R Z7239 u94 94),(R u65 Z31 65)⟩,⟨Z980,(R (R (R Z4947 u22 22) u76 76) u86 86),Z980,Z980⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R (R Z5402 u22 22) u86 86) u106 106),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R Z3012 u106 106),(R Z6714 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z269 u38 38),Z4172,(R (R Z7396 u58 58) u116 116),(R Z269 u38 38)⟩,⟨Z1288,(R Z5071 u84 84),Z1288,Z1288⟩,⟨Z2245,(R Z5623 u38 38),Z2245,Z2245⟩,⟨(R Z3203 u58 58),(R Z6828 u58 58),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4548,(R Z7657 u116 116),(R u15 Z531 15)⟩,⟨Z1408,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1408,Z1408⟩,⟨(R u49 Z2515 49),(R Z5781 u36 36),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R Z6978 u70 70),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4785 u22 22) u86 86),(R (R Z7841 u58 58) u116 116),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5317 u22 22) u36 36) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2775 u22 22),(R Z6222 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3602,(R Z7115 u116 116),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R Z7271 u58 58),(R u65 Z65 65)⟩,⟨(R Z1070 u86 86),(R Z4985 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),Z5521,(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3061 127),(R Z6737 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4259 u22 22) u86 86),(R Z7442 u94 94),(R u79 Z343 79)⟩,⟨Z1322,(R Z5093 u38 38),Z1322,Z1322⟩,⟨Z2319,Z5693,Z2319,Z2319⟩,⟨(R u63 Z3235 63),Z6870,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z590,(R Z4604 u38 38),(R Z7688 u94 94),Z590⟩,⟨Z1452,(R (R Z5225 u36 36) u84 84),Z1452,Z1452⟩,⟨(R u113 Z2538 113),(R Z5805 u38 38),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3439,(R (R Z7008 u58 58) u70 70),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z766 15),Z4821,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1763 u106 106),(R (R Z5339 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2804 u86 86),Z6286,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3644,(R Z7144 u58 58),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4048,(R Z7321 u94 94),(R u65 Z128 65)⟩,⟨Z1168,(R (R (R Z5014 u36 36) u76 76) u106 106),Z1168,Z1168⟩,⟨Z2137,(R Z5550 u36 36),Z2137,Z2137⟩,⟨Z3110,(R Z6761 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4308 u22 22) u86 86),(R Z7578 u94 94),(R u65 Z437 65)⟩,⟨Z1363,Z5137,Z1363,Z1363⟩,⟨Z2348,Z5726,Z2348,Z2348⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6899 u70 70),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4688,(R Z7725 u94 94),(R u79 Z660 79)⟩,⟨Z1504,(R (R Z5258 u36 36) u84 84),Z1504,Z1504⟩,⟨Z2594,Z5835,Z2594,Z2594⟩,⟨Z3496,(R Z7042 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z879,(R Z4884 u106 106),Z879,Z879⟩,⟨Z1815,(R (R Z5361 u22 22) u86 86),Z1815,Z1815⟩,⟨Z2859,(R (R Z6521 u94 94) u116 116),Z2859,Z2859⟩,⟨Z3706,(R Z7172 u58 58),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R Z7226 u58 58),(R u65 Z19 65)⟩,⟨Z960,(R (R Z4935 u76 76) u84 84),Z960,Z960⟩,⟨Z1918,(R (R (R Z5384 u22 22) u38 38) u86 86),Z1918,Z1918⟩,⟨(R u113 Z2953 113),(R Z6671 u58 58),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4126 u22 22) u86 86),(R (R Z7352 u58 58) u94 94),(R u1 Z199 1)⟩,⟨Z1260,(R Z5045 u76 76),Z1260,Z1260⟩,⟨Z2219,Z5603,Z2219,Z2219⟩,⟨(R u127 Z3164 127),(R Z6807 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z502,(R Z4488 u106 106),(R (R Z7640 u94 94) u116 116),Z502⟩,⟨Z1396,Z5166,Z1396,Z1396⟩,⟨(R u112 Z2492 112),(R (R Z5761 u36 36) u106 106),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3319,(R (R Z6935 u70 70) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z7796 u58 58),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1628 u24 24),(R (R Z5284 u38 38) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),(R (R Z6099 u58 58) u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3563,(R Z7081 u58 58),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7244 u94 94),(R u1 Z36 1)⟩,⟨Z990,(R Z4966 u76 76),Z990,Z990⟩,⟨(R u40 Z1980 40),(R (R Z5409 u22 22) u86 86),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z3016 u106 106),(R (R Z6720 u70 70) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z7422 u58 58),(R (R Z273 u22 22) u38 38)⟩,⟨Z1293,(R (R Z5075 u22 22) u86 86),Z1293,Z1293⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5656 u106 106),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3214,(R Z6833 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4556 u36 36) u38 38),(R Z7664 u116 116),(R u79 Z556 79)⟩,⟨Z1412,(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),Z1412,Z1412⟩,⟨(R u113 Z2526 113),(R Z5790 u38 38),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3376,(R (R Z6982 u70 70) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4790 u22 22) u38 38) u86 86),(R (R Z7847 u58 58) u116 116),(R u79 Z748 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5325 u22 22) u86 86),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6234,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3616,(R Z7119 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3880,(R Z7284 u116 116),(R Z87 u70 70)⟩,⟨Z1075,(R Z4991 u76 76),Z1075,Z1075⟩,⟨Z2084,(R Z5533 u38 38),Z2084,Z2084⟩,⟨Z3071,(R Z6745 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z353,(R (R Z4272 u22 22) u86 86),(R Z7476 u116 116),Z353⟩,⟨Z1329,(R Z5106 u38 38),Z1329,Z1329⟩,⟨Z2329,(R Z5709 u36 36),Z2329,Z2329⟩,⟨(R u63 Z3242 63),(R Z6878 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4616 u38 38),(R Z7693 u94 94),(R u15 Z622 15)⟩,⟨Z1471,(R Z5234 u84 84),Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R Z5810 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R (R Z7028 u70 70) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z792 79),(R Z4849 u36 36),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5343 u22 22) u38 38) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2815 63),Z6310,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3651,(R Z7160 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4060 u22 22) u76 76) u86 86),(R Z7332 u94 94),Z146⟩,⟨(R u88 Z1218 88),(R (R Z5019 u36 36) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2143,(R Z5554 u38 38),Z2143,Z2143⟩,⟨(R Z3119 u116 116),Z6766,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4344 u106 106),(R Z7594 u116 116),(R u65 Z447 65)⟩,⟨Z1370,Z5143,Z1370,Z1370⟩,⟨Z2367,(R Z5732 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3268 63),(R Z6904 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z685,Z4728,(R (R Z7730 u94 94) u116 116),Z685⟩,⟨Z1512,(R Z5266 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2609 49),Z5855,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3506,Z7047,Z3506,Z3506⟩⟩,⟨⟨Z888,(R (R (R Z4905 u22 22) u76 76) u86 86),Z888,Z888⟩,⟨Z1853,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1853,Z1853⟩,⟨(R u40 Z2871 40),Z6539,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3713,(R Z7177 u94 94),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3795,Z7230,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R (R (R Z5389 u22 22) u38 38) u86 86),Z1923,Z1923⟩,⟨Z2961,(R Z6687 u58 58),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z212 1),Z4142,Z7371,(R u1 Z212 1)⟩,⟨Z1267,(R Z5059 u84 84),Z1267,Z1267⟩,⟨Z2230,(R (R Z5610 u36 36) u106 106),Z2230,Z2230⟩,⟨Z3177,Z6819,Z3177,Z3177⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4510,Z7644,(R (R Z509 u76 76) u106 106)⟩,⟨Z1400,(R Z5175 u106 106),Z1400,Z1400⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R Z5768 u36 36) u106 106),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3325,(R Z6961 u70 70),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z731 15),(R Z4773 u84 84),(R Z7811 u58 58),(R u15 Z731 15)⟩,⟨(R u88 Z1649 88),(R Z5298 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2732 113),Z6163,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3577,Z7105,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,Z7248,(R u1 Z40 1)⟩,⟨(R Z996 u24 24),(R Z4971 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2022,(R (R Z5417 u22 22) u86 86),Z2022,Z2022⟩,⟨(R u63 Z3025 63),(R Z6727 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4220 u38 38) u84 84),Z7426,(R u15 Z314 15)⟩,⟨Z1300,(R (R (R Z5079 u22 22) u38 38) u86 86),Z1300,Z1300⟩,⟨Z2276,(R (R Z5663 u36 36) u38 38),Z2276,Z2276⟩,⟨Z3224,(R (R Z6838 u58 58) u94 94),Z3224,Z3224⟩⟩,⟨⟨Z576,(R Z4570 u36 36),(R Z7677 u58 58),Z576⟩,⟨Z1424,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1424,Z1424⟩,⟨(R u113 Z2530 113),(R Z5795 u38 38),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4796 u22 22) u86 86),(R (R Z7852 u58 58) u116 116),(R u79 Z754 79)⟩,⟨Z1750,(R (R (R Z5330 u22 22) u36 36) u86 86),Z1750,Z1750⟩,⟨Z2790,Z6254,Z2790,Z2790⟩,⟨Z3620,(R Z7126 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R Z7289 u58 58),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R Z5004 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2108,Z5537,Z2108,Z2108⟩,⟨(R Z3094 u58 58),Z6749,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4280 u22 22) u38 38) u86 86),(R Z7567 u94 94),(R Z374 u24 24)⟩,⟨(R Z1336 u94 94),Z5110,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2339,(R Z5716 u36 36),Z2339,Z2339⟩,⟨(R u127 Z3250 127),(R Z6883 u58 58),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4632,(R Z7700 u94 94),(R u79 Z645 79)⟩,⟨Z1493,(R (R Z5240 u84 84) u106 106),Z1493,Z1493⟩,⟨(R u49 Z2551 49),(R Z5818 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3464,(R Z7032 u70 70),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4863 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1798,(R (R Z5349 u22 22) u86 86),Z1798,Z1798⟩,⟨(R u127 Z2840 127),(R Z6446 u58 58),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R Z7164 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4084 u36 36) u76 76),Z7337,(R Z165 u36 36)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5023 u38 38) u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2151,Z5560,Z2151,Z2151⟩,⟨(R Z3123 u116 116),Z6773,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z455,Z4400,(R Z7624 u116 116),Z455⟩,⟨Z1377,(R (R Z5148 u36 36) u38 38),Z1377,Z1377⟩,⟨(R u112 Z2378 112),(R Z5737 u106 106),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3291 127),(R Z6908 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z691,(R Z4737 u76 76),(R Z7747 u58 58),Z691⟩,⟨(R Z1522 u22 22),(R (R (R Z5270 u36 36) u84 84) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2634 113),Z5967,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3515,Z7051,Z3515,Z3515⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z4911 u36 36) u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5371 u22 22) u86 86),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u88 Z2900 88),(R Z6559 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3719,Z7184,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R Z7191 u94 94),(R u1 Z4 1)⟩,⟨Z925,(R (R Z4923 u76 76) u84 84),Z925,Z925⟩,⟨(R Z1893 u38 38),(R (R (R Z5376 u22 22) u36 36) u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),(R Z6599 u58 58),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4098 u76 76),(R Z7342 u58 58),(R Z189 u76 76)⟩,⟨Z1236,(R Z5030 u76 76),Z1236,Z1236⟩,⟨Z2189,(R Z5569 u106 106),Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z6781,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z475,Z4448,(R (R Z7631 u58 58) u116 116),Z475⟩,⟨Z1388,(R Z5156 u36 36),Z1388,Z1388⟩,⟨(R u112 Z2389 112),(R (R Z5753 u36 36) u38 38),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z6916 u58 58) u70 70),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z704,(R (R Z4752 u22 22) u86 86),(R Z7765 u58 58),Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5276 u36 36) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2668 u36 36),(R Z6054 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3536,Z7062,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,Z7236,(R u65 Z28 65)⟩,⟨Z974,(R (R (R Z4944 u22 22) u76 76) u86 86),Z974,Z974⟩,⟨(R Z1971 u104 104),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3004,(R Z6710 u58 58),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z239 65),Z4160,(R Z7391 u58 58),(R u65 Z239 65)⟩,⟨Z1285,(R Z5067 u84 84),Z1285,Z1285⟩,⟨(R Z2240 u111 111),(R (R Z5618 u38 38) u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3200 u58 58),Z6825,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z517 15),Z4530,(R Z7651 u58 58),(R u15 Z517 15)⟩,⟨Z1405,Z5192,Z1405,Z1405⟩,⟨(R u49 Z2510 49),(R Z5774 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R Z6973 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z737 15),(R Z4779 u84 84),(R Z7836 u58 58),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5314 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6190 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3593,Z7110,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R Z7256 u58 58),(R u1 Z45 1)⟩,⟨(R Z1048 u22 22),(R Z4980 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2029 u111 111),(R Z5480 u38 38),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3051 127),Z6732,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4248 u84 84),(R Z7434 u94 94),(R u79 Z335 79)⟩,⟨Z1316,(R (R Z5085 u22 22) u86 86),Z1316,Z1316⟩,⟨Z2314,(R Z5679 u38 38),Z2314,Z2314⟩,⟨(R Z3229 u94 94),(R Z6855 u58 58),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z587,(R (R Z4596 u38 38) u106 106),(R Z7684 u58 58),Z587⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5222 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2535 113),(R (R Z5801 u38 38) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,(R (R Z6998 u70 70) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z761 15),(R Z4817 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1760 u106 106),(R (R Z5335 u22 22) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2801 u86 86),Z6278,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3639,(R Z7136 u58 58),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4010 u36 36),Z7297,(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R Z5011 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),(R Z5545 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3101,Z6756,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4302 u22 22) u86 86),(R Z7575 u116 116),(R u1 Z415 1)⟩,⟨Z1341,(R Z5131 u106 106),Z1341,Z1341⟩,⟨(R Z2344 u111 111),(R Z5722 u38 38),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3257 127),(R Z6891 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4668 u106 106),(R Z7721 u94 94),(R u79 Z657 79)⟩,⟨Z1499,(R (R Z5248 u36 36) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2576 113),Z5829,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3491,Z7038,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4873 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1812,Z1812⟩,⟨(R u127 Z2850 127),(R Z6482 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3697,(R Z7169 u58 58),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7216 u94 94),(R u1 Z9 1)⟩,⟨Z940,(R (R (R Z4928 u38 38) u76 76) u84 84),Z940,Z940⟩,⟨Z1900,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1900,Z1900⟩,⟨(R u113 Z2946 113),(R Z6663 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4116 u76 76),(R Z7349 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1247,(R (R Z5037 u76 76) u106 106),Z1247,Z1247⟩,⟨Z2214,Z5580,Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R Z6790 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z483,Z4470,(R Z7635 u94 94),Z483⟩,⟨Z1393,(R Z5162 u38 38),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5758 u36 36) u38 38),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z6929 u70 70) u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4761 u106 106),(R Z7786 u58 58),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5280 u38 38) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),(R (R Z6090 u70 70) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3542,(R Z7071 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7240 u94 94),(R u65 Z32 65)⟩,⟨Z984,(R (R (R Z4949 u22 22) u76 76) u86 86),Z984,Z984⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z5405 u22 22) u86 86),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z3013,(R Z6715 u70 70),Z3013,Z3013⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4184,(R Z7397 u58 58),(R (R Z270 u22 22) u38 38)⟩,⟨Z1289,(R Z5072 u84 84),Z1289,Z1289⟩,⟨Z2246,(R Z5624 u38 38),Z2246,Z2246⟩,⟨Z3208,(R Z6829 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),Z4550,Z7658,(R u79 Z550 79)⟩,⟨Z1409,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1409,Z1409⟩,⟨(R u49 Z2518 49),(R Z5782 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R (R Z6979 u70 70) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4786 u22 22) u86 86),(R Z7842 u58 58),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5318 u22 22) u38 38) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6223 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3613,Z7116,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,Z7278,(R u65 Z69 65)⟩,⟨(R Z1071 u86 86),(R Z4986 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5523 u38 38),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u127 Z3062 127),Z6738,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4262 u22 22) u86 86),(R (R Z7443 u58 58) u94 94),(R u79 Z344 79)⟩,⟨Z1323,Z5103,Z1323,Z1323⟩,⟨Z2326,Z5706,Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z6871 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z591,(R Z4610 u38 38),(R Z7689 u94 94),Z591⟩,⟨Z1454,(R (R Z5226 u38 38) u84 84),Z1454,Z1454⟩,⟨(R u113 Z2540 113),(R Z5806 u38 38),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R (R Z7015 u58 58) u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z786 79),Z4825,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,(R (R Z5340 u22 22) u86 86),Z1765,Z1765⟩,⟨(R Z2805 u86 86),(R Z6290 u58 58),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3645,Z7146,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4052 u76 76),Z7322,(R u65 Z129 65)⟩,⟨Z1181,(R (R Z5015 u36 36) u76 76),Z1181,Z1181⟩,⟨Z2138,(R Z5551 u38 38),Z2138,Z2138⟩,⟨Z3113,Z6762,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4310 u22 22) u86 86),(R Z7583 u94 94),(R u65 Z440 65)⟩,⟨Z1364,(R Z5138 u36 36),Z1364,Z1364⟩,⟨Z2354,Z5727,Z2354,Z2354⟩,⟨Z3264,(R (R Z6900 u58 58) u70 70),Z3264,Z3264⟩⟩,⟨⟨Z669,Z4692,(R (R Z7726 u58 58) u94 94),Z669⟩,⟨Z1506,(R (R Z5259 u38 38) u84 84),Z1506,Z1506⟩,⟨(R u49 Z2595 49),Z5836,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,Z7043,Z3498,Z3498⟩⟩,⟨⟨(R Z885 u22 22),(R Z4888 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1817,(R (R Z5362 u22 22) u86 86),Z1817,Z1817⟩,⟨Z2860,(R (R Z6522 u94 94) u116 116),Z2860,Z2860⟩,⟨Z3707,Z7173,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R Z7227 u94 94),(R u65 Z20 65)⟩,⟨Z961,(R (R Z4936 u76 76) u84 84),Z961,Z961⟩,⟨Z1919,(R (R (R Z5385 u22 22) u38 38) u86 86),Z1919,Z1919⟩,⟨(R u113 Z2955 113),(R Z6679 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4132,Z7354,(R u1 Z200 1)⟩,⟨Z1262,(R Z5046 u76 76),Z1262,Z1262⟩,⟨Z2223,Z5606,Z2223,Z2223⟩,⟨(R u127 Z3165 127),(R Z6815 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4492,(R Z7641 u94 94),(R Z506 u76 76)⟩,⟨Z1397,Z5167,Z1397,Z1397⟩,⟨(R u112 Z2493 112),(R Z5762 u36 36),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3320,(R (R Z6943 u70 70) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z726 15),(R Z4770 u84 84),(R Z7807 u58 58),(R u15 Z726 15)⟩,⟨Z1629,(R (R Z5292 u84 84) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2719 49),Z6106,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z7096 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,(R (R Z7245 u94 94) u116 116),(R u1 Z37 1)⟩,⟨(R Z991 u24 24),(R Z4968 u76 76),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2015,(R (R Z5410 u22 22) u86 86),Z2015,Z2015⟩,⟨(R Z3017 u106 106),(R Z6721 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z300,(R Z4206 u84 84),(R Z7423 u94 94),Z300⟩,⟨Z1294,(R (R Z5076 u22 22) u86 86),Z1294,Z1294⟩,⟨(R (R Z2264 u36 36) u48 48),Z5660,(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨Z3215,(R Z6835 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R Z4558 u36 36),Z7665,(R u79 Z557 79)⟩,⟨Z1413,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z5791 u38 38),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R (R Z6983 u70 70) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z7848 u58 58),(R u79 Z749 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5327 u22 22) u86 86),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2781,Z6242,Z2781,Z2781⟩,⟨Z3617,(R Z7120 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7285,Z88⟩,⟨Z1129,(R (R Z4995 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2090,Z5534,Z2090,Z2090⟩,⟨Z3091,Z6746,Z3091,Z3091⟩⟩,⟨⟨(R u40 Z357 40),(R (R (R Z4274 u22 22) u36 36) u86 86),(R Z7480 u116 116),(R u40 Z357 40)⟩,⟨Z1330,Z5107,Z1330,Z1330⟩,⟨Z2330,(R (R Z5710 u36 36) u106 106),Z2330,Z2330⟩,⟨(R u63 Z3247 63),(R Z6880 u58 58),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4620 u38 38),(R (R Z7694 u94 94) u116 116),(R u15 Z630 15)⟩,⟨Z1490,(R Z5236 u84 84),Z1490,Z1490⟩,⟨(R u49 Z2545 49),(R Z5815 u38 38),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z7029 u70 70),Z3460,Z3460⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4850 u38 38),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1789 u36 36),(R (R Z5344 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2826 63),(R Z6347 u58 58),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,Z7161,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z158,(R Z4074 u76 76),Z7333,Z158⟩,⟨(R u88 Z1228 88),(R (R Z5020 u36 36) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2145,(R Z5556 u38 38),Z2145,Z2145⟩,⟨Z3120,Z6767,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z449 65),Z4368,(R Z7596 u58 58),(R u65 Z449 65)⟩,⟨Z1371,Z5145,Z1371,Z1371⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z5733 u106 106),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3269 63),(R Z6905 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,(R Z4733 u76 76),(R (R (R Z7731 u58 58) u94 94) u116 116),Z688⟩,⟨Z1513,(R Z5267 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2610 49),Z5856,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3508,Z7048,Z3508,Z3508⟩⟩,⟨⟨(R Z889 u22 22),(R Z4907 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1859,(R (R Z5367 u22 22) u86 86),Z1859,Z1859⟩,⟨(R u40 Z2873 40),Z6546,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3715,Z7178,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,Z7232,(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1955,Z1955⟩,⟨Z2992,Z6695,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z213 1),Z4146,(R Z7374 u116 116),(R u1 Z213 1)⟩,⟨Z1268,(R Z5061 u84 84),Z1268,Z1268⟩,⟨Z2235,(R Z5611 u36 36),Z2235,Z2235⟩,⟨Z3192,Z6820,Z3192,Z3192⟩⟩,⟨⟨(R Z510 u106 106),Z4512,Z7646,(R Z510 u106 106)⟩,⟨Z1401,(R Z5176 u106 106),Z1401,Z1401⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z5769 u36 36) u106 106),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3326,(R (R Z6968 u70 70) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4774 u36 36) u84 84),(R Z7814 u58 58),(R u15 Z732 15)⟩,⟨(R u88 Z1650 88),(R Z5301 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2733 113),(R Z6166 u58 58),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3578,(R Z7106 u58 58),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,Z7249,(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4972 u76 76) u106 106),Z1023,Z1023⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5445 u38 38),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3037 63),(R (R Z6728 u70 70) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4222 u84 84),Z7429,(R u15 Z320 15)⟩,⟨Z1302,(R (R Z5080 u22 22) u86 86),Z1302,Z1302⟩,⟨(R u112 Z2285 112),(R Z5667 u36 36),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3225 u94 94),(R Z6845 u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z579,(R Z4578 u36 36),(R Z7679 u116 116),Z579⟩,⟨Z1427,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1427,Z1427⟩,⟨(R u113 Z2531 113),(R (R Z5796 u38 38) u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3413,(R (R Z6990 u70 70) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4797 u22 22) u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1751,(R (R (R Z5331 u22 22) u38 38) u86 86),Z1751,Z1751⟩,⟨Z2791,Z6258,Z2791,Z2791⟩,⟨Z3632,(R (R Z7127 u58 58) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z113,Z3886,(R Z7290 u116 116),Z113⟩,⟨(R u88 Z1156 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2109,Z5541,Z2109,Z2109⟩,⟨(R Z3095 u58 58),Z6751,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4284 u22 22) u86 86),Z7568,(R u88 Z385 88)⟩,⟨(R Z1337 u94 94),Z5112,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2340,(R Z5717 u38 38),Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R Z6884 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4644,(R (R Z7702 u94 94) u116 116),(R u79 Z646 79)⟩,⟨(R Z1494 u94 94),(R Z5241 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2572 113),(R Z5820 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,(R (R Z7034 u70 70) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4867 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1799,(R (R Z5350 u22 22) u86 86),Z1799,Z1799⟩,⟨(R u127 Z2841 127),(R Z6450 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3689,Z7165,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4086 u38 38) u76 76),Z7338,(R Z167 u36 36)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5024 u38 38) u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2154,Z5561,Z2154,Z2154⟩,⟨Z3124,Z6775,Z3124,Z3124⟩⟩,⟨⟨Z459,Z4422,Z7625,Z459⟩,⟨Z1381,(R Z5149 u36 36),Z1381,Z1381⟩,⟨Z2382,Z5738,Z2382,Z2382⟩,⟨(R u127 Z3292 127),(R Z6909 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z694,(R Z4740 u76 76),(R Z7758 u58 58),Z694⟩,⟨(R Z1526 u22 22),(R (R Z5271 u36 36) u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2635 113),(R Z6027 u58 58),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R Z7052 u58 58),Z3517,Z3517⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z4912 u38 38) u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5372 u22 22) u86 86),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6562,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3722,(R Z7185 u116 116),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R Z7199 u116 116),(R u1 Z5 1)⟩,⟨Z934,(R (R Z4924 u76 76) u84 84),Z934,Z934⟩,⟨(R Z1894 u38 38),(R (R (R Z5377 u22 22) u36 36) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2935 u58 58),(R Z6619 u116 116),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4100 u76 76),(R Z7343 u94 94),(R Z190 u84 84)⟩,⟨Z1238,(R Z5031 u76 76),Z1238,Z1238⟩,⟨Z2191,(R Z5571 u106 106),Z2191,Z2191⟩,⟨(R u127 Z3151 127),(R Z6782 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z478,Z4452,(R Z7632 u58 58),Z478⟩,⟨Z1389,(R Z5157 u38 38),Z1389,Z1389⟩,⟨(R u112 Z2390 112),(R (R (R Z5754 u36 36) u38 38) u106 106),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3297 127),(R Z6920 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z710,Z4754,(R Z7766 u116 116),Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5277 u38 38) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2670 u36 36),(R (R Z6058 u70 70) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3538,(R Z7065 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3816,(R Z7237 u58 58),(R u65 Z29 65)⟩,⟨Z978,(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),Z978,Z978⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R (R Z5400 u22 22) u86 86) u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z3006,(R Z6711 u58 58),Z3006,Z3006⟩⟩,⟨⟨(R Z244 u70 70),(R Z4164 u106 106),(R Z7392 u116 116),(R Z244 u70 70)⟩,⟨Z1286,(R Z5068 u84 84),Z1286,Z1286⟩,⟨(R Z2241 u111 111),(R Z5619 u38 38),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3201,(R Z6826 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z518 15),Z4532,Z7652,(R u15 Z518 15)⟩,⟨Z1406,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1406,Z1406⟩,⟨(R u49 Z2511 49),(R Z5777 u36 36),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z6974 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R Z4782 u84 84),(R Z7839 u58 58),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5315 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),Z6194,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3596,Z7113,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R Z7262 u116 116),(R u65 Z63 65)⟩,⟨Z1063,(R (R Z4981 u36 36) u76 76),Z1063,Z1063⟩,⟨(R u40 Z2040 40),Z5510,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3056 127),Z6735,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4254 u22 22) u86 86),(R Z7436 u94 94),(R u79 Z340 79)⟩,⟨Z1317,(R (R Z5086 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2316,(R Z5691 u106 106),Z2316,Z2316⟩,⟨(R u63 Z3232 63),Z6857,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z588,(R Z4598 u38 38),(R Z7685 u116 116),Z588⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5223 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2536 113),(R Z5802 u38 38),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R (R Z7000 u58 58) u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z763 15),(R Z4819 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1761,(R (R Z5337 u22 22) u86 86),Z1761,Z1761⟩,⟨(R Z2802 u86 86),(R Z6282 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3641,Z7139,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4014 u38 38),(R Z7304 u116 116),(R u65 Z126 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),(R Z5546 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3107,Z6758,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4304 u22 22) u86 86),Z7576,(R u1 Z426 1)⟩,⟨Z1343,Z5135,Z1343,Z1343⟩,⟨(R Z2345 u111 111),(R Z5723 u38 38),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3259 127),(R Z6897 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4672 u106 106),(R (R Z7722 u58 58) u94 94),(R u79 Z658 79)⟩,⟨Z1501,(R (R Z5251 u84 84) u106 106),Z1501,Z1501⟩,⟨(R u113 Z2577 113),Z5830,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3493,Z7040,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4874 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,(R (R Z5357 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u127 Z2852 127),Z6486,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3703,(R Z7170 u116 116),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R Z7224 u116 116),(R u1 Z12 1)⟩,⟨Z941,(R (R (R Z4930 u76 76) u84 84) u106 106),Z941,Z941⟩,⟨Z1901,(R (R (R Z5382 u22 22) u38 38) u86 86),Z1901,Z1901⟩,⟨(R u113 Z2947 113),Z6667,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z194,(R Z4120 u76 76),(R (R Z7350 u94 94) u116 116),Z194⟩,⟨Z1248,(R (R Z5040 u76 76) u106 106),Z1248,Z1248⟩,⟨Z2217,(R Z5598 u36 36),Z2217,Z2217⟩,⟨(R u127 Z3162 127),(R Z6792 u58 58),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z484,(R Z4480 u38 38),(R Z7638 u94 94),Z484⟩,⟨Z1394,(R Z5164 u38 38),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5759 u36 36) u38 38),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R (R Z6931 u58 58) u70 70),Z3317,Z3317⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4763,(R Z7793 u58 58),(R (R Z721 u70 70) u94 94)⟩,⟨Z1606,(R (R Z5282 u38 38) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2705 49),(R Z6095 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3553,(R Z7079 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R Z7242 u94 94),(R u65 Z34 65)⟩,⟨Z985,(R (R (R Z4950 u22 22) u76 76) u86 86),Z985,Z985⟩,⟨Z1977,(R (R Z5406 u22 22) u86 86),Z1977,Z1977⟩,⟨(R Z3014 u106 106),(R Z6716 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4186,Z7411,(R (R Z271 u22 22) u38 38)⟩,⟨Z1290,(R (R Z5073 u22 22) u86 86),Z1290,Z1290⟩,⟨Z2252,Z5638,Z2252,Z2252⟩,⟨Z3209,(R Z6830 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4553 u36 36) u38 38),(R Z7659 u58 58),(R u79 Z551 79)⟩,⟨Z1410,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1410,Z1410⟩,⟨(R u49 Z2524 49),(R Z5786 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R Z6980 u70 70),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4788 u22 22) u86 86),(R Z7845 u58 58),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6230 u58 58),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3614,(R Z7117 u58 58),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7280 u116 116),(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R Z4989 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),Z5531,(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3063 127),Z6742,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4266 u22 22) u86 86),(R Z7450 u116 116),(R u79 Z346 79)⟩,⟨Z1324,Z5104,Z1324,Z1324⟩,⟨Z2327,Z5707,Z2327,Z2327⟩,⟨(R u63 Z3238 63),(R Z6873 u58 58),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,(R Z4612 u38 38),(R Z7691 u94 94),Z618⟩,⟨Z1469,(R Z5227 u84 84),Z1469,Z1469⟩,⟨Z2541,(R Z5808 u38 38),Z2541,Z2541⟩,⟨Z3452,(R (R Z7024 u70 70) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z787 79),(R Z4829 u38 38),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1786 u36 36),(R (R Z5341 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,(R Z6291 u58 58),Z2806,Z2806⟩,⟨Z3647,(R Z7151 u58 58),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4056 u76 76) u84 84),(R Z7329 u116 116),(R u65 Z130 65)⟩,⟨(R u88 Z1216 88),(R (R Z5016 u36 36) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2140,(R (R Z5552 u38 38) u106 106),Z2140,Z2140⟩,⟨Z3116,(R Z6763 u58 58),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4312 u22 22) u86 86),(R (R Z7585 u94 94) u116 116),(R u65 Z441 65)⟩,⟨Z1366,(R Z5139 u38 38),Z1366,Z1366⟩,⟨Z2355,Z5729,Z2355,Z2355⟩,⟨(R u63 Z3265 63),(R Z6901 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4704,(R (R Z7727 u94 94) u116 116),Z671⟩,⟨Z1507,(R (R Z5261 u84 84) u106 106),Z1507,Z1507⟩,⟨(R u49 Z2597 49),(R Z5838 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,Z7044,Z3500,Z3500⟩⟩,⟨⟨(R Z886 u22 22),Z4897,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1846,(R (R (R Z5363 u22 22) u36 36) u86 86),Z1846,Z1846⟩,⟨(R u40 Z2862 40),(R (R Z6531 u58 58) u94 94),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3708,Z7175,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,Z7228,(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1920,(R (R (R Z5387 u22 22) u38 38) u86 86),Z1920,Z1920⟩,⟨(R u113 Z2956 113),Z6683,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4136,(R Z7359 u116 116),(R u1 Z201 1)⟩,⟨Z1264,(R Z5054 u76 76),Z1264,Z1264⟩,⟨Z2224,Z5607,Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R Z6817 u58 58),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4496,(R (R Z7642 u58 58) u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨Z1398,Z5169,Z1398,Z1398⟩,⟨(R u112 Z2499 112),(R Z5763 u36 36),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3322,(R (R Z6945 u58 58) u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z727 15),(R Z4771 u84 84),(R Z7809 u116 116),(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),(R (R Z5296 u84 84) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2727 113),Z6130,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3574,Z7097,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3859,(R Z7246 u94 94),(R u1 Z38 1)⟩,⟨(R Z992 u24 24),(R (R Z4969 u36 36) u76 76),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2016,(R (R Z5415 u22 22) u86 86),Z2016,Z2016⟩,⟨Z3018,(R Z6722 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R Z4212 u84 84),Z7424,(R u15 Z308 15)⟩,⟨Z1296,(R (R Z5077 u22 22) u86 86),Z1296,Z1296⟩,⟨(R u112 Z2273 112),Z5661,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3217,(R (R Z6836 u94 94) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4564 u36 36) u106 106),(R Z7675 u116 116),(R Z562 u76 76)⟩,⟨Z1414,(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),Z1414,Z1414⟩,⟨(R u113 Z2528 113),(R Z5793 u38 38),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R (R Z6986 u70 70) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4793 u22 22) u86 86),(R (R Z7850 u58 58) u116 116),(R u79 Z751 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5328 u22 22) u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2782,Z6246,Z2782,Z2782⟩,⟨Z3618,(R Z7122 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R Z7286 u58 58),(R u1 Z91 1)⟩,⟨(R Z1150 u24 24),(R (R Z5002 u36 36) u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2105,(R Z5535 u106 106),Z2105,Z2105⟩,⟨(R Z3092 u58 58),(R Z6747 u58 58),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z4276 u22 22) u36 36) u86 86),(R Z7482 u58 58),(R u40 Z366 40)⟩,⟨Z1334,(R Z5108 u106 106),Z1334,Z1334⟩,⟨Z2331,(R Z5712 u36 36),Z2331,Z2331⟩,⟨(R u127 Z3248 127),(R Z6881 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4624 u106 106),(R Z7695 u94 94),(R u15 Z632 15)⟩,⟨Z1491,(R (R Z5237 u36 36) u84 84),Z1491,Z1491⟩,⟨(R u49 Z2547 49),(R Z5816 u38 38),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,(R (R Z7030 u58 58) u70 70),Z3462,Z3462⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R Z4859 u36 36) u38 38),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1796,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1796,Z1796⟩,⟨(R u127 Z2834 127),Z6402,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3663,(R Z7162 u58 58),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4076 u76 76),Z7334,(R Z163 u36 36)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5021 u38 38) u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2147,(R Z5558 u38 38),Z2147,Z2147⟩,⟨(R Z3121 u116 116),(R Z6768 u94 94),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4386 u38 38),(R Z7604 u58 58),(R u65 Z450 65)⟩,⟨Z1375,Z5146,Z1375,Z1375⟩,⟨(R u112 Z2376 112),(R Z5735 u106 106),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u63 Z3271 63),(R (R Z6906 u70 70) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z689,(R (R Z4734 u76 76) u84 84),(R (R Z7732 u58 58) u94 94),Z689⟩,⟨Z1516,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R Z5951 u58 58),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,Z7049,Z3510,Z3510⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4909 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5368 u22 22) u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2881 u24 24),Z6551,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3716,Z7179,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,Z7233,(R u65 Z25 65)⟩,⟨Z969,(R (R (R Z4941 u22 22) u76 76) u86 86),Z969,Z969⟩,⟨Z1956,(R (R Z5391 u22 22) u86 86),Z1956,Z1956⟩,⟨Z2995,(R Z6699 u58 58),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z232 65),Z4147,(R Z7385 u116 116),(R u65 Z232 65)⟩,⟨Z1274,(R Z5062 u84 84),Z1274,Z1274⟩,⟨(R Z2236 u111 111),(R Z5612 u36 36),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3197,Z6821,Z3197,Z3197⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4516 u36 36),Z7647,(R (R Z511 u76 76) u106 106)⟩,⟨Z1402,(R Z5177 u106 106),Z1402,Z1402⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R Z5771 u36 36) u106 106),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3327,(R (R Z6970 u58 58) u70 70),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4775 u38 38) u84 84),(R (R Z7816 u58 58) u116 116),(R u15 Z733 15)⟩,⟨(R Z1655 u94 94),(R Z5302 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2738 113),(R Z6167 u58 58),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3579,(R Z7107 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,Z7252,(R u1 Z42 1)⟩,⟨(R Z1044 u22 22),(R Z4973 u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5464 u36 36) u38 38),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3045 127),(R Z6729 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4236 u84 84),Z7430,(R u79 Z328 79)⟩,⟨Z1305,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1305,Z1305⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5674 u38 38),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3226 u94 94),Z6846,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z580,(R Z4584 u36 36),Z7680,Z580⟩,⟨Z1433,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1433,Z1433⟩,⟨(R u113 Z2532 113),(R (R Z5797 u38 38) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R (R (R Z6991 u58 58) u70 70) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z758,(R (R Z4798 u22 22) u86 86),Z758,Z758⟩,⟨Z1754,(R (R Z5332 u22 22) u86 86),Z1754,Z1754⟩,⟨Z2793,Z6262,Z2793,Z2793⟩,⟨Z3633,Z7132,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3980,(R (R Z7291 u58 58) u116 116),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),(R Z5006 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,(R (R Z5542 u36 36) u38 38),Z2121,Z2121⟩,⟨Z3096,Z6752,Z3096,Z3096⟩⟩,⟨⟨(R u88 Z396 88),(R (R (R Z4288 u22 22) u86 86) u106 106),Z7569,(R u88 Z396 88)⟩,⟨Z1338,Z5114,Z1338,Z1338⟩,⟨Z2341,(R (R Z5718 u38 38) u106 106),Z2341,Z2341⟩,⟨(R u127 Z3253 127),(R Z6885 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4648,(R Z7703 u94 94),(R u79 Z647 79)⟩,⟨(R Z1495 u94 94),(R Z5245 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2573 113),Z5823,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,(R (R (R Z7035 u58 58) u70 70) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4869 u38 38) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1800,(R (R Z5352 u22 22) u86 86),Z1800,Z1800⟩,⟨(R u127 Z2846 127),Z6454,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3690,(R Z7166 u58 58),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4088 u38 38) u76 76),Z7339,Z174⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5026 u38 38) u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2157 u58 58),Z5565,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u63 Z3126 63),(R Z6776 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z466,(R Z4436 u38 38),(R Z7626 u58 58),Z466⟩,⟨Z1382,(R (R Z5150 u36 36) u106 106),Z1382,Z1382⟩,⟨Z2383,Z5741,Z2383,Z2383⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6911 u70 70),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z695,(R (R Z4742 u38 38) u76 76),(R Z7760 u116 116),Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5272 u36 36) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6030 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7056,Z3521,Z3521⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4914 u76 76) u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2912,Z6563,Z2912,Z2912⟩,⟨Z3724,Z7186,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R Z7201 u58 58),(R u1 Z7 1)⟩,⟨Z935,(R (R Z4926 u76 76) u84 84),Z935,Z935⟩,⟨(R Z1896 u38 38),(R (R (R Z5379 u22 22) u36 36) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2940 113),Z6623,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4104 u76 76),(R Z7344 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1241,(R Z5033 u76 76),Z1241,Z1241⟩,⟨Z2211,Z5572,Z2211,Z2211⟩,⟨(R u127 Z3152 127),Z6783,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z480,Z4462,(R Z7633 u94 94),Z480⟩,⟨Z1390,(R (R Z5158 u38 38) u106 106),Z1390,Z1390⟩,⟨Z2394,(R (R Z5755 u36 36) u38 38),Z2394,Z2394⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z6921 u70 70) u94 94),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4757,(R (R Z7767 u58 58) u116 116),(R (R Z718 u70 70) u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5278 u38 38) u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2671 u36 36),(R Z6062 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3539,(R Z7067 u58 58),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3817,(R Z7238 u94 94),(R u65 Z30 65)⟩,⟨Z979,(R (R (R Z4946 u22 22) u76 76) u86 86),Z979,Z979⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R (R Z5401 u22 22) u86 86) u106 106),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z3009,(R Z6713 u70 70),Z3009,Z3009⟩⟩,⟨⟨(R Z268 u22 22),Z4168,(R Z7395 u116 116),(R Z268 u22 22)⟩,⟨Z1287,(R Z5070 u84 84),Z1287,Z1287⟩,⟨Z2242,(R Z5622 u38 38),Z2242,Z2242⟩,⟨(R Z3202 u58 58),Z6827,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z519 15),Z4543,Z7655,(R u15 Z519 15)⟩,⟨Z1407,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1407,Z1407⟩,⟨(R u49 Z2514 49),(R Z5780 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R Z6977 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R Z4783 u84 84),(R Z7840 u116 116),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5316 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,Z6203,Z2753,Z2753⟩,⟨Z3598,Z7114,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R Z7269 u116 116),(R u65 Z64 65)⟩,⟨Z1064,(R (R Z4982 u38 38) u76 76),Z1064,Z1064⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),Z5515,(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨(R u127 Z3057 127),Z6736,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4258 u22 22) u86 86),(R (R Z7441 u94 94) u116 116),(R u79 Z341 79)⟩,⟨Z1318,(R (R Z5087 u22 22) u86 86),Z1318,Z1318⟩,⟨Z2318,(R Z5692 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3233 63),(R Z6862 u58 58),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z589,(R Z4600 u38 38),(R (R Z7686 u58 58) u116 116),Z589⟩,⟨Z1447,(R Z5224 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R Z5804 u38 38),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,(R Z7007 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z764 15),Z4820,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1762 u106 106),(R (R Z5338 u22 22) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2803 u86 86),(R Z6283 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3642,Z7143,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4016 u38 38),Z7320,(R u65 Z127 65)⟩,⟨Z1167,(R (R Z5013 u36 36) u76 76),Z1167,Z1167⟩,⟨Z2135,(R Z5548 u36 36),Z2135,Z2135⟩,⟨Z3109,Z6760,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4306 u22 22) u86 86),(R Z7577 u58 58),(R u65 Z434 65)⟩,⟨Z1356,Z5136,Z1356,Z1356⟩,⟨(R Z2347 u111 111),(R Z5724 u38 38),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3261 127),(R (R Z6898 u70 70) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4676,(R (R Z7724 u94 94) u116 116),(R u79 Z659 79)⟩,⟨Z1503,(R Z5257 u84 84),Z1503,Z1503⟩,⟨(R Z2593 u116 116),Z5831,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3495,Z7041,Z3495,Z3495⟩⟩,⟨⟨Z864,(R Z4875 u38 38),Z864,Z864⟩,⟨Z1814,(R (R Z5360 u22 22) u86 86),Z1814,Z1814⟩,⟨Z2855,(R Z6494 u94 94),Z2855,Z2855⟩,⟨Z3704,(R (R Z7171 u58 58) u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,Z7225,(R u1 Z18 1)⟩,⟨Z943,(R (R Z4931 u76 76) u84 84),Z943,Z943⟩,⟨Z1911,(R (R (R (R Z5383 u22 22) u38 38) u86 86) u106 106),Z1911,Z1911⟩,⟨(R u113 Z2952 113),(R Z6669 u58 58),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4124 u84 84),(R Z7351 u94 94),(R u1 Z195 1)⟩,⟨Z1259,(R Z5042 u76 76),Z1259,Z1259⟩,⟨Z2218,(R Z5599 u38 38),Z2218,Z2218⟩,⟨(R u127 Z3163 127),Z6806,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z491,Z4484,(R Z7639 u94 94),Z491⟩,⟨Z1395,(R Z5165 u106 106),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5760 u36 36) u38 38),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,(R Z6934 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4767,(R (R Z7795 u58 58) u116 116),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1627 u24 24),(R (R Z5283 u38 38) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),(R (R Z6098 u58 58) u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,Z7080,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z35,Z3841,(R Z7243 u94 94),Z35⟩,⟨Z986,(R (R (R Z4951 u22 22) u76 76) u86 86),Z986,Z986⟩,⟨(R u40 Z1978 40),(R (R Z5407 u22 22) u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3015 u106 106),(R Z6719 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4188,(R Z7420 u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨Z1291,(R (R Z5074 u22 22) u86 86),Z1291,Z1291⟩,⟨Z2258,(R Z5654 u38 38),Z2258,Z2258⟩,⟨Z3211,(R Z6831 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4554 u36 36) u38 38),Z7662,(R u79 Z555 79)⟩,⟨Z1411,(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),Z1411,Z1411⟩,⟨(R u113 Z2525 113),(R (R Z5789 u38 38) u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R (R Z6981 u58 58) u70 70),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4789 u22 22) u36 36) u86 86),(R Z7846 u116 116),(R u79 Z747 79)⟩,⟨Z1712,(R (R Z5321 u22 22) u86 86),Z1712,Z1712⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6231 u58 58),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3615,(R Z7118 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R Z7282 u58 58),(R u65 Z71 65)⟩,⟨(R Z1074 u86 86),(R Z4990 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2083,(R Z5532 u36 36),Z2083,Z2083⟩,⟨Z3068,Z6744,Z3068,Z3068⟩⟩,⟨⟨Z349,(R (R Z4270 u22 22) u86 86),(R Z7452 u58 58),Z349⟩,⟨Z1328,(R Z5105 u36 36),Z1328,Z1328⟩,⟨Z2328,(R (R Z5708 u36 36) u38 38),Z2328,Z2328⟩,⟨(R u63 Z3239 63),(R Z6877 u58 58),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4614 u38 38),(R Z7692 u94 94),(R u15 Z621 15)⟩,⟨Z1470,(R (R Z5228 u84 84) u106 106),Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R Z5809 u38 38),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R (R Z7026 u58 58) u70 70),Z3456,Z3456⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4840 u38 38),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1787 u36 36),(R (R (R Z5342 u22 22) u36 36) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2814 63),Z6302,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,Z7158,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4058 u22 22) u76 76) u86 86),(R Z7331 u58 58),Z141⟩,⟨(R u88 Z1217 88),(R (R Z5018 u36 36) u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2141,(R Z5553 u38 38),Z2141,Z2141⟩,⟨(R Z3118 u116 116),Z6764,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4336 u38 38),(R (R Z7587 u58 58) u94 94),(R u65 Z446 65)⟩,⟨Z1369,(R Z5141 u106 106),Z1369,Z1369⟩,⟨Z2358,Z5730,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z6902 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z679,Z4708,(R Z7728 u94 94),Z679⟩,⟨Z1510,(R Z5262 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z5854,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,Z7045,Z3505,Z3505⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4904 u76 76) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1848,(R (R (R Z5364 u22 22) u38 38) u86 86),Z1848,Z1848⟩,⟨Z2870,Z6538,Z2870,Z2870⟩,⟨Z3710,Z7176,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,Z7229,(R u65 Z22 65)⟩,⟨(R Z965 u84 84),(R (R (R Z4938 u22 22) u76 76) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1922,(R (R (R Z5388 u22 22) u38 38) u86 86),Z1922,Z1922⟩,⟨(R u113 Z2958 113),(R Z6685 u58 58),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z211 1),Z4140,(R Z7361 u58 58),(R u1 Z211 1)⟩,⟨Z1265,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1265,Z1265⟩,⟨Z2225,(R (R Z5608 u36 36) u38 38),Z2225,Z2225⟩,⟨Z3175,(R Z6818 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4506,Z7643,(R (R Z508 u76 76) u106 106)⟩,⟨Z1399,(R Z5172 u106 106),Z1399,Z1399⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z5766 u36 36),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3324,(R Z6959 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z730 15),(R Z4772 u84 84),Z7810,(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),(R (R Z5297 u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2731 113),(R Z6159 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3575,(R Z7104 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R (R Z7247 u58 58) u94 94),(R u1 Z39 1)⟩,⟨(R Z995 u24 24),(R (R Z4970 u38 38) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2019,(R (R Z5416 u22 22) u86 86),Z2019,Z2019⟩,⟨(R u63 Z3024 63),(R Z6723 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4218 u38 38) u84 84),Z7425,(R u15 Z309 15)⟩,⟨Z1299,(R (R (R Z5078 u22 22) u36 36) u86 86),Z1299,Z1299⟩,⟨(R u112 Z2274 112),Z5662,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3220,(R Z6837 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z567,(R Z4568 u36 36),Z7676,Z567⟩,⟨Z1421,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1421,Z1421⟩,⟨(R u113 Z2529 113),(R Z5794 u38 38),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,(R (R Z6988 u70 70) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4794 u22 22) u86 86),(R Z7851 u58 58),(R u79 Z752 79)⟩,⟨(R Z1736 u36 36),(R (R Z5329 u22 22) u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2787,(R Z6250 u94 94),Z2787,Z2787⟩,⟨Z3619,(R (R Z7125 u94 94) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R Z7287 u116 116),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R (R Z5003 u38 38) u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2107,Z5536,Z2107,Z2107⟩,⟨(R Z3093 u58 58),Z6748,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u40 Z368 40),(R (R (R Z4278 u22 22) u38 38) u86 86),(R (R Z7487 u58 58) u116 116),(R u40 Z368 40)⟩,⟨(R Z1335 u94 94),Z5109,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2338,(R Z5715 u36 36),Z2338,Z2338⟩,⟨(R u127 Z3249 127),(R (R Z6882 u58 58) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4628,(R (R Z7696 u58 58) u94 94),(R u15 Z634 15)⟩,⟨Z1492,(R (R Z5238 u38 38) u84 84),Z1492,Z1492⟩,⟨(R u49 Z2548 49),(R Z5817 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,(R (R Z7031 u70 70) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4861 u36 36) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1797,(R (R Z5346 u22 22) u86 86),Z1797,Z1797⟩,⟨(R u127 Z2837 127),Z6410,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,Z7163,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4080 u76 76),Z7335,(R Z164 u36 36)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2149,(R Z5559 u106 106),Z2149,Z2149⟩,⟨(R Z3122 u116 116),Z6769,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4388 u38 38),(R Z7611 u58 58),(R u65 Z452 65)⟩,⟨Z1376,Z5147,Z1376,Z1376⟩,⟨(R u112 Z2377 112),(R Z5736 u106 106),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3273 63),(R Z6907 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z690,(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z7740 u58 58),Z690⟩,⟨Z1519,(R (R Z5269 u36 36) u84 84),Z1519,Z1519⟩,⟨(R u113 Z2633 113),Z5966,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3512,(R Z7050 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4910 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z1866 u104 104),(R (R Z5370 u22 22) u86 86),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u88 Z2889 88),(R Z6558 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3718,Z7180,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,Z7234,(R u65 Z26 65)⟩,⟨Z972,(R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86),Z972,Z972⟩,⟨Z1958,(R (R Z5395 u22 22) u86 86),Z1958,Z1958⟩,⟨Z2998,(R Z6703 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z237 65),(R Z4149 u36 36),(R Z7387 u58 58),(R u65 Z237 65)⟩,⟨Z1282,(R (R Z5063 u36 36) u84 84),Z1282,Z1282⟩,⟨(R Z2237 u111 111),(R Z5615 u36 36),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3198 u58 58),Z6823,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z512,(R Z4518 u38 38),(R Z7649 u116 116),Z512⟩,⟨Z1403,Z5178,Z1403,Z1403⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z5772 u36 36) u106 106),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3328,(R (R Z6971 u70 70) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4777 u84 84) u106 106),(R Z7817 u58 58),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5312 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2739 113),Z6170,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,Z7108,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R Z7254 u116 116),(R u1 Z43 1)⟩,⟨(R Z1045 u22 22),(R Z4974 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5466 u36 36) u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3049 127),(R (R Z6730 u58 58) u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4242 u84 84),(R Z7431 u116 116),(R u79 Z331 79)⟩,⟨(R Z1310 u58 58),(R (R Z5082 u22 22) u86 86),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2295,(R Z5675 u38 38),Z2295,Z2295⟩,⟨(R Z3227 u94 94),(R Z6847 u58 58),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z581,(R Z4590 u38 38),(R Z7681 u58 58),Z581⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R (R Z5207 u22 22) u84 84) u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2533 113),(R (R Z5799 u38 38) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z6995 u70 70),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z759 15),Z4815,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1757,(R (R (R Z5333 u22 22) u86 86) u106 106),Z1757,Z1757⟩,⟨Z2796,Z6270,Z2796,Z2796⟩,⟨Z3635,Z7133,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3982 u84 84),(R Z7292 u58 58),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),(R Z5007 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),(R Z5543 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3097 u58 58),(R Z6753 u94 94),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4290 u22 22) u86 86),Z7570,(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1339 u94 94),Z5127,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2342 u111 111),(R Z5719 u38 38),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3254 127),(R Z6889 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4652 u106 106),(R (R Z7709 u94 94) u116 116),(R u79 Z648 79)⟩,⟨(R Z1496 u94 94),(R Z5246 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2574 113),Z5826,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3488,(R (R Z7036 u58 58) u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4870 u38 38),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1808,Z1808⟩,⟨(R u127 Z2847 127),Z6462,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3691,(R Z7167 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z180,(R Z4092 u76 76),(R Z7340 u116 116),Z180⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5027 u38 38) u76 76),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2159 u58 58),(R Z5566 u106 106),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3127 63),Z6777,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z471,Z4440,(R Z7629 u58 58),Z471⟩,⟨Z1383,(R Z5152 u36 36),Z1383,Z1383⟩,⟨Z2384,Z5751,Z2384,Z2384⟩,⟨(R u127 Z3294 127),(R (R Z6914 u70 70) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z696,(R (R Z4744 u76 76) u106 106),Z7761,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5274 u36 36) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6034 u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3524,(R Z7057 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z917,(R Z4919 u76 76),Z917,Z917⟩,⟨Z1871,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2927 49),(R Z6566 u58 58),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3726,(R Z7187 u58 58),Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37265 ok37265)
