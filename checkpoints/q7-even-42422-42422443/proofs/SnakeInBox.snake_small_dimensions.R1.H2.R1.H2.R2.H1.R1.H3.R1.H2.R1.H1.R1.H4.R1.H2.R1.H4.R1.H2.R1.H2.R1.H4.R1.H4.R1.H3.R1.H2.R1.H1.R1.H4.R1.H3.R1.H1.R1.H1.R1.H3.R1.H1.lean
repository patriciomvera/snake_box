import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s31161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473689) (lf 1062930883168043028) (lf 57349)) (node (lf 1564833) (lf 1135014320964337722) (lf 1564833) (lf 1564833)) (node (lf 13893165191) (lf 117660629778496) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 5369225264) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3260747) (lf 7748515306650433257508) (lf 1138699)) (node (lf 7046750245) (lf 123154966773776) (lf 7046750245) (lf 7046750245)) (node (lf 6510223377) (lf 9298167932724164952142) (lf 6510223377) (lf 6510223377)) (node (lf 62129722695729) (lf 1004423676739420234) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570207763) (lf 3539321) (lf 101162049536048) (lf 5570207763)) (node (lf 35737416622097) (lf 8265096191712208519192) (lf 35737416622097) (lf 35737416622097)) (node (lf 16577650887) (lf 105012488110088) (lf 16577650887) (lf 16577650887)) (node (lf 70926621122665) (lf 6789149491433807593480) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101715094446217) (lf 981891931620196380) (lf 990899677141106756) (lf 101715094446217)) (node (lf 1116998273120780440) (lf 1008908577555300396) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 121510733455517) (lf 860280998322323492) (lf 121510733455517) (lf 121510733455517)) (node (lf 974943) (lf 945832893065068556) (lf 974943) (lf 974943)))) (node (node (node (lf 1597587) (lf 3309861) (lf 990873288056635412) (lf 1597587)) (node (lf 6509830173) (lf 1008919579315667022) (lf 6509830173) (lf 6509830173)) (node (lf 1053955576127045770) (lf 136353804124246) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 1099000916571226162) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 3342675) (lf 9003001990056021557284) (lf 24740957921293)) (node (lf 7046897673) (lf 8265096187314162008080) (lf 7046897673) (lf 7046897673)) (node (lf 120410819158163) (lf 8855446079352376918102) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255332403) (lf 129757338239056) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182728842672787832836) (lf 1335363) (lf 1098989367538040880) (lf 10182728842672787832836)) (node (lf 11289920813158002606098) (lf 7822203199355556839452) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2040033) (lf 1004400582834143244) (lf 2040033) (lf 2040033)) (node (lf 8389615731) (lf 7453313342881852227592) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 119857706909740) (lf 990902975675990090) (lf 12550643867)) (node (lf 16980074653) (lf 981901273039798316) (lf 16980074653) (lf 16980074653)) (node (lf 1843423) (lf 105014366961700) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 882782499758440460) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13221568645) (lf 3326259) (lf 747687703466000420) (lf 13221568645)) (node (lf 15101075617) (lf 1008926176385433690) (lf 15101075617) (lf 15101075617)) (node (lf 7315628113) (lf 8855301948771138011194) (lf 7315628113) (lf 7315628113)) (node (lf 8389533805) (lf 122608700489796) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301723147) (lf 3408225) (lf 882796793409601574) (lf 5301723147)) (node (lf 24741897609229) (lf 7895909108658213191704) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 129755190755423) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329300565) (lf 1098999263142862940) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 954848893111279748) (lf 981891930814890000) (lf 9003001997752602951730) (lf 954848893111279748)) (node (lf 101717107957927) (lf 8265105201110486532124) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 76972794044428) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 7748299120674179547148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164982626875768844) (lf 1080971124630487086) (lf 1098993765584797778) (lf 10478164982626875768844)) (node (lf 1581121) (lf 1135043453861691436) (lf 1581121) (lf 1581121)) (node (lf 843811) (lf 1099000915631702052) (lf 843811) (lf 843811)) (node (lf 17249050849) (lf 8117513225325939146764) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 90165322580004) (lf 13355786375)) (node (lf 15302172834) (lf 9664036880) (lf 15302172834) (lf 15302172834)) (node (lf 131405532717255) (lf 9150593972437638709312) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 108858027147334) (lf 7449731119) (lf 7449731119))) (node (node (lf 44533509398541) (lf 3408241) (lf 8117477213021594533930) (lf 44533509398541)) (node (lf 96218744414351) (lf 105563317338136) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482325) (lf 1004403881100640264) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982748884) (lf 8707493781512778776584) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 31337759301653) (lf 963859940656201752) (lf 1062950674377801784) (lf 31337759301653)) (node (lf 66524816023607) (lf 12214255660) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869853) (lf 1004411578487455764) (lf 6241869853) (lf 6241869853)) (node (lf 141304224653533) (lf 747674507178983436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270359) (lf 16913031292) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 9298023799943902789678) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 122606955397162) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 8117306064141126238228) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 7748461254658811691028) (lf 1138821)) (node (lf 1564827) (lf 963877535526600768) (lf 1564827) (lf 1564827)) (node (lf 1630405) (lf 116562057658446) (lf 1630405) (lf 1630405)) (node (lf 7986815079) (lf 122610311200816) (lf 7986815079) (lf 7986815079))) (node (node (lf 9597722763) (lf 3359055) (lf 9002893903664964468772) (lf 9597722763)) (node (lf 3825524745) (lf 8264961079325340647440) (lf 3825524745) (lf 3825524745)) (node (lf 1728595) (lf 8855401042256591503444) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184944) (lf 1062960569982378058) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 12013707411) (lf 3391869) (lf 107757508788272) (lf 12013707411)) (node (lf 3288702993) (lf 9298122867041077215256) (lf 3288702993) (lf 3288702993)) (node (lf 135804116164759) (lf 1062972116733624328) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259515448) (lf 765686706665242632) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805780617) (lf 95668450738220) (lf 1098986069003403332) (lf 10805780617)) (node (lf 11585104751532957909018) (lf 981890277923356716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218653) (lf 860285396368900132) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 1098955282677366796) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 8117513229723985657876) (lf 1409359877)) (node (lf 4362346513) (lf 963886879429279828) (lf 4362346513) (lf 4362346513)) (node (lf 6241787979) (lf 136354072559706) (lf 6241787979) (lf 6241787979)) (node (lf 7181262891) (lf 101161445752888) (lf 7181262891) (lf 7181262891))) (node (node (lf 80999653353768227677749252) (lf 3408215) (lf 765703199339659302) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 9150548910053085855760) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043744303020015894674) (lf 9298276023513268551766) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662547) (lf 1004423677276291154) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981046450943836164) (lf 89619861700624) (lf 129749620490288) (lf 10182981046450943836164)) (node (lf 133602945163411) (lf 131951865233436) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 1004410478438940684) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 882780300735184904) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627467) (lf 131952334995500) (lf 990907372917112912) (lf 12550627467)) (node (lf 138551351525532) (lf 1135023662652096556) (lf 138551351525532) (lf 138551351525532)) (node (lf 1843297) (lf 945846088077295652) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 9002902897670079692812) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 765702099828031524) (lf 11074183301)) (node (lf 319523) (lf 1080987068958376032) (lf 319523) (lf 319523)) (node (lf 6241689613) (lf 8265069192104676802624) (lf 6241689613) (lf 6241689613)) (node (lf 8389500973) (lf 1004423676336767044) (lf 8389500973) (lf 8389500973))) (node (node (lf 9731956871) (lf 3514795) (lf 9002956955159259398182) (lf 9731956871)) (node (lf 59926672416805) (lf 819738698689380376) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308438262509879316) (lf 1004384089891045384) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936103172250566740) (lf 134153237332072) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5838921751) (lf 1080971122617221136) (lf 8117450199120411656248) (lf 5838921751)) (node (lf 135802102669463) (lf 9298140883638609985564) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675162) (lf 1098955282677751820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 9002677717688710758412) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832345243) (lf 13087801408) (lf 14832345243) (lf 14832345243)) (node (lf 96718788228421268019740704) (lf 113261375242286) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990885) (lf 860288695038050342) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 8707854071681992327180) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 1062939679261065252) (lf 13355901063)) (node (lf 3691372583) (lf 1080943082922672144) (lf 3691372583) (lf 3691372583)) (node (lf 1071978770998051014) (lf 9298276011418640646208) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194319) (lf 1004423676470984774) (lf 16175194319) (lf 16175194319))) (node (node (lf 82209907429036952849072136) (lf 3506545) (lf 8707809052178392956970) (lf 82209907429036952849072136)) (node (lf 855780147877691534) (lf 123155503644696) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416725) (lf 891817738707189768) (lf 16443416725) (lf 16443416725)) (node (lf 7986667575) (lf 9002677715489687502856) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330320810210796666888) (lf 1080971123154092056) (lf 7748542345840383574084) (lf 10330320810210796666888)) (node (lf 4362543129) (lf 14227767340) (lf 4362543129) (lf 4362543129)) (node (lf 53332555767837) (lf 122605479264276) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549869) (lf 6789167508031340363788) (lf 16980549869) (lf 16980549869))) (node (node (lf 221207) (lf 954870335600754742) (lf 221207) (lf 221207)) (node (lf 11953940565910645915652) (lf 8043735274921919152174) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 945849386612178986) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 747678905225494548) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 8117450179329202356244) (lf 1138823)) (node (lf 1826967) (lf 1080971125838446656) (lf 1826967) (lf 1826967)) (node (lf 13289160840) (lf 119860995244116) (lf 13289160840) (lf 13289160840)) (node (lf 16040911047) (lf 129757338239024) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3178833) (lf 990882084149657636) (lf 11476787339)) (node (lf 3288637449) (lf 8855301925681393827856) (lf 3288637449) (lf 3288637449)) (node (lf 102158438020456222141603906) (lf 9298140914424935563348) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541484) (lf 115455096930384) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013756563) (lf 3539325) (lf 1062957271447273520) (lf 12013756563)) (node (lf 62125695672337) (lf 10469343260) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950551) (lf 666609717040283660) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554745) (lf 882780298319101960) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269787) (lf 107214597963820) (lf 9003002008747719229510) (lf 1269787)) (node (lf 16845856947) (lf 1135012667535654956) (lf 16845856947) (lf 16845856947)) (node (lf 1135030266232520860) (lf 882810541331480612) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 8117396131735627300876) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483134469) (lf 3506477) (lf 1062930883168501780) (lf 2483134469)) (node (lf 10805813393) (lf 1008922877850550356) (lf 10805813393) (lf 10805813393)) (node (lf 7315480645) (lf 138554572243056) (lf 7315480645) (lf 7315480645)) (node (lf 15906726059) (lf 1062972119954849848) (lf 15906726059) (lf 15906726059))) (node (node (lf 702640716170477700) (lf 3359067) (lf 882796790993518630) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 8855446040869469945872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 9150666047623862812768) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 1098993765584724050) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321931657349) (lf 13087408144) (lf 1098993765584617520) (lf 86321931657349)) (node (lf 1089971177395601554) (lf 8855301932278463594524) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357961242) (lf 1004413776973873164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 74773770665992) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 878301994572759086) (lf 120953259130960) (lf 1286173)) (node (lf 532543) (lf 1008926169741606956) (lf 532543) (lf 532543)) (node (lf 106390194929471084095471648) (lf 1004423674189283364) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 909804097522712588) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1006706695) (lf 3506491) (lf 765702103586127908) (lf 1006706695)) (node (lf 1368227) (lf 83572547584016) (lf 1368227) (lf 1368227)) (node (lf 12249124504285802479628) (lf 9298113881832055013440) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1135039063399416036) (lf 1062957277017636932) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706443) (lf 3260771) (lf 828755793683021866) (lf 13892706443)) (node (lf 11068532859376786292748) (lf 963853888912719896) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916693) (lf 860278797419986952) (lf 14295916693) (lf 14295916693)) (node (lf 139104933028069) (lf 5460866824533992112136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 107212584615960) (lf 909828285167910968) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 837765192095219756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 1004392886789505044) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025498824900700) (lf 6789140486433576091660) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 121506840682637) (lf 14631329882) (lf 121506840682637) (lf 121506840682637)) (node (lf 1597507) (lf 123156980039726) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 1004413778718703654) (lf 1990887) (lf 1990887)) (node (lf 9482761497348356702400) (lf 9003074034455920082956) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1677795333) (lf 3211591) (lf 7453313358275015016484) (lf 1677795333)) (node (lf 819750800901554310) (lf 7895990169053459496976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092016033906830) (lf 8855392031758801862734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 1062972120894373958) (lf 16040911055) (lf 16040911055))) (node (node (lf 720655664502898824) (lf 3309941) (lf 97861903990832) (lf 720655664502898824)) (node (lf 8781505959233624260750) (lf 7822239225953552613400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002017000365523092) (lf 1004413776705437704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 6789140484234552836104) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345582600) (lf 10940022812) (lf 9002920942854914785348) (lf 10330428900450345582600)) (node (lf 106115288719513) (lf 16107044908) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389369941) (lf 105013293416468) (lf 8389369941) (lf 8389369941)) (node (lf 1056891) (lf 765688909446594572) (lf 1056891) (lf 1056891))) (node (node (lf 188431) (lf 1080971125167358006) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 8265123225404600696878) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 122607894986800) (lf 7852564549) (lf 7852564549)) (node (lf 3522833) (lf 765693303735009300) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 7748542319452104507412) (lf 1204363)) (node (lf 1318945) (lf 954876383787122766) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 138552693194836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 122607492530226) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3162451) (lf 8117513238520078680100) (lf 13624500363)) (node (lf 7046733833) (lf 8265069165716397735952) (lf 7046733833) (lf 7046733833)) (node (lf 102158438020456222074355730) (lf 8265123247394833252438) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17181843692) (lf 12818645072) (lf 17181843692) (lf 17181843692))) (node (node (lf 1220629) (lf 3441023) (lf 945866977925742640) (lf 1220629)) (node (lf 62126769446929) (lf 1008892084880769052) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711868569) (lf 1004392886252634124) (lf 16711868569) (lf 16711868569)) (node (lf 16712114361) (lf 990866690986606600) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107144219) (lf 113260637044780) (lf 1062960569982255178) (lf 6107144219)) (node (lf 102816351084699) (lf 1080977167783411756) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1004411579561197604) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 7453367388276404027404) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630814725) (lf 3457327) (lf 747687701318516772) (lf 4630814725)) (node (lf 12953329817) (lf 1008923975214694486) (lf 12953329817) (lf 12953329817)) (node (lf 7315480589) (lf 8265069186607118663734) (lf 7315480589) (lf 7315480589)) (node (lf 16846250155) (lf 909834889686761540) (lf 16846250155) (lf 16846250155))) (node (node (lf 85771571798148) (lf 3490139) (lf 1062940778772693030) (lf 85771571798148)) (node (lf 8633913991695749628042) (lf 9298239956233342550032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 107764958093380) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 122610311299164) (lf 2007157) (lf 2007157))) (node (node (lf 7822122132367603810436) (lf 927831143100301328) (lf 129749620686896) (lf 7822122132367603810436)) (node (lf 31339772796967) (lf 8855364982673246896156) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 1004418175020449804) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 6051198665889813790732) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 954870335063883822) (lf 134148204068944) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 1117015860944044076) (lf 1581247) (lf 1581247)) (node (lf 1153045214564941984) (lf 1062939679261450276) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 990868890010124300) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 828752495148138532) (lf 4765048839)) (node (lf 3020201989) (lf 85771570872336) (lf 3020201989) (lf 3020201989)) (node (lf 61028197556295) (lf 9298122889031309770816) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554573168868) (lf 1099000917779185732) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 990885382684278826) (lf 7600842263877932630150)) (node (lf 61026049777679) (lf 1116976278525018136) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319301) (lf 74773166424072) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982863588) (lf 6789032397843495747592) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429905047) (lf 878301993096364056) (lf 1062950674377605176) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 963865983540641836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 122605479002132) (lf 6241869909) (lf 6241869909)) (node (lf 16980599005) (lf 8117306059743079727116) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832345237) (lf 16643981347) (lf 14832345237) (lf 14832345237)) (node (lf 680003) (lf 7822284274044454305838) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 105014501376038) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 6789140490831622602772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907717) (lf 3342663) (lf 8707691955289546227748) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 113259361976336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 9298122896727891165262) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 122609103142986) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170760) (lf 3408249) (lf 909828284765110320) (lf 87970662170760)) (node (lf 62125695688749) (lf 7896134288639582126104) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248573974) (lf 945830694914506760) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781943) (lf 738665112659066888) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 878307490923020316) (lf 1098986069003206724) (lf 101715094462601)) (node (lf 105565532897432) (lf 954863182198259756) (lf 105565532897432) (lf 105565532897432)) (node (lf 123709890978005) (lf 1098959680724262932) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007735) (lf 828739301008605196) (lf 1007735) (lf 1007735))) (node (node (lf 86441664369572614215221262) (lf 927848738104918074) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 136351656640566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 122608834625584) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 81369229557780) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 1098959680723877908) (lf 155653)) (node (lf 1826977) (lf 927848738507571264) (lf 1826977) (lf 1826977)) (node (lf 14430036103) (lf 123158187999296) (lf 14430036103) (lf 14430036103)) (node (lf 1099008066820014244) (lf 6375997488) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 2885787659) (lf 3375437) (lf 8117450188125295378468) (lf 2885787659)) (node (lf 3825606695) (lf 131951059927056) (lf 3825606695) (lf 3825606695)) (node (lf 7583965201) (lf 9150666037728258162766) (lf 7583965201) (lf 7583965201)) (node (lf 62129722499121) (lf 111063493050442) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570453523) (lf 3187075) (lf 1062950674377408560) (lf 5570453523)) (node (lf 62126769446959) (lf 8043744270026546003992) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430036119) (lf 74773770788872) (lf 14430036119) (lf 14430036119)) (node (lf 66528306077753) (lf 7231871349203642138632) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876937) (lf 1008895937198424092) (lf 8707854102468317904964) (lf 10268876937)) (node (lf 136352328261784) (lf 927847081589604396) (lf 136352328261784) (lf 136352328261784)) (node (lf 139103053766813) (lf 105014366699556) (lf 139103053766813) (lf 139103053766813)) (node (lf 909407) (lf 990868890009862156) (lf 909407) (lf 909407)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 81370840432660) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 1080977171206242382) (lf 2214797329) (lf 2214797329)) (node (lf 1053962173196812426) (lf 138552827412566) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449976939) (lf 1004410481391730744) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946296333) (lf 3375445) (lf 1062939679261524004) (lf 1946296333)) (node (lf 10920724719606016802824) (lf 8855391997673941401616) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 133605361377491) (lf 9150593984532266614870) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 134148203995216) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980732527781374738436) (lf 117660831105059) (lf 115454224498736) (lf 83418980732527781374738436)) (node (lf 11289920815357025861650) (lf 105563585773596) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843353) (lf 1004403881369075724) (lf 1843353) (lf 1843353)) (node (lf 8389615723) (lf 828737103596027912) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 119859854393388) (lf 8707854105766852788298) (lf 14698127515)) (node (lf 16980123805) (lf 1008922871206674476) (lf 16980123805) (lf 16980123805)) (node (lf 1827035) (lf 90166329475108) (lf 1827035) (lf 1827035)) (node (lf 1827007) (lf 8707745985290935238668) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 747687705076613156) (lf 10000375941)) (node (lf 8265006124671490523280) (lf 1080983770423492698) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6241787917) (lf 8043735281518988918842) (lf 6241787917) (lf 6241787917)) (node (lf 68727060930605) (lf 945863680263340100) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301723143) (lf 3440993) (lf 9002893904764476096550) (lf 5301723143)) (node (lf 59926403964965) (lf 8264843990133075312664) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 630578720997998600) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389332) (lf 1099000919389798492) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237015) (lf 1008895936393117712) (lf 7453367412465659838520) (lf 1237015)) (node (lf 101717107957911) (lf 8855401011470265925660) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 122604942589964) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 8117234002149041668108) (lf 2072701) (lf 2072701))) (node (node (lf 10537361557) (lf 12215148598) (lf 9003074078436385194076) (lf 10537361557)) (node (lf 11806208975238511067168) (lf 100067235512366) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 106994141370981130044981282) (lf 105014500917286) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 945832894541742092) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 945846087204601892) (lf 11208351879)) (node (lf 125355399856260) (lf 864770297587662864) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813078204559) (lf 9298167925027583557696) (lf 113813078204559) (lf 113813078204559)) (node (lf 110620845065368920025317422) (lf 122608834707526) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44533509398537) (lf 3441009) (lf 93465468338218) (lf 44533509398537)) (node (lf 131403384971431) (lf 116558433779736) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832803989) (lf 882810539452432392) (lf 14832803989) (lf 14832803989)) (node (lf 8121147479) (lf 6051198663690790535176) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 963877532842246168) (lf 7453376426261984362564) (lf 18143619751945)) (node (lf 3825655833) (lf 12482723884) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605853) (lf 909808494965243924) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050861) (lf 747674510937079820) (lf 17249050861) (lf 17249050861))) (node (node (lf 270351) (lf 878304194132918326) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 7822347324439237607470) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 882810541734133802) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 738671709728833556) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 9002839851673342902292) (lf 1204357)) (node (lf 1826971) (lf 981891934036115520) (lf 1826971) (lf 1826971)) (node (lf 13356277897) (lf 123159127523406) (lf 13356277897) (lf 13356277897)) (node (lf 7047274567) (lf 12818645040) (lf 7047274567) (lf 7047274567))) (node (node (lf 10403029131) (lf 3408207) (lf 909817290051633188) (lf 10403029131)) (node (lf 7046897703) (lf 7600923328666862616592) (lf 7046897703) (lf 7046897703)) (node (lf 50033618231379) (lf 9150548947436481200212) (lf 50033618231379) (lf 50033618231379)) (node (lf 111225898279995991998988336) (lf 1062972121162809418) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14161191059) (lf 3416479) (lf 945863679390810160) (lf 14161191059)) (node (lf 7583703085) (lf 8855446045267516456984) (lf 7583703085) (lf 7583703085)) (node (lf 9076798001593970114710) (lf 1098983321566609416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259417144) (lf 8707628889501600137224) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416458905) (lf 107214061027372) (lf 9003074065242245660740) (lf 12416458905)) (node (lf 11585104751532957843482) (lf 1008911876090232876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103053717661) (lf 1004400584444756004) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105583) (lf 7231952416195958210572) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 945837292588253204) (lf 2483101701)) (node (lf 6509830161) (lf 963886881576763476) (lf 6509830161) (lf 6509830161)) (node (lf 7315529803) (lf 131956428636256) (lf 7315529803) (lf 7315529803)) (node (lf 16040960235) (lf 122607895183416) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720907) (lf 3424599) (lf 8707628905994274553894) (lf 86321394720907)) (node (lf 58827026571307) (lf 8265123208911926280208) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929188018558074372242) (lf 8855446081551400173658) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 115455701016658) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981046451145187332) (lf 107212047745040) (lf 134148203872304) (lf 10182981046451145187332)) (node (lf 133603213598867) (lf 136349911810076) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 891789698409218060) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 909801896888844296) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698111115) (lf 138549404860460) (lf 115455700910160) (lf 14698111115)) (node (lf 138551351525532) (lf 1008923970718318636) (lf 138551351525532) (lf 138551351525532)) (node (lf 12987084341976450695248) (lf 1004418176631062564) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067569) (lf 909804095912099852) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 6789167521225479897124) (lf 13221666949)) (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 7315431437) (lf 8855365002464456196160) (lf 7315431437) (lf 7315431437)) (node (lf 139104396091627) (lf 107764958167108) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745239183) (lf 3539297) (lf 9003001991155533185062) (lf 11745239183)) (node (lf 59926672416781) (lf 864774695634173976) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832804051) (lf 860277697908342792) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028083) (lf 134148204068959) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893331) (lf 1135014318145765392) (lf 882806689014251576) (lf 10268893331)) (node (lf 100617327796375) (lf 8855446047466539712540) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1099000914021089292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 6125057699778824273932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521223348365) (lf 13826023502) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526433) (lf 116559910174766) (lf 12953526433) (lf 12953526433)) (node (lf 1876163) (lf 1004403883113906214) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 9003001976861882023948) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1098968476816900132) (lf 13356032135)) (node (lf 6912598055) (lf 1134986279256424464) (lf 6912598055) (lf 6912598055)) (node (lf 999912930287337614) (lf 7896161339924160348238) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194287) (lf 108858631249990) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907429036952849055752) (lf 3539313) (lf 8707854088174666743850) (lf 82209907429036952849055752)) (node (lf 1071961176664260774) (lf 131951596797976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206597) (lf 891787499385962504) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 6125057697579801018376) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428900450345598996) (lf 1116999920173121560) (lf 8117477227315245695044) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 14362001452) (lf 8120705081) (lf 8120705081)) (node (lf 8389402717) (lf 945837291984273428) (lf 8389402717) (lf 8389402717)) (node (lf 16980549853) (lf 7231889365801174908940) (lf 16980549853) (lf 16980549853))) (node (node (lf 221199) (lf 963877534855512118) (lf 221199) (lf 221199)) (node (lf 15369674949) (lf 8265096203806836424750) (lf 15369674949) (lf 15369674949)) (node (lf 7047258149) (lf 1062972119015325738) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 7231871355800711905300) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 8707745989688981749780) (lf 1204359)) (node (lf 1564815) (lf 1116999922857476160) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 134155384815664) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3211601) (lf 90166933454884) (lf 13624270987)) (node (lf 7046832165) (lf 7822347307946563190800) (lf 7046832165) (lf 7046832165)) (node (lf 102157552558725185994768402) (lf 8855446078252865290324) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175186156) (lf 122609640030288) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161240211) (lf 3359103) (lf 1098986069003108400) (lf 14161240211)) (node (lf 4362477585) (lf 864776894657429532) (lf 4362477585) (lf 4362477585)) (node (lf 15101255833) (lf 1004384090159480844) (lf 15101255833) (lf 15101255833)) (node (lf 16712130745) (lf 909801896485978120) (lf 16712130745) (lf 16712130745))) (node (node (lf 1946378259) (lf 107214866432044) (lf 945866977925791818) (lf 1946378259)) (node (lf 12550758555) (lf 954876376337989676) (lf 12550758555) (lf 12550758555)) (node (lf 1135028616763703452) (lf 882795693293994020) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056431) (lf 828739304229896204) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 1098959680724336660) (lf 4630618117)) (node (lf 12953329821) (lf 1080980471888609364) (lf 12953329821) (lf 12953329821)) (node (lf 5033730061) (lf 138555109113976) (lf 5033730061) (lf 5033730061)) (node (lf 16040943819) (lf 1099000916973879352) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174300680324) (lf 3391835) (lf 891803990382477350) (lf 79174300680324)) (node (lf 1053944579064422562) (lf 9150593946049359642640) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995625029) (lf 105012756471820) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 1099000918718709842) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525703317) (lf 878301992559493136) (lf 120953259130928) (lf 117108525703317)) (node (lf 1089973376418857106) (lf 9298023790048298139676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 104576584825608357357895706) (lf 76972189941772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 990866691792273416) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237069845) (lf 878304193596047406) (lf 1062970465587003472) (lf 51129237069845)) (node (lf 516155) (lf 1080983764853276716) (lf 516155) (lf 516155)) (node (lf 12987084341976450596896) (lf 105014367158308) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034785) (lf 8707773006888699510796) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 8707628904894762926116) (lf 4764803079)) (node (lf 1400995) (lf 8264825971336519286800) (lf 1400995) (lf 1400995)) (node (lf 12249124504285802430476) (lf 8043744292016778559552) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 131957302051044) (lf 1062957271447494724) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11745222791) (lf 3309923) (lf 882798990016774186) (lf 11745222791)) (node (lf 11068532859376786243596) (lf 981868287690637336) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510330785989) (lf 1004393985495842824) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641205973) (lf 6051162634893771505672) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642899) (lf 878297595049787416) (lf 8117477220718175928376) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 864786790262095916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 860278798225293332) (lf 6510321755) (lf 6510321755)) (node (lf 16980599029) (lf 7231862344203410636812) (lf 16980599029) (lf 16980599029))) (node (node (lf 14832378013) (lf 15033983072) (lf 14832378013) (lf 14832378013)) (node (lf 565315) (lf 131953073193006) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 122606687223846) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 6125057704176870785044) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1677860873) (lf 3227975) (lf 828752496758816804) (lf 1677860873)) (node (lf 1035927981531652258) (lf 8855220860888101011472) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6510223439) (lf 8043744299713359953998) (lf 6510223439) (lf 6510223439)) (node (lf 16040911023) (lf 1098987168514957382) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3342709) (lf 97863514603568) (lf 720655664502898824)) (node (lf 3288719405) (lf 8265006119719660945432) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 74773166686216) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 7453223270889304653832) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 13087506460) (lf 990899676335702084) (lf 84122774184073)) (node (lf 136902151184567) (lf 16643981356) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 81370840555540) (lf 6241820701) (lf 6241820701)) (node (lf 1056887) (lf 8707628891700623392780) (lf 1056887) (lf 1056887))) (node (node (lf 778263) (lf 1116999922186387510) (lf 778263) (lf 778263)) (node (lf 56630151012359) (lf 105565330604086) (lf 56630151012359) (lf 56630151012359)) (node (lf 7852564517) (lf 107764957872176) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 8707628896098669903892) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335435) (lf 3178789) (lf 8117477200926966628372) (lf 1335435)) (node (lf 2214830105) (lf 963883583041880142) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 119861129461846) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121032807) (lf 1004418177570586674) (lf 8121032807) (lf 8121032807))) (node (node (lf 7453250302387237781643) (lf 3195219) (lf 9002956954059747770404) (lf 7453250302387237781643)) (node (lf 3825606665) (lf 8855364976076177129488) (lf 3825606665) (lf 3825606665)) (node (lf 120410953392339) (lf 8855419057754612645974) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 6980100176) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 3473791) (lf 990902974870536240) (lf 15944596496403)) (node (lf 1466419) (lf 1080949679992438812) (lf 1466419) (lf 1466419)) (node (lf 1843413) (lf 1004393985764278284) (lf 1843413) (lf 1843413)) (node (lf 17249018041) (lf 74773770403848) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107389979) (lf 113262784528428) (lf 1098989367538090058) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1117005965339246636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 909832139095752740) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 882782498147827724) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 15100813465) (lf 1008923977362178134) (lf 15100813465) (lf 15100813465)) (node (lf 6241787973) (lf 8265096208204882935862) (lf 6241787973) (lf 6241787973)) (node (lf 15772246187) (lf 909834883244310596) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3539291) (lf 1098969576328527910) (lf 1171471)) (node (lf 26941055131685) (lf 702645107706527768) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 122608834625599) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306159701) (lf 1062970471157170268) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 954848893111279762) (lf 927848735286345744) (lf 134148204068912) (lf 954848893111279762)) (node (lf 93696104730989123407855654) (lf 8265096193911231774748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 990896930777956364) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 6272559594774731063308) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164982626875818004) (lf 963877534318641198) (lf 1099008059235991632) (lf 10478164982626875818004)) (node (lf 1564859) (lf 1135030259721961516) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 1062972118612672548) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 76972793921548) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 882795691481890852) (lf 9597689991)) (node (lf 6778363941) (lf 7822122127965194256400) (lf 6778363941) (lf 6778363941)) (node (lf 43435743043599) (lf 8265123235300205346880) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 909835982755938374) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3211631) (lf 93465468076074) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 1134990677302935576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 117112149942421) (lf 122604673695752) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982863572) (lf 7453115184498247565320) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7896026202252887867526) (lf 878307490654584856) (lf 9002956965054864048184) (lf 7896026202252887867526)) (node (lf 1515577) (lf 1008901980485435436) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 1004403881905946644) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 738667311682322444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14832345229) (lf 16644333688) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 7896071250339426730030) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1062972118746890278) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 7231862348601457147924) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10268778629) (lf 3162443) (lf 9002839860469435924516) (lf 10268778629)) (node (lf 3288653861) (lf 116557896908816) (lf 3288653861) (lf 3288653861)) (node (lf 53331750412305) (lf 8265123242996786741326) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 945866978798223434) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 87970662154376) (lf 3424633) (lf 101160438923312) (lf 87970662154376)) (node (lf 4362477615) (lf 8265069170114444247064) (lf 4362477615) (lf 4362477615)) (node (lf 14430134471) (lf 1004418174752014344) (lf 14430134471) (lf 14430134471)) (node (lf 16577650871) (lf 8707601867903835865096) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 927848736091652124) (lf 8117513256112264724548) (lf 10268893321)) (node (lf 136352328261814) (lf 963870381587218476) (lf 136352328261814) (lf 136352328261814)) (node (lf 139103322218715) (lf 1099000914557960212) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 882782497342357516) (lf 1007727) (lf 1007727))) (node (node (lf 1319067) (lf 963877535123947578) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 116560715481146) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 111063492804656) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 945837291111579668) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 7231952420594004721684) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 954870336271843392) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 131954281152576) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 122609640030256) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3391821) (lf 882795693897973796) (lf 2885804043)) (node (lf 3288653833) (lf 136349106503696) (lf 3288653833) (lf 3288653833)) (node (lf 62128917192721) (lf 8043744303011894837332) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 111057654505546) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 3219847) (lf 1098979471933243440) (lf 10134659219)) (node (lf 62125695688721) (lf 8265105198911463276568) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577650839) (lf 1062954524547579912) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259515496) (lf 747672311913824264) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416393365) (lf 1080971123422527516) (lf 9003002007648207601732) (lf 12416393365)) (node (lf 1531963) (lf 954868679756480556) (lf 1531963) (lf 1531963)) (node (lf 139103322218709) (lf 90166329212964) (lf 139103322218709) (lf 139103322218709)) (node (lf 115457138689183988937637950) (lf 76972793659404) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3424553) (lf 1062930883168305172) (lf 1089541)) (node (lf 4362346521) (lf 1080977173353726030) (lf 4362346521) (lf 4362346521)) (node (lf 8634058124478159274122) (lf 123159932829786) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 1004411580903374904) (lf 7315742795) (lf 7315742795))) (node (node (lf 3020038157) (lf 3539285) (lf 1098968476817358884) (lf 3020038157)) (node (lf 10920940896786177097736) (lf 8265105194513416765456) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 120410953375891) (lf 9298167937122211463254) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896691) (lf 134155384815696) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046451145187346) (lf 878285499884830736) (lf 120952453726256) (lf 10182981046451145187346)) (node (lf 102816619585683) (lf 116558702215196) (lf 102816619585683) (lf 102816619585683)) (node (lf 2039961) (lf 882810539720867852) (lf 2039961) (lf 2039961)) (node (lf 8389615707) (lf 8117396129536604045320) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 123156241842220) (lf 9003002010946742485066) (lf 12550627475)) (node (lf 12886425756) (lf 1080980466318344236) (lf 12886425756) (lf 12886425756)) (node (lf 1827031) (lf 122606553006116) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 9002893890470824935436) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11074117765) (lf 3424567) (lf 8707610890496253411364) (lf 11074117765)) (node (lf 1335331) (lf 1135026965952036954) (lf 1335331) (lf 1335331)) (node (lf 7315529741) (lf 8265105217603160948794) (lf 7315529741) (lf 7315529741)) (node (lf 7584194605) (lf 1004418178778546244) (lf 7584194605) (lf 7584194605))) (node (node (lf 5301985295) (lf 3473761) (lf 909818391173873702) (lf 5301985295)) (node (lf 59926403964941) (lf 783709901133545496) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135043605) (lf 1004379691844468744) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 129749620686943) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3691192343) (lf 1008913528579162128) (lf 882806687403638840) (lf 3691192343)) (node (lf 101717107859607) (lf 9150548916650155622428) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 1062926485121916940) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 666609717644263436) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361549) (lf 13087719478) (lf 10537361549) (lf 10537361549)) (node (lf 11806492703664705568800) (lf 102266258800686) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 122606686961702) (lf 1892581) (lf 1892581)) (node (lf 17249018097) (lf 9002956940865608237068) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 990882084149395492) (lf 13355835527)) (node (lf 125355399856260) (lf 954842291477250064) (lf 125355399856260) (lf 125355399856260)) (node (lf 131405532717199) (lf 9150666030031676768320) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194347) (lf 1004418178912763974) (lf 16175194347) (lf 16175194347))) (node (node (lf 82208726765350394861289480) (lf 3457393) (lf 1062942977796210730) (lf 82208726765350394861289480)) (node (lf 131403384971407) (lf 117657945423896) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416773) (lf 882780300131205128) (lf 16443416773) (lf 16443416773)) (node (lf 8121147447) (lf 666607514862911496) (lf 8121147447) (lf 8121147447))) (node (node (lf 31338296188949) (lf 1008895936929988632) (lf 9002902928456405270596) (lf 31338296188949)) (node (lf 8120639543) (lf 12885426220) (lf 8120639543) (lf 8120639543)) (node (lf 6510321749) (lf 1004413777510744084) (lf 6510321749) (lf 6510321749)) (node (lf 17249050845) (lf 8707610877302113878028) (lf 17249050845) (lf 17249050845))) (node (node (lf 516129) (lf 878307492667850806) (lf 516129) (lf 516129)) (node (lf 6778691653) (lf 8043708253324154880046) (lf 6778691653) (lf 6778691653)) (node (lf 7315726437) (lf 882798991828877354) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 8707601874500905631764) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 7453367392674450538516) (lf 1335429)) (node (lf 1237135) (lf 1008913531800387648) (lf 1237135) (lf 1237135)) (node (lf 1630345) (lf 131955220676686) (lf 1630345) (lf 1630345)) (node (lf 7047274535) (lf 6980100144) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3457359) (lf 8117477209723059650596) (lf 11476770955)) (node (lf 7046750217) (lf 7896071233846752313360) (lf 7046750217) (lf 7046750217)) (node (lf 47834460741651) (lf 9298122900026426048596) (lf 47834460741651) (lf 47834460741651)) (node (lf 111225898279995991730552880) (lf 1098989367538212938) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013723795) (lf 3441021) (lf 990899676335603760) (lf 12013723795)) (node (lf 35737416605713) (lf 9150666008041444212760) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761493) (lf 1098953083654496264) (lf 1761493) (lf 1761493)) (node (lf 13872528070710125199416) (lf 801715503818473480) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416393353) (lf 1335340) (lf 909835981749305414) (lf 12416393353)) (node (lf 12550824107) (lf 1080969471201902636) (lf 12550824107) (lf 12550824107)) (node (lf 1135030266232520916) (lf 860288694903832612) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105567) (lf 7453313345080875483148) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630585349) (lf 3440941) (lf 9002956945263654748180) (lf 4630585349)) (node (lf 6510092321) (lf 981901280086278228) (lf 6510092321) (lf 6510092321)) (node (lf 5436432397) (lf 136354475212896) (lf 5436432397) (lf 5436432397)) (node (lf 16846266603) (lf 1004418177973239864) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321394720901) (lf 3490135) (lf 801731996492890150) (lf 86321394720901)) (node (lf 90068884532266470469812234) (lf 8855419019271705673744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206032956583854226) (lf 9150593986731289870426) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880275) (lf 1062964968028889170) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657363) (lf 878297594512916496) (lf 990907372917112880) (lf 86321931657363)) (node (lf 837769598262853778) (lf 7896071240443822080028) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626072694859) (lf 1004411577950584844) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255266907) (lf 909801898499457032) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698373275) (lf 11678277678) (lf 1062964968028782672) (lf 14698373275)) (node (lf 16912957596) (lf 1080981565829988396) (lf 16912957596) (lf 16912957596)) (node (lf 12986944728738600452128) (lf 990896932388569124) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067553) (lf 7748542315054057996300) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 7231889378995314442276) (lf 13221798021)) (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 7315628045) (lf 7896161332227578953792) (lf 7315628045) (lf 7315628045)) (node (lf 139104396091621) (lf 107759119622212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892722831) (lf 3162467) (lf 1062940778773151782) (lf 13892722831)) (node (lf 59926403915789) (lf 927825091356885016) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916741) (lf 738665112055087112) (lf 14295916741) (lf 14295916741)) (node (lf 136905641320661) (lf 1099008059235991647) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10268893319) (lf 878287699444989976) (lf 8707746009480191049784) (lf 10268893319)) (node (lf 135801968418983) (lf 9298167905236374257692) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 860277698713649172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 6272631652368769122316) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10805813397) (lf 14228676692) (lf 10805813397) (lf 10805813397)) (node (lf 17248559289) (lf 117659421818926) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 1004410480183771174) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 1062926485121990668) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122313) (lf 3342661) (lf 801730898994544676) (lf 1122313)) (node (lf 100617059360903) (lf 95667175669776) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998050958) (lf 8043735292514105196622) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943823) (lf 1062958376529264710) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 3178869) (lf 9003001993354556440618) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 136349643374616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 1004411577682149384) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 6272631650169745866760) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428896601853558792) (lf 1135014318682636312) (lf 909834883848290372) (lf 10330428896601853558792)) (node (lf 66524816023577) (lf 14630469676) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321693) (lf 990873288258060308) (lf 6510321693) (lf 6510321693)) (node (lf 16980484317) (lf 765688907835981836) (lf 16980484317) (lf 16980484317))) (node (node (lf 516123) (lf 981891933365026870) (lf 516123) (lf 516123)) (node (lf 14295801989) (lf 8265105211006091182126) (lf 14295801989) (lf 14295801989)) (node (lf 7852630117) (lf 122607492284464) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 7748380189865518874644) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 9002893894868871446548) (lf 1335431)) (node (lf 1826959) (lf 1135014321366990912) (lf 1826959) (lf 1826959)) (node (lf 6107553867) (lf 131955623329876) (lf 6107553867) (lf 6107553867)) (node (lf 16577781959) (lf 882803389875388466) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 3244369) (lf 1062939679261327396) (lf 11476885643)) (node (lf 3825508361) (lf 7896134284241535614992) (lf 3825508361) (lf 3825508361)) (node (lf 102158438002440724053245970) (lf 9150593983432754987092) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541484) (lf 120952655151184) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161436819) (lf 3383707) (lf 108858631045168) (lf 14161436819)) (node (lf 7583834161) (lf 927827290380140572) (lf 7583834161) (lf 7583834161)) (node (lf 2040023) (lf 860277698176778252) (lf 2040023) (lf 2040023)) (node (lf 17249018101) (lf 74772159791112) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946378251) (lf 105564055535660) (lf 990902974870585418) (lf 1946378251)) (node (lf 16845856939) (lf 963883575726948396) (lf 16845856939) (lf 16845856939)) (node (lf 1135030266232471708) (lf 1004410480049553444) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056415) (lf 8707691942095406694412) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 9003074038853966594068) (lf 2483200005)) (node (lf 15100813469) (lf 1135023667417153620) (lf 15100813469) (lf 15100813469)) (node (lf 7315628107) (lf 7822284278442500816950) (lf 7315628107) (lf 7315628107)) (node (lf 16040943787) (lf 891820484734795844) (lf 16040943787) (lf 16040943787))) (node (node (lf 85771571798154) (lf 3440987) (lf 91264834207782) (lf 85771571798154)) (node (lf 1053937981793255562) (lf 9298167898639304491024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045651) (lf 105014367084580) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 120959097700444) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670533) (lf 878304191582781456) (lf 1062970465587003440) (lf 117108525670533)) (node (lf 8929061901273685835922) (lf 7896134290838605381660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825607806998102042) (lf 122604942393356) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599003) (lf 8707854069482969071624) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521685) (lf 927837191689322542) (lf 1098999263142838352) (lf 51129505521685)) (node (lf 516151) (lf 1135026961187029036) (lf 516151) (lf 516151)) (node (lf 17248821469) (lf 90166933577764) (lf 17248821469) (lf 17248821469)) (node (lf 8658034753) (lf 9002920912068589207564) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 9002776810074652622884) (lf 2617368583)) (node (lf 1466531) (lf 8855121781696298680336) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 8265105220901695832128) (lf 1695823) (lf 1695823)) (node (lf 138554573168874) (lf 1062972120760156228) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13892706439) (lf 3342691) (lf 909820588183650346) (lf 13892706439)) (node (lf 1433647) (lf 1008889885857513496) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 860280996443275272) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461525) (lf 6124949611188743929864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 10939990040) (lf 990893079265935416) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 927837185984806956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 1004393986301149204) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180253) (lf 7453223273088327909388) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537312397) (lf 16107462768) (lf 10537312397) (lf 10537312397)) (node (lf 581699) (lf 136351119769646) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1004418176765280294) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 6272631656766815633428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9731907719) (lf 3260743) (lf 8117396144929766834212) (lf 9731907719)) (node (lf 1035923583015338118) (lf 100065222246416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7583965263) (lf 8265105228598277226574) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 1099000917913403462) (lf 16040714415) (lf 16040714415))) (node (node (lf 79724123619464) (lf 3252619) (lf 1062947375842476080) (lf 79724123619464)) (node (lf 35737416622125) (lf 8855301930079440338968) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 122604673957896) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 738665111048454152) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094462613) (lf 878301993364799516) (lf 107759119499332) (lf 101715094462613)) (node (lf 136901614297241) (lf 16912449580) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718556701) (lf 1062930883168428052) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 9002776796880513089548) (lf 1056879) (lf 1056879))) (node (node (lf 516111) (lf 1135014320695902262) (lf 516111) (lf 516111)) (node (lf 12027736550504854511682) (lf 116560447045686) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6778560549) (lf 107758515421232) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 828743699055116308) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597579) (lf 3227941) (lf 9002920916466635718676) (lf 1597579)) (node (lf 2214830097) (lf 981897981551394894) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 123159664394326) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121098345) (lf 105015306682418) (lf 8121098345) (lf 8121098345))) (node (node (lf 1155085) (lf 3227987) (lf 990882084955062308) (lf 1155085)) (node (lf 7046897713) (lf 9150512881256066826256) (lf 7046897713) (lf 7046897713)) (node (lf 133605092925651) (lf 9150566962934502342742) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 14966128720) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944596496389) (lf 3506559) (lf 111057654333488) (lf 15944596496389)) (node (lf 63225878470707) (lf 95667980976156) (lf 63225878470707) (lf 63225878470707)) (node (lf 2040021) (lf 105012756086796) (lf 2040021) (lf 2040021)) (node (lf 1153058410315284664) (lf 1062924286098276360) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 116561319460908) (lf 8117513259410799607882) (lf 10537361555)) (node (lf 12953542813) (lf 1135020364117164076) (lf 12953542813) (lf 12953542813)) (node (lf 778327) (lf 909817291058266148) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 7748515293456293724172) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000343173) (lf 3162419) (lf 7231871364596804927524) (lf 10000343173)) (node (lf 12953329809) (lf 1080981571400237142) (lf 12953329809) (lf 12953329809)) (node (lf 7315529797) (lf 8043744286519220420662) (lf 7315529797) (lf 7315529797)) (node (lf 9224444023324234301610) (lf 1004413780731969604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154255887) (lf 3318163) (lf 828753597881057318) (lf 3154255887)) (node (lf 26941055131661) (lf 85772107743256) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135158293) (lf 111063492976714) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 1062970465587028060) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954846693886673028) (lf 954870333050617872) (lf 1099008059235991600) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 9298113862040845713436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 990868890211549196) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 666609713886167052) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478164982626875817996) (lf 981891932828155950) (lf 8707854110164899299410) (lf 10478164982626875817996)) (node (lf 1564855) (lf 1117024657037197356) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 1098983323445657636) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 1062926485121794060) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 891802890870849572) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 7895909104260166680592) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100949364644900102929465358) (lf 8855419045659984740416) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175837705) (lf 3285391) (lf 1062942977795948586) (lf 26939175837705)) (node (lf 91277957943850287122137102) (lf 95667712540696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134704470319253) (lf 860285394489851912) (lf 134704470319253) (lf 134704470319253)) (node (lf 1117027414004498644) (lf 630578719991365640) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1253401) (lf 927848735823216664) (lf 990893080071340088) (lf 1253401)) (node (lf 4362543159) (lf 1080959575597105196) (lf 4362543159) (lf 4362543159)) (node (lf 51133398294557) (lf 882786897200971796) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 8707601870102859120652) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117288054694580748428) (lf 16643981379) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 8855301942174068244526) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1099000915765919782) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 738671708118220820) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10268844169) (lf 3195211) (lf 7453367401470543560740) (lf 10268844169)) (node (lf 3825524773) (lf 117657408552976) (lf 3825524773) (lf 3825524773)) (node (lf 62127843434513) (lf 8855446074954330406990) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856913457) (lf 990902981514461258) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 3449251) (lf 945857082320945200) (lf 1204243)) (node (lf 3288719377) (lf 8855364980474223640600) (lf 3288719377) (lf 3288719377)) (node (lf 16577650899) (lf 990896930509520904) (lf 16577650899) (lf 16577650899)) (node (lf 9150697582724241866934) (lf 9002749773083725561864) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393367) (lf 954870333855924252) (lf 8707809066472044118084) (lf 12416393367)) (node (lf 1116998273120780440) (lf 1008906378532012076) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123709890977949) (lf 860278799299035172) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007711) (lf 909804095509233676) (lf 1007711) (lf 1007711))) (node (node (lf 1319063) (lf 981891933633462330) (lf 1319063) (lf 1319063)) (node (lf 14430101703) (lf 136351925076026) (lf 14430101703) (lf 14430101703)) (node (lf 16443547845) (lf 111057050353712) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 990873288056373268) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1106053) (lf 3375389) (lf 7453313349478921994260) (lf 1106053)) (node (lf 1269903) (lf 963875884313002048) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 136352327729216) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 120952655151152) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033517067) (lf 3457357) (lf 8707745998485074772004) (lf 5033517067)) (node (lf 7046832167) (lf 138548129792016) (lf 7046832167) (lf 7046832167)) (node (lf 12396716473473078771728) (lf 8265105231896812109908) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 111225898279995991999184976) (lf 122609103339594) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10403094675) (lf 3375485) (lf 909834881834975280) (lf 10403094675)) (node (lf 4362477613) (lf 9150548914451132366872) (lf 4362477613) (lf 4362477613)) (node (lf 135804116164807) (lf 1062924286098661384) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 8707610875103090622472) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715631349897) (lf 1135014318951071772) (lf 1062957271447568452) (lf 101715631349897)) (node (lf 67623924949035) (lf 963875879145439276) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890928797) (lf 122606552743972) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105595) (lf 1062926485121531916) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3457321) (lf 1098959680724140052) (lf 872488965)) (node (lf 6509830169) (lf 1135020368882270286) (lf 6509830169) (lf 6509830169)) (node (lf 5436432453) (lf 131956025983066) (lf 5436432453) (lf 5436432453)) (node (lf 7315742763) (lf 105015709139000) (lf 7315742763) (lf 7315742763))) (node (node (lf 3020136461) (lf 3359063) (lf 9003074047650059616292) (lf 3020136461)) (node (lf 1400875) (lf 8855401004873196158992) (lf 1400875) (lf 1400875)) (node (lf 8929206034056162730178) (lf 9150666042126304673878) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846332147) (lf 990907373118521426) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981044251920580612) (lf 878287698908119056) (lf 6979977264) (lf 10182981044251920580612)) (node (lf 133603213631667) (lf 123155772080156) (lf 133603213631667) (lf 133603213631667)) (node (lf 1117015867253227672) (lf 882782499154460684) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615675) (lf 828737105206640648) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 123158389325868) (lf 9003074068540780544074) (lf 14698111123)) (node (lf 16913006778) (lf 1117009263874179116) (lf 16913006778) (lf 16913006778)) (node (lf 1827023) (lf 945860936114782244) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 8117459182130410602508) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221601413) (lf 3473719) (lf 9002758795676143108132) (lf 13221601413)) (node (lf 303139) (lf 1080987066810892384) (lf 303139) (lf 303139)) (node (lf 7315628101) (lf 7896134310629814681664) (lf 7315628101) (lf 7315628101)) (node (lf 68726792429613) (lf 990899676537126980) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956875) (lf 3490145) (lf 91266445082662) (lf 9731956875)) (node (lf 26941055082509) (lf 10200907800) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308438262509879364) (lf 666607518017028104) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724936101522781798484) (lf 129757338239080) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838675991) (lf 1080953530431176720) (lf 7748515317645549535288) (lf 5838675991)) (node (lf 135802102669479) (lf 8265123215508996046876) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 1062972117002059788) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 8707529812508821061644) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121506572230797) (lf 12483584058) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705503264) (lf 105564793733166) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1925349) (lf 1004400584578973734) (lf 1925349) (lf 1925349)) (node (lf 17249018081) (lf 990868890815528972) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 90166933192740) (lf 11208417415)) (node (lf 1368103) (lf 1008885487811002384) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 9298239982621621616704) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194343) (lf 990900776048754758) (lf 16175194343) (lf 16175194343))) (node (node (lf 82209907429036952849072140) (lf 3482023) (lf 8117513241818613563434) (lf 82209907429036952849072140)) (node (lf 131403384938639) (lf 119856968712216) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 1004410478170505224) (lf 14295802005) (lf 14295802005)) (node (lf 7986896983) (lf 8707529810309797806088) (lf 7986896983) (lf 7986896983))) (node (node (lf 31337759285257) (lf 1008913529116033048) (lf 909834882237677636) (lf 31337759285257)) (node (lf 66524279136281) (lf 13825065004) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 81370236452884) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 765688905688498188) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778273) (lf 927848737836482614) (lf 778273) (lf 778273)) (node (lf 5704818693) (lf 8265069182209072152622) (lf 5704818693) (lf 5704818693)) (node (lf 7852597349) (lf 93464864358442) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 9002749779680795328532) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 7748515297854340235284) (lf 1597573)) (node (lf 1564823) (lf 1080969474624847936) (lf 1564823) (lf 1564823)) (node (lf 1613961) (lf 136353267253326) (lf 1613961) (lf 1613961)) (node (lf 6912794663) (lf 129755190755376) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3490127) (lf 909817291662245924) (lf 13624254603)) (node (lf 3825606693) (lf 8265006115321614434320) (lf 3825606693) (lf 3825606693)) (node (lf 63228026216531) (lf 8265123246295321624660) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541484) (lf 1099000918181838922) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 3506557) (lf 107759119401008) (lf 14161207443)) (node (lf 62126769446957) (lf 783712100156801052) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843415) (lf 1099000913752653832) (lf 1843415) (lf 1843415)) (node (lf 16712130805) (lf 828737101985349640) (lf 16712130805) (lf 16712130805))) (node (node (lf 6789122479188201341064) (lf 1597484) (lf 108858631127110) (lf 6789122479188201341064)) (node (lf 12550824091) (lf 1116998268757737516) (lf 12550824091) (lf 12550824091)) (node (lf 1008927827197329564) (lf 1004403882979688484) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105535) (lf 828739302619283468) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 9003001981259928535060) (lf 1409392645)) (node (lf 10805813401) (lf 1008922875703066708) (lf 10805813401) (lf 10805813401)) (node (lf 6241738821) (lf 136355548954736) (lf 6241738821) (lf 6241738821)) (node (lf 15906726091) (lf 105015709335608) (lf 15906726091) (lf 15906726091))) (node (node (lf 702640716170477700) (lf 3539287) (lf 828753594659766310) (lf 702640716170477700)) (node (lf 102816082649227) (lf 9298140877041540218896) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 9298167939321234718810) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 1062972121699680338) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 10939924496) (lf 1062964968028782640) (lf 117108525670547)) (node (lf 1089973376620322978) (lf 8265006121918684200988) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961290) (lf 909804096918732812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 990866690986868744) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 13087653934) (lf 1098993765584617552) (lf 8043618171440365453450)) (node (lf 16913006748) (lf 1117010363385823276) (lf 16913006748) (lf 16913006748)) (node (lf 12987084341976450695200) (lf 990882084351082532) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 8117477196528920117260) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1105927) (lf 3440955) (lf 765702101975515172) (lf 1105927)) (node (lf 1351843) (lf 1117024662070427760) (lf 1351843) (lf 1351843)) (node (lf 12249124504285802479684) (lf 8855392024062220468288) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1135039063399416036) (lf 122608700686404) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745222795) (lf 3195235) (lf 801734195516145706) (lf 11745222795)) (node (lf 11068532859376786292772) (lf 954846689523761176) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16443416787) (lf 1004392885984198664) (lf 16443416787) (lf 16443416787)) (node (lf 139104664576213) (lf 1099008066416705644) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282175639) (lf 89620398571544) (lf 9002893914660080746552) (lf 12282175639)) (node (lf 135801968320663) (lf 11677319212) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 738671709124853780) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 738667307924226060) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805813389) (lf 14362894422) (lf 10805813389) (lf 10805813389)) (node (lf 1153027620231119008) (lf 119858445107246) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 1004411579695415334) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 1098955282677825548) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1677795335) (lf 3162439) (lf 7231952429390097743908) (lf 1677795335)) (node (lf 127005875364007) (lf 7084333429808762830864) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978770998018190) (lf 8265096221399022469198) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040943791) (lf 1062958370959122502) (lf 16040943791) (lf 16040943791))) (node (node (lf 88520417976457) (lf 3277173) (lf 1062942977796407338) (lf 88520417976457)) (node (lf 1071961176664227982) (lf 138548666662936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470204565) (lf 909832137216704520) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130775) (lf 738665108900970504) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345598984) (lf 89620667007004) (lf 8707773037675025088580) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 15033172012) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057693) (lf 1004423673115541524) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 8117333081340843999244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778267) (lf 1008913531129298998) (lf 778267) (lf 778267)) (node (lf 1026937276495052932) (lf 8855401021365870575662) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 105015708942384) (lf 7315693605) (lf 7315693605)) (node (lf 3490065) (lf 9002758786880050085908) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 909808493958610964) (lf 1597575)) (node (lf 8191210140627507527822) (lf 954876376337989667) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979607051) (lf 136353669906516) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577781927) (lf 1004411580500721714) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 3342673) (lf 1098968476817162276) (lf 13624369291)) (node (lf 7046897701) (lf 8043708236831480463376) (lf 7046897701) (lf 7046897701)) (node (lf 102158438020455122562727954) (lf 9298167936022699835476) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17181843694) (lf 122610311200848) (lf 17181843694) (lf 17181843694))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 111056043720752) (lf 7748434236364146507923)) (node (lf 7583703057) (lf 954848888547016732) (lf 7583703057) (lf 7583703057)) (node (lf 1761433) (lf 738667311078342668) (lf 1761433) (lf 1761433)) (node (lf 141303956283577) (lf 945830694041813000) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 107215269134380) (lf 111057654382666) (lf 3959660571)) (node (lf 16845856923) (lf 1008919572671741996) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 891802892548751396) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 7305793435686459179020) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630683653) (lf 3440943) (lf 6272640672762163413028) (lf 4630683653)) (node (lf 10805780625) (lf 981902379597906006) (lf 10805780625) (lf 10805780625)) (node (lf 6241738765) (lf 7822347328837284118582) (lf 6241738765) (lf 6241738765)) (node (lf 16846250187) (lf 1004411581708681284) (lf 16846250187) (lf 16846250187))) (node (node (lf 85771370446980) (lf 3473755) (lf 91266444820518) (lf 85771370446980)) (node (lf 1053944578863022218) (lf 9150666003643397701648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995624981) (lf 122606687084582) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056519836713138) (lf 120953259155548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702645114753925252) (lf 878307490117713936) (lf 1098999263142838320) (lf 702645114753925252)) (node (lf 1499191) (lf 8265069172313467502620) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 945832893937762316) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 1062924286098735112) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 927848737299611694) (lf 129749620686928) (lf 51129237020685)) (node (lf 516143) (lf 1080987063388209196) (lf 516143) (lf 516143)) (node (lf 15101304993) (lf 1062954526426628132) (lf 15101304993) (lf 15101304993)) (node (lf 8657969249) (lf 945832893065330700) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 801730896981262372) (lf 4764852231)) (node (lf 1351717) (lf 702640709660016656) (lf 1351717) (lf 1351717)) (node (lf 44535523139655) (lf 8855401031261475225664) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554371817700) (lf 1098986069003329604) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892968591) (lf 3178857) (lf 93463857463338) (lf 13892968591)) (node (lf 26941189349415) (lf 1080947480969183256) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330785941) (lf 105012487651336) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 630578717843881992) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14429642887) (lf 13087473688) (lf 101162049732664) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 954858784151683116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 81370236190740) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599021) (lf 738667310071709708) (lf 16980599021) (lf 16980599021))) (node (node (lf 121506572181645) (lf 16107724912) (lf 121506572181645) (lf 121506572181645)) (node (lf 614467) (lf 138550143057966) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1004423674323501094) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 738671705970737172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10268778631) (lf 3293511) (lf 828752498369429540) (lf 10268778631)) (node (lf 1035927981061849222) (lf 105562780467216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465169) (lf 9150548944137946316878) (lf 5436465169) (lf 5436465169)) (node (lf 8855513644349823500462) (lf 111057050402890) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662170764) (lf 3375481) (lf 882806686598234160) (lf 87970662170764)) (node (lf 26941189365777) (lf 9298023787849274884120) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104422856248672278) (lf 945860934235734024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 8117306057544056471560) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 878304192388087836) (lf 1062957271447371844) (lf 10268893333)) (node (lf 136902151184537) (lf 864791188308672556) (lf 136902151184537) (lf 136902151184537)) (node (lf 8389369885) (lf 1062972117538930708) (lf 8389369885) (lf 8389369885)) (node (lf 1056863) (lf 801717702841729036) (lf 1056863) (lf 1056863))) (node (node (lf 778255) (lf 878307492936286266) (lf 778255) (lf 778255)) (node (lf 12027664488512300269574) (lf 131953610063926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443613413) (lf 122608700391472) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 882786895388868628) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335443) (lf 3260709) (lf 945837291111841812) (lf 1335443)) (node (lf 4362346525) (lf 1008919577168183374) (lf 4362346525) (lf 4362346525)) (node (lf 981897982089117834) (lf 131955757547606) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282196226605860044900) (lf 1062972119552196658) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740957888523) (lf 3277139) (lf 8707854084876131860516) (lf 24740957888523)) (node (lf 7046832137) (lf 7896161305839299887120) (lf 7046832137) (lf 7046832137)) (node (lf 133605361361107) (lf 9298140915524447191126) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 129749620613200) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 1597475) (lf 1062960569982206000) (lf 46731190542357)) (node (lf 11289920815357227327522) (lf 7600842270470639566876) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1745049) (lf 122604942131212) (lf 1745049) (lf 1745049)) (node (lf 2056315) (lf 1098953083654111240) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 117660831105068) (lf 9002956974950468698186) (lf 10537361547)) (node (lf 16980123835) (lf 963886874261880876) (lf 16980123835) (lf 16980123835)) (node (lf 778319) (lf 1004413778584485924) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 8117450174931155845132) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11074084997) (lf 3277107) (lf 7453232293481722200100) (lf 11074084997)) (node (lf 15100813457) (lf 1135024766928781398) (lf 15100813457) (lf 15100813457)) (node (lf 5436383245) (lf 8855446061760190873654) (lf 5436383245) (lf 5436383245)) (node (lf 1941613) (lf 107758515519556) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3375457) (lf 7748515307749944885286) (lf 5301739535)) (node (lf 59926672416811) (lf 7084252369413516525592) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045637) (lf 14965932095) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 1062972122370768988) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954848892909928580) (lf 963877532305375248) (lf 97863514849330) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 8043744272225569259548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 1004423672578670604) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 7231790286609372577804) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164980977407000588) (lf 1008913530592428078) (lf 9003002015344788996178) (lf 10478164980977407000588)) (node (lf 1564847) (lf 1135039055815114796) (lf 1564847) (lf 1564847)) (node (lf 843843) (lf 1098968476817285156) (lf 843843) (lf 843843)) (node (lf 17249050865) (lf 1098955282677628940) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 909817289648767012) (lf 11208302727)) (node (lf 11074289796) (lf 783705503087034384) (lf 11074289796) (lf 11074289796)) (node (lf 100949364644900102929432590) (lf 8855446067257749012544) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 108864469598278) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361882121) (lf 3375473) (lf 1098971775351783466) (lf 44531361882121)) (node (lf 91277957943849737030778894) (lf 100065759117336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832804037) (lf 860288693024784392) (lf 14832804037) (lf 14832804037)) (node (lf 1135041812513980628) (lf 630578721601978376) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13745439023113) (lf 954870333587488792) (lf 8707854095871248138296) (lf 13745439023113)) (node (lf 35737953558553) (lf 1135002771930857516) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389369947) (lf 1004410478975811604) (lf 8389369947) (lf 8389369947)) (node (lf 17249050869) (lf 9002749775282748817420) (lf 17249050869) (lf 17249050869))) (node (node (lf 270363) (lf 16644595832) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 9150449847353957941294) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 105014769352746) (lf 1597603) (lf 1597603)) (node (lf 3482023) (lf 7748371182666264117268) (lf 3482023) (lf 3482023)))) (node (node (node (lf 684626317392527492) (lf 3244363) (lf 882795692287361060) (lf 684626317392527492)) (node (lf 2617548809) (lf 119856431841296) (lf 2617548809) (lf 2617548809)) (node (lf 7584096337) (lf 9150593980134220103758) (lf 7584096337) (lf 7584096337)) (node (lf 62129722695761) (lf 990902975072010314) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 3506553) (lf 990893079265738800) (lf 3422724115)) (node (lf 7583703087) (lf 7896161310237346398232) (lf 7583703087) (lf 7583703087)) (node (lf 14430134423) (lf 1004423672310235144) (lf 14430134423) (lf 14430134423)) (node (lf 2039929) (lf 747672308155727880) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 963877533110681628) (lf 9002956971651933814852) (lf 10805780629)) (node (lf 136351858475160) (lf 954865381221548076) (lf 136351858475160) (lf 136351858475160)) (node (lf 139103053766869) (lf 1004393987374891044) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 76971183046668) (lf 974959) (lf 974959))) (node (node (lf 1319055) (lf 1008913531397734458) (lf 1319055) (lf 1319055)) (node (lf 15503843527) (lf 116561118134336) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 122609103093808) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 81370840170516) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p31161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac30c8406a5e7034c067802287d30f4c1f452f1801e172c8f052ef8ba6005c92352ed877a1bc40a78354a17f16643dd85ae9fdb0c241858a9089570f842554feb9fd63fb426290be9fd712f425c8feaa5d715a496052e9877e032c8f752e7897a45ea972c7b30b3a4a8424588b11166245448588bf115216bc0f084f6a5c71ecc2b492db0442232c0dd881190c62042960c22d25814a860cd872f091614c2841c237031d420603e823701e2018c06582709fb74a848408fdb096e420a2d9c5990b654b8633386650bc14b7e1de814f06a14b7646188fb91fa23ea96dc599044215a42d752d986de0dac4ad52d7989e315c2458c5ca5ab017c01e807ea5a710c42258fb4a5a3180493952cf87a600dc08d83e906424b3607d8864a59740bc8c284bb237d4b263c487910edd43261e98037024e49d41f444ab8d6a12aa861cfef219212ec8614d7b9af63acc25d8e58a58f444c80184bb226112ae08a84aaa58b1efc91392a70bc14b0e509836912d54b062cc87bb0b5e48c41e352bf87be18ec2f052bd8ba6005c13b52bb807e017c03f52b9840608440c752b7809a0fba95ac10b09594ace007801700fd4ac695392aaa55f004c03f52ad8b4a168429352ab80be09da954c5a30b4a129a953c6170c261e92190c24d06414a96117818ea5470f8408584aaa5434a847ef84b31fc14a8626084bb2131489e3df9226a53f0f842554fa99f523ed422b8fbea53b45948b8845722f14a6e05e82dca53318ec04c82b685df0efc1774265849e17fc13252978ce619bc2f052958496020c15652918f9e0f3a470cc2f18522384619528fa51e4a447cf84311f914a469479291085e3e8a949c5e907d14a4621a928f9f663ebc2238f98a51b110c21f842d22d54a2e945928d17e60db45fc528d86be0d9c603528b95da2b7c1b08ae0a5130a7c1428f62a50f3c1c78e82871e6d4a16858828d221d4a0e1dd86a70d560e6a940c4370866460a435c8bd10d549fe300804d04c51fde45e87f6a4fb011412f527b8e3213a40c2813b0db60e8c1c152798ed649de27086daa4eb21b43fcc8550ff149ce02691e08e83173c2e887408fc318643f0446d8b42033423652718cbe0edc18280bd05b523863d587250c82157c3a7868b1212242c470526f819603da936c65f0c861a2a935c7af078949a62cc87b7090a16c23f9c0fb0fe5493692687bd0f4949261ee85a70b4a101a41ec23f249103ee481883c81eb03ec0ff80f4a4cf093c0248262a4cb03340795263822a12ba19ec3b5067948a61d89228a4c30f7403280d7080d497e1a087e0a4bb01148f0525b811e107a92cc1a3033e107a92bc5a502a6008c0ce8216a4ab215c419c9151065494e100821301e549462cc85b10372493e46088099216202243dc87b1111493639987310bc1492e11e9249819603e205cd061216a09fc78a40b5816a002405c524784a209d2922c08f08411f8612887e0a48744a42189116a3330ee43e48373079d45de8cc91772472459a8ccd199086610c47de5199a332112c7d5524187720f3a91fc3dd047a03e4032923d819a101a91dc1990a6548e621c84311f3547a62d380d723d148de0478422a46b1ce424f8548a36746cc8bb84491f7946ce223844d1f3545ce7dc91b3089645ca919c599045a48a42d8923190be48be46488c6a45b0ed41ae9228a45708f407c5229845a0f221c4c72f03360e22913c6650f494896065823d01e1488e35285e10dda1b72910c4c501fe04a290fc60f00b20fea90ec66b0d29486e0d88592a433076c05b5217914e24543fd52158faa2192909c76d0ca948463a484c30d8d483e02e805b000e482c906c393042d482e0e7920981de02ba3ecc7d911de1b1a903c6fb02b20d52902c5db0b920fba901c6b30e7e0cca900c4bd020204a28ffc5f304b947f611081f90b5e204c48a88be8feb207c46e87f4a3f7051c37191f982de1c2c8fbc803119223fa8fac4e9027547ce3348694a3e307fc0fe82ef0f320d5a8f7c66b05dd47b61da81450dca0cfc3858843122a23da0a0c7350a9104ee0a0800b02753b868f682c9058e3b828f6ced305963bea34cc3df23d91a4e349878b0d3147b631d80990841041e0838105042d47ae127825ea3d319d423651e7877e0bb28f2c5a708d921de45e887690f7245446f486f920621ea3eac7d510dd221e473888689df0f6c2774829920620a28f1c4352219227e3ec889e91b3182c1fc47d78fae236241fc7d9107d21c63eb887089df17f427783ee85d30efc17451e1849e09928efc10b09a204fa8eec2270b32120403985b101d61fb6462865991ce1fb20abc231015a07720a9c15302ae008a32ac6590b8e19528edc15502a2008a8ecc14d0296008a8ebc735034615228eac649014a11423f0c06b04ed07d60fa81eb0e4e0e2c3a787df9096245448343c787620f1a370c65f08fe1edc2cd80bd045616c445f88c50fc21f7c45887ed11ca14cc07384390d151b6e37085c90db543767b98f67059a43727b9c2c9058e0aec7b951d39e9e41a41629048a14f429c83582cb1ebd474616682c91f11473e342868322c1454e8e791490866454a8e7c4370892450a8e6c19f0346108a8e5c78f0f1a018c0338216a393011c1f751c7808604fa768d1c71da2009c0158f389da3471c77180311da1471e014802f006a3b4a8e2c22d0789) (ReplayFast.packedGroup 6 0x2222425c9151095210e48a884291bb2374477489591ea225243fc8f510fd1f9647a87e48cc724143314893920a224a466c90311991f4e48187d29133240c44c478592361e1246dc9170f09235648e878491a724643c248d192261e12331c8db0cc5170e46885c2919f233c2e148cd919a170a40cc8d50b85205e46985c283f3205c0fc4815903207e2409c81503f11f7640981f8800b1f7400247db8fb600123e9c7d300094ad602584ed07dd0e2e1d9838a8a6b166c29a45318b3614c227bc59d09ed13e62ce84f888bf167c22f449787b2125a955c5990b5d16ae2cc85aa8b5b16642d652a987b64bea94cc5a325f142fe11690be8283168c0a0529184824a4293ec251255547261ed91c8a4d30f6c95b526384a64afa92fc3e12569496e30c925ea4b3093c93e5245845649a2914c7bb245148de11e926ea46b0f7c92c521f87be496a903c6b524c548161ef9236a4070954901438987660e228f7c3df2489475e1ea921ea39b011c902507b8b4648d2831c3bf23dd3f662c191d693b701248f542eb877e0baa178c3bf05e10986127826088e3169c23842b184a60ac215ac25305690ace12982b2915b0f7c8e445458b4615121f7c3db07dd10961ef8424883f0f7c20f441d87be1072235c5a708d511a62d3846888df169c2374353877a0d4a1abc3bd06ad0d661de8358894f0f84253439b87760e6a13bc25104ed09ce128827284f3094413c42b784a60ada196c25506590cc612a8330895f0f8425744a987c212a2138c25104e1142e2d2850a86a30ef41a84355877a0d5219ac25506690cbe12a832e8667095419942b984a60ae2203c3dd080d10861ef842088470f7c21144ad87c212b22a6c5a30a9915262d185488a8f168c2a3454b8b46152a413c3df239916e62d085b890030f7497a437586ea4bb23ffc5fb24b91b9e1f092a88bbf094c94c44ef8bbe4af21e7c5ff24cd0c761de920685db012c277425f9866097c1ce8b7305da0dfc152831d0db6305c35e906a863b40e41a090570d3e1a8c83584cf20c50bb65fe869b13b60dc45fc832f063a415c412830900fa2a1212fcc331656097c57682a386e20bb45fc425f965630cc390821b04be146c2868c2d184216643d6856f0dce051c2d788c3118223f448588ab121213dc34e874c84bf05745958c330db6305c09d811f0d7a3f9a0abcc3302ae097c1dc88ad15da4c741518fd90ffe2cac11983ce8fff047408f8c170a3630b42b7907524f2137c83d930520dd0a8e619815704be22b498e8aed06fe09d43ff8b2b16e601c436d8c170546103c152906b098a416a152c2f306164ca2151cb73104a3bbc835807309862a1483281db01e901c6258851b0a1a30b461087ad044e051c038806d02de2014400886311ce232c41385b305460a9434282f3265330bc5ea8fd38cd61a5a038c337104a40e4777834100e2415c3f9c0ff06421fcc09447ff8ffe047c60b42759fa64ca47eb89db00be3f747f18685185e1a5c309866b04e94ca67eb8ee3053e3f8a98fc0f9259f018c92347ff84360cdc258851b0a1a30b461085990f5a15bc0a385af118623f43ff816b02de01b45b98825207241941a084df20ae4b3c82d531d87724c7c81d931d047a0f3a98ed31d15d94c7e576837f07964c540ec8b732636305c956931f007a103409e85b9020a042c29386fb0a154c7e412857120c94c6e08c851b0a1a30b461085990f5a089c0a3816b100a218c465856b0b5d4c5608c8aed165604ec10d851b0a1a30b461085990f5a15bc0a385af24ff05ac91ec8c313bf23f43ff48c785524122456c25f077208e41e7825f02ae0dc45b98185031a2fe41da88251b0a3f5c28f85170db6305c610931b20d52096179830917aa492c54242ed876a147c2918517182e30b461087ad262a4b6a131c27104ee184c176425f82ae301c5b9830704be0e0c82c425f980e2dcc18393291865055e4ed8c3304c62bb498f815716e6097c93e8261000e00fc2e285fb265a2f5492382f3215d055e13188ad15da276c93f89df1866301c1d887af044a0f1442d885f11fa232441288c716e60ebc12f83a724fa09841838007007e06842e282a300e62a140ab82310a9e42fc616850f01e648f4208531f915a2bb44ed927f18660e0c5b9825f24fa09840038025007e17142ff85fb265a2f5492382f31fd242ec85884c5263d4cb690e9225185e2a14185864300e63c7298fd0bb260a42c2840c2e901a6032c03f48ad93b6012412f4263a63e30cc131932d077208e41e789db24fe4cb41b88bf9076a147c2918517182e30b461085990f5a159c3748149067e210c4248915119222fc45685af25b613dc1158b2b09122a147f59081015a097a996cc0726574c3c994c51f0a46305c61693118ace4b02131c9db0092098c2fd9311077208e40c283cea62330cc603930f030a440c882874926214c9e0e18216a64b00dc1f4532382524c8693a83e8a63f147c36d531da5aa2a140398ef0a63712f43748149067e13dc98cc849262f232445653158dd20524461833f108b23f4422531380c6085a983c11d260d4c4629192c118594c3e18982fb150a2f54986c07d2617032c984c23701f14c1e26293058d8a4c0e1f4930190d623c2861c0ff21913fae7f590c2a5ff138c09d52fd8fee23c297dc5f907dd4be60d58140a5ef1e941738216a5eb)) (q (ReplayFast.packedGroup 6 0x3940f88168a63b01bc98dcaed16564c1c28d813b182e047c5428b2b01462dcc05a83091e794c3e1b4831307854c1e10d823f0b72146c287857b182e3084614811f028e066424581bb1016201c45588b109ee1de429852fba57e16ca97cc80310bd4bde0bb8216a5eb07ac1c552c586d2218a95fd22f11d14af633591e6a52319d48f34bf98cc20b7235ec89f10d109d6392853084bf0bcc5b940b9886641fa037c06f180e30cc05c8aed0a4630b42b592c4817301bc60392bf0d7901be03792bd0d7901be6198bf90d7a30cc1ce8b7317fa01bc948826123d649642e285c70bf6001c004803f056e02e412f921d265a30bc576864306e209dc85c425f97aa491c15490a880df0d6c35e806f04ea097a976c8ef11b54b963a792d991de230235ecb2b0d7a30b41108c330ade1eb4037872125562dcc46088ef0c921d3a948cb7323d600fc412522d828e48b27f1c36920b11af629186bd15d93b961dc92908d7b2cac0378c3302ba146c36d813b182e1af408f86c1200501be619806f180e3b947f152c598661ebc116930f078e4b0e42f922f217d3b96772806f180e4afe91c8c2d18661ebc1128369078a217c917856b217d48e661987af044a0da41e2885f10aa216c4ef82352562146c2878c171842051c0b7806d00e62a142dc81db0afa49946148c0f0e4a122c20a852e9dcb01bc7728c0690d721ac40b4ee5965630cc7728fe3a6562bb2772c21f0f5e0da41e2885b13be3b94616851b0a1e305c610811f028e05aa772c7af043e0da41e2885f245e15bc85f406f80de30cc91c92bd1dc93c7e46888be9dcb4b445958fe32482090411e8239185a2a14576856f00e6231c5768b2b1e223c6493c8f1f0be24bfc9838ee4a57b08cc92052b780b6017410b52b18a3615c460b52a18fb6205a91cc06f24724a6e11c9240a52707e446a5281814619043d5821d0fe3039c34587f111d548e60378fe3247249040ff8241047a30b4542840d20c211ec2428c0f185e49b6334846ea4d707ac0de5251802201fa91ccaed00de3f8c91c9240a47717c49825239847a2a140398eee9fc7490411e8a851dfb0c245b9406f986601bc5fccc0726560e0a152c6690d2d01be619806f054a02e413a88c7807e47aa13acc33017201b41338b7304ea0d6c207818d20b62bb45fc86db182e41ac26284bf118d2fe628d850d185a30843d68227028e05bc4ef88c30ad64aaa463d06503b23f5a05cc26716e609d41ce80b904c247ac92c85c70bf6002415b923a8173099c5b98275073a0f2c77780b9118e2a1403980df15da3d3c291851f03b630b460b856720c9231e5fe8b7301f2492c0638bd50562231a152c06f054a178c1308b2b06b630cc91c840f031a2bb498a8bf90bd20a1c82d4bf99fc6421408f85f1182e429428d84e1185a15bc84e47d7a0b617c483546478ade4aaa152cb2b00de30cc1528185031a145c29183710a3e30846168bf90db6305c0a486e90f5a08842b792ab118622ac27b84890fae4b4432392c7097a3b8e25c8ff68faf1f5c1428fd7097a41aa3ebcee3097a3bf2152cb2b06b62bb498a87d704c247ac5b992590b8e17ec004803f054a4cb415a923ba0ba0a3476b8f1d058a3c2282ecf8522720b1486d47d7a472103c20686c11fae416c82e906720c2047408f83e90c16016460b886510ce146c3ea87d7185a0fe423c861ea4731b047779227851a419a360c2a516e5191e4128b72854719ac175427585e60c2c1848bd5185e4ba454241578716214c465409f854e0e2a038c1150d6a0cca037c35b02ae178c1308c3300de2dcc152809f0a3e01c204fcc330db6305c360906a80e30dfc5768b7303620d6c038931b04e901be1ad8b2b05462cac4ee89d915da4c5410d8275023a047c08d8c170a3614346168c210f5a15bc9558147118623044ef88ab105623bc0b7922700de1de439284f7092e22845b980050c8e0a9404f82d2a46723bc3a8522d93be05ba913c74d0bda1d3a910c251258948461df92f6a3fb16648fe520f8022483a370c5530dc1098e1288262a4171b8c97251ff84a24ac28f8c22124a116be3d985aea3db1eac93651c58bda48428d9c3b1246545ce1b391ec9fdb46cc8b9491d860e3fb248dc59b2541246621c9280922f00b494949158e66489a489d2d92585242e1db929a92130ec493549058f9a1a52481c59b247523f610091f091b30f5446c48f5806a47fa473c7bb245923262159238917b00ec90548b9806e48821e4c3b107910b6e1db82da855b092c156441987ae10622d8c5990b610fd61ea83f487f70f541fd433f876a0cfa16ec3b705b90cee1da833a85bf0edc16f425d848e0972191c24d06450c7e126831e90c70ec48e243c587620f121e1c3b1078512561ec849487ef0f541fb43f987aa0fe2248c3d9092112661ec849889270f6424945338b3614ca22ec59f08b914be2cd852e902b218c40a486190c62182429c86310a5201643188048fe3218c3f841f9919207e2407c8c9101d223e464888e90ab232445c47ef91921fba401c8c91005001642a800490472154411484190aa21023edc8bd0fb5239647388e4911b239c446483991ce20e2417c8e7105d22ae47e88aa91df242c48448b3921622ca442c90b11092136485884c9057242c41548d1922a23423eec9150fb922c648a88b0914f24544534889922a) (ReplayFast.packedGroup 6 0x1dcc8928227104a01f45764195873a2ff43938b7304660b4c61681db032a07ae542822b0ee506565fe8b73246e03dc5ea80c705e60aa415890d6832727644ee82d3185a30cc6078b2b013e1f340378b7304b609643d682210ade16c446088ef110a202445f8889014e19243b98453037a070422887510ef61c8c392872103d6064c0ca84c50d8a23b443788cd0fa610641f9845e98430ffc2f04c1780be491a607c09f05a630b43e687fd88e60a9460747738f5a15ac32486c1a5ca16c2169c09f0f961b043b98c0726a20b4a3b9cc2f0d83027c3e586c1180e48e41d786c19866027c3e582410b72153c360839d0afa161c5b98bfd1852305c32487270a46143c5768c21028e1dca360cc33013e1f2c3fe824124820d6c59585230a364c545768c17023e1b047fc48e1828e05ba3fec09f0f961ff49a8926b180e1ff404f87cb05a72cac10f82d3150a3bf405192b104762bb4987933100e6217c3f7880f11c14ac659582d3150a4cc42918aed00e64ca2935c7fd185f027c3e583a316564cc4291931a8ffb027c3e587fd180e30bc91cd2390a462bb2617c7fd075d238693580e48ffb30cc04f87cb048216e42a7851b0a46143c3fe8c1715da30841ce857d028e2dcc5fe8c290c921c9c3b9c48b123622d445888ab120e13dc3b9874e8ffb2cac04f87cb048216e42a785230a36143c57692ff182e308410d8147023e1b043fe8a85014601cc0e08169a65a05a23fec21b265605ac3fe88090382027421f80f5081e3fda46fc5fb04c11fa60d1854a8fa3197422e452f840e03ca167c1990ac603ae3928532813f03ac3c587870f4e30bc1678c2d08fe027c99787650f861fa46038b2b045a4cdc1d083c70aa62dcc42e8c290c8a23940d1868b0a96197432f85df181e2f5406b91e6813f30bc616847f0f161e9c61987d10c8215ac29785b1248a077c1108a8516560e745b98bfd06161c9c46f874f17aa241c06591e71096027a297c8c1118a23bc472874f0ef64cbc34542cf81d61e9c61787c10f9e30cc6038641062a0b3c542822909060f1c42c885d11de2394345877b25621d3a167cc2f01d61e9c3c5878d0f1e1f043e782cf26ae30bc6038315186614bc291851b15da0e0c60b83690ae24552297cc2f186619042be88e10cba303c06691e508de104c1fe852f18414d5e61780eb0f4e1e2c3c6878f0f821f3c167823508ea303c066846f26ab103407c452f8a9e15f42c38c29182e1c94245874f0a5e4d2642a890e859f301c18a8c330c822cac1d48577059e216c42c885d115623bc472874f0ef21dec392868b1852120c23a81ad150a303c11f80cd08de085c1f883fd028613e461052fb845e04cc0ee52f5845619748f6d2fb0d15237e39391ed0cbe0aa446f883310964bd416d41f58e4e1d3c0fa890710660b6a9a3c3fd08d54cd608f81ba90570e2c15391e6859f087c41540eb985e01bc0758c2d0f6e11fc1678c33265e1fa459583a3180e08b4983d34b1fc7217c91785b28fd308842b685b1266e23046038809268d0b3e23f87b70c8215ac2d588c1118a23bc472874f0ef61a2c149868681d730bc99782cf01d64d4459540eb85a62a1410e80a3090603ac3f48659101221744158c07073e2ff4998934490571ee41e340eb8a4603ac0398aec85a7148c998930715d90b3e617932f18661eac32082cf0a36148c9588c1715da143c91c8c21180e0e7432a8bfd0e4e1d3c4878855123630a42be9134859f30bc61986410f564cbc59585770a462bb410d82cf150a028c241807301d61fa43f788ef11d21d3c3bd868a859f2cac2918aed185e4cbc11f851b0b724bfc60b811f185e30cc32086552001097e3f7885e80df01bc12f83a3180e2dcc1839351185a08b43dd83c710ba239442c882b10be1fbc1d08bfd059e30bc7f18a85014a120407382d3017a18fc9a44fe38462301c5b98307266a01f403c8aed070647ac7f142cf88fe191416982cf0d16029415382a90cb62a145ea93538196479a9a8c589046a16e29a7c3c705a620bc42e534b8f760f1a98ec03f23c1097e595931d185a15b4595931d185a01bc12f934b15094d3692781bca6973bf4110848101464cdc603839f16e62ff40cb81bd101a202432c882f1182039c1699245017a18fc6179349a43a2f529a0c1990379477606592bc84bf097c8ee8237263a30b403e9334a66f1eec1e392310b61097e037825f0eda4d028eecb2b263a30b42b6806f16564c746168aed266e2a1477e80730442120405191dd01d61eec3f48c0710120e7c0de819717f94d1e1cf8b7317fa029c9a2c19703794b163dd92c4a66f4c746168b2b0ada4cdc9a09065224a4b4492c9343a21a10fc7c15341a63a30b4595806f265e097c617864d04c22dcc84882f3060e029c2398bd5180e3d64607924b23d24cfe01d933d811e02da99bcaed00de1db412f9337047a301c1c1836920b2440c87d92d124b2111499dc43d1ef54ce60de924f0b614cde0378b2b263a30b43b6825f266a01e45b991eb014e41a48308f4f085602dc047905ea66b03e407a80cd24b2303c239906084bf4cbc617921d04be2f5298ec52326394cce43088eaa63b2cac98e93318a3615cc60b532f86162dca996c8090ff94cae1ad83692482301a994caed165616e428d8c17023e4c1c542821b0af630a40518199037a202c40689df0cb2))) (q (q (ReplayFast.packedGroup 6 0xefc23783ff080209e2a18c62f240950be00880b0a85b010c0eb933c87eb182c1fa542b8a6e4812a14c76d03b60eaaa13c5fd1af9509626283e8a84317f4a10542389be4aa2a10c4eb2391507e1dd83bd022a1ad419a541d8c5e193aa0dc3bb077e504aa0cc3bb077e30caa0bc1d507492076355832e8fcb1f9440e5415877a0ee40c2871906f9471e0eb91c6a6334c649f35413811a0ac2a08c1b702510fee305805307f5503e27d92a2a81b042c09e54098bfa13946be4dd987760ef4197832d1b93172400591e09b87500c1bd4cd199a20ef41df83b917e6370c5e14d7d80820fba6a9c769074d33461de83b91b920de46a98d7d031a376414c8cd0a80f0d745ff54058d52497a6e4c3b91b92501c2929404a80f0d741b18ae09aa750141078201077250241e785ff1aa6478401f8cd10e32501c6e45409a80a0ef41dc9409281714941bc5409a80a1e3c3ce871ca80f063c0b3835d15c150161de83b900de0dec1b28dc8a8071e3c1de879d07721c740c283789b870bec6e15401807e09929ffc3bd077e4ff602f8270a7f70ecc39388d0a7f3210c42b425f8f7208a418c825ea7ef094c12882ea8d67122c20a855923391abe35986ae8e9f1c9c3a746e1860a1b829fac0a3043a06f29f9c7cb27e308fc2dc5315818a4c52610c41b18414fbe371814709f14e6611580bf273216ca9f6c1ad0e7e152296cc7ad25b14fae06380c900454e261209388a7d3154c20a84732329472e3c591cb05dd4d5e115847b26ad4f9e3748149067d4f961ce8aeca7c715bc0de53e1828e1b8c27b53dfa2723cdc14890a2a7bb0a5483353dba7b60a7414790a2a7b741a414b9138a7af4f5c9ed9077052244029edc29f27b30a6482c53d79e1e3c9c1498ef08eff230c46288fb11ca1c2c3bf8686a7ab023405b53c1844206642ab934da69a4aaa91cc3672781055e0cb822124721c9c0ab53d386ce0514372833ea7a34f4416682cb20cd4f467c282c91eb54f3e9e78f7905923d429e7c2cd059641629e6cf95058e41e29e5d0a322720b1c7e653c982b2142a9e3c7250d814f16113816ea7871b8c3844b7b828a051c5bd53c1828a4efa8d1d28f123245ac22591a28227044c0878216969315ac2b685531691427e165909e967b15ac2b6856516794efe3d98b73844e2dca559c007002202da54ed3bf156611cc54e53bf890211dc63f4c0f8f5e1c942af8c0ea77b0eec0d08216a77715f42dc536581aa19a49b24cb18f0e1a5a641cc8319614c0633a80d708dd1b0e98086c2a7730b046c1433d82920cf29dbc08d276b18c415a53b3856a024404680f6a69708b49a54c8388e6320a9d8d3b1156611fc55b53b18902120c65853af861202847a748358e5e20d23f6c7ed01cd4eb6069826d05dd4eae01d80aea4e319d493853a985d208341ac53a78c720ada9d2c22108fe48e29d1c7250e9d4e864018848a73f028c1f952038f22480c1aa539d85d20abc8ed539b864a4bca9ccc45d272f223446253958ace089c96c539382120cb296cd2ab25b21d320fac2a903e91b063d686c0a7230f841ef8546a4e3035c1774835855249c441a838a867b1ba419e538fa3d2177c948538d802604da9c5c80f03754e263e785b8a70f1e1c3c593858a964e0e10391e4906b213441a43f3832e1c9c1f981bca703061409d42d385a61d329bfc2070a954a4606b9290a6fb08d477e537b808e4aa29bcc03d256e008a9bbd2b700fd4dd696c92aaa6e7081c07c537190b60f2291ec221023e48f496d5337845a4cda9b7c0c701ed490e9219108a6db171c2ea86dca6d717fc1305369807e4d9e2fd91e0a6cb10042375363a3b2476c1bf53618e660ada9afc11f03714d7645988c0a6b721542995359901e217a9abc0bf01cd2a1654283e8a6a3229c45f85b2a4af02ac0569256a69306740cf8022a663069410b532f828a05ba445c8b3111548f691e8170a65b17f436e532b9f063dec2178f7ca65310cc888531b882a4c56330845c8d5f1abc3d2530fa61e112421b9106a61f4434219911aa5cb02f432f87f0a5631f74935c8bf0b5948e62b787ad0b613db60cb872707153bf63e585b8986718c41594c2f858e3db2616c22d0f7616ca614c7cd0d2d303e1e3874f11de2162603c131025a008a5fec7cf046a16e40ed923697ab1f049a84b738b6648f40b74b2b8ada029c99c4aed85d20bbc33782b68fd705bc4ef87ea950b208c43649dd841a063a4ecc72f082a14ca488c3c525f205ba412c0c508bd203639f854c8ffb052427c4773846e03c23b8c14f06a91cee7ab8f6d05763dfa391c0430161097e1e3825f01cd0cae39d832a8e43032407c432b834a0cac1cd44538c821eac2bb81990e4a10543a793490a650fce3a782d3902224420c9c23f013f033407c406f87e6064c1698c2d00de2cac1d18c0716e61eec1168307260d01be1f9809f03261efc03782d3185a08842b68453180e1eec99b85b1051e232c430886288a70b4c616856d04420fcc04f81930f7e01bc1cf8b7317fa029c0cb81bd100e2034404884b0cb223042d8877107160a9c15d82a917aa19ac8f380bb0196039c54243f3813e064c3df82d30ffa30b212cc19b0a65064e1698c2d0326301c619856b25820c1c5b941eb829e0d5a0cac07d2611064e6198c0f03260e745fe872716e60b4c616819503d62ff43938b730ad6) (ReplayFast.packedGroup 6 0x3242a3dc5c915351f663ec88689a17171468554758ece1384a3a54798bf24ad2a3bc5a50b46169c20f841d0032175425754758b42168c2c654738b46169c04c863b084951c635583329d8f5124763546f8ed61642a36c7430b214c860809321024551ae2d185a7083e107400485c707dd2bf623f8afca8d31dd42d840c38182030c3e9546791f61c2aa32c5ff24b9518e2d285a328a15186025945f89ce04f297ed2fd0d8d51762d185a103b2163aa2dc5a30b4e487ca248d4308963b1a346d2bf0d1951662ea8656a89f513c6a14d218b4a168c07e810101fe34e469086b5095d514e2d285a328a5515e25884c50976352c69c94558d521b9aa29c10b095151461f09206a89f237c68c82931a3d513669688011a35512e2fd9266a893168c2d394478c5e1072a22c5a10b461db42c6532b8f5a1d42987d30f26551a8635087270645510e11c8377248151062cc85670d7e16bc96e87088a5f07ec297543f9a761242a1ec62f1c9550ee39a8544a87318c432b54378c62194aa1ac6f70bc150ce3178420a8530ad42e79246a83f18ec211541582ba149aa05c17d042d500e2c681a30b294f260d1854ca4371d0c90d53938c16014c1fc51df868209da861c6fb27913b2609f8ebb803202da717c53724bd0ce671783389d6b1ed46a6c3c51a9a1c226ecc2811c1536f61dd83b9285136de38c92789b5b09a45ab4da7807602da6c6c1031b1936862fa803904b9363635184969b1318bc32b4d818e321b726a6c8611201310e1918819908220625e1c86107910ce66218d891b220ce45e18d8c9a2b138c9c04bc39a2a0eec1dc8bc3282e35325e1cd15178603fc6d088f11b4e36f434f8d809b4f0eec1dc8da69b430eec1dc87f71b4236f46d3c3a70ed61da46d684471b6d36861dd83b9117206c41d24d818be200dc1dd83b90d8e1d0c1d581b126450156124808500aa00125e1cbc3097612e46a694151b792f0e6d383bb07722f0c6d681db07492f0e2608d4d00862f0a682c5c70baa1b5a5e1c1d523bd0ce668a8d831b420ce421e8db6867336241be8339077a0efc6828d8105ae2f0a621ce2f1bb2310c68a4d9b8b26146c2c84c43a83e0eec1de83bf07720cb49c9832f0032175435582b91b020e9c6d38d911a9a12ec3cb83bb0f461e3c1df83b9074a076c7ec8dad09e21dbca188d9b0a56310c5f482a917413a0e0b390c89cfb002c00c80b29cdb00440594e5f801600640584e2f86fa09f47174e4b8eda195a717c37d04fe09ec1de83b919ae37bc0c683789c4f19043f84e1d89721b126e1c7030d8934161dd83bf0c6234125eec2f7061a2f72668c6a9253d10060ea80b686fb3344200837c90ef21dc40b4db381ba2a0a6b8ca611aa72d3c1808b649563076c8ef4401877a0efc55884009a17173c32b4401877a0efc138800723c10df6200837d1a1617ac2f48d909a17392c2fa8db286fb10041be8cd09a031e843c7869699fb173c3274cdd828e4f0c66ad1f702d5332e31791ee903b17dc3b386d688ab14dc253437d88aa20746c88cd506fa1c6440e93ff1b6636341508cca86fb0ef41dc8cdd25160df46c64cdd8bee36447138d8902ba33746a68cdf89d21da436d4cdd81fe432425884bb0dba1aa46d34cd59b66389c6c483bd077236f466a806f0e0636341be815d030a33dc6a64cd59c4e36246de878f077a1e741dc871d28060de467e8d4c903b33741de83b9103a337c66a93ff06f6340414a8e2e99ab337c7138e1d0f1e1e7438e8ec9077a0ee466a83791ae233f60ae8cf7898a430a66fc3bd0772337ca0583bd07720dea66fc78f0f3a1c7403793ff0532342c3818cde903b20747254cef8e0601ba66eccdd08a933a632785d50db1338e354810b09ba4a7a66ec3bb0772354a66ac3bd0772370a22ac4551c96364440ed3ff0532338a22ac81d1cfa337422a8e5f1cd9115667e84551b6e0a6467b445599fa182c34f824d07a60eec1de83bf19aa4ffc665805304e209cc00885cf057236043138431102e366c43b84550841335634f83bb077a0efc14c827104e64ffc67480110b9e189c15c8cd499bb33747138e1c903b33bc40e8cdd877a0efc7138d8904e2017c14c8cdc9c4f0eec1de83bf1bf70cbc19685d1002609e240ec3bb077a3b2440e8e1c99df33bc67ed3ff19fa3402682c08d057133f66d982911c15115622a83f899df389c67793ff19c533be6778cf7a7fe3412677c43119de37ec67b862727fe335267bc43119de33a43518cf699df4ffc6774cf7877a0efc138827327fe00442e78cf7084614dc2238cfc99d310c41e98e83049a233c4388e7d077a0efc138827327fe013c00885cf19d233bc210845511b13a0e73e83bd077e1814305827900be33a272fce7d087a397a713c06d1cfa10426fdc3bb077e18ec04c82b8880333441de83bf08022ac62e282729537002c1f7440199a210045588a9a9a77227c43a46e183361cbc3704ab18a3e0ef41dc851d25160e047134a9b877a0efc54d4401877a0efc2008a9b87de001c138440188022a6ca1987970412133426f8548953710043c7820109be16e469d8429081e33bc74187a104261e3c100869701f237ec0718685156211cc54d4e7d877a0efc30c806b04f134ee73e842b085a3aec69d87ff1b5a3ad49ff829919f950ce1de83bf083a107c2e7801104f110063d08213077a)) (q (ReplayFast.packedGroup 6 0x4ab22dfc6210c4a35946e845bd821204fa2ddc34106f513e61c6826282c307543914127881a05840938d9882c305842e2931c82c351fc0b0840f1c6d0586a3f816124ce10cc2258e5d289239c20b0d47f0b46169c90f944f1cb9049e1498df88183182c30680c1291a103c96a8161024d058e15b91e682c30304968948c824f0a6470f40c18c16183445780c10962131425d8e7528aa0582060c8af006e182c306812706b623c430485bb0b7a16fc2e086050b4a165c2d3861b1cea1c641f4886510da22643fc8abd10024924206804f25aa2b9c6e3946302c2040424b8495219204a43e98199028e13e40b18ced0182204a55ec8af006e16ec093860b0c1a186c73a871907d2219407d835b0c1216f43028dcf157a49f496a8ae71c2e1aac198801304ed2b9e01b83e910ca226407d85a10b4a03fc864832102ba057c19f85271092133c98b816109f2125255ec3370682385c07f83208c3722bc01b861a955b00dc1f4886501f603fc19093d3219123c62d285a71976200465b461b8b7616f430d48af8c16183409385bb0b7a344c6a88e1f290213a401c81611cea12e430dc61b260905962d085a315d22b9c2ab81d51579049e306860b1c4a049c15092d482c316942d38dd510023992093c12728c618343058e250b7616f42068e65252a35544788aad02c239d4381840f260a52320b0c1270c164a546aa860d1c4a103ca4694630c1610347328aad11e2040465d86090b7616f42df85c10b2e0fa4864886510da05940b088990ff2125c24a812909f206644578815018633b62d085a71812302c27085571cd12ab6305860d096212ec25e948d284e39d2478c037081e5232093c60d0c16389430282110f360d5494a8d5528ee373c093802924fa33b2093c60d0c16389494a8d5528ee373c108879b06aa181493e92951aaa182c3068e2528ee385c07f92d5155a059c305860d0b7616f42588e83024e52343fb84e511e2370c73a4aad8c1a182c71292951aaa4b540b394731c3e5134a3b878d0f364ab438e8ae30c165154732860d25aa1e7c10a878d040612ec25b948d1cd20134a1092a91cc634b40798deb0d1e2ab2a3bc60d0b7618142d285a30b4e2004924840d1b8e334c204801301fe059ca4690c9097612c42548dd4a8e7183430582971c49513e2138e62a89b08443cd83550c16183430292b9081a49f46e752d58b4a169c676880119a54a56306860b1c4a046469182971c3d38962d285a71c4a20046e552678b4a169ca264ec79aa206146a881091d8e010c0ea81369d8f1f8ca274eaf8baa172432b4e1f8b4a169ca434de1811a0ad2274c71909d135de149829919b5337e6a887e3289e337c29281d523e9337e66f8d5089d3061427492ac9aa314c46898ec71aa135962d185a7011e10926b0c04709ca0fba689cd231a2635843ff8d769ac3348c6b08d651abd358668988b51ac1359669185a71a26168c90f84311ac9348e6b08d1303ae16842d1858f09c63582689cd610fc6344c2718d2303b24e026b7c1832905348e6918531053a347a6b0c9db1ac21f8c2d185a71a2635dc6b7921f086a35926b0c7e328961ffc6894d59899e5152621c1030d46310a3f1cd61289235843f18d591c3e3abc26f8de09d5f51ac6f04e1f8fc6356470f4aad8cfe037c5564e1f889a35ba6f0c44b1abd135626a94549ab31f8c6b08d590896111472047e39ac235dc3f18dbb0b46169c20e85c724cd3566273946a8fc73584298949b1bc235646bb8deb0fc651dc7574deb8b4a169c306860b29291f8e3f194731bd617ac12385a30b4e387c310841c8fc7020ca398deb0062168c2d387e305320a5c1408d091c62376c01e818125aa036c05481b1083e006409b4e1f87b220a446692950d461a741c28e1f1d3a3b3a6acd4991ab23584a4c85a30b4e10742e3844d0896382495a8df69bc33584a3994991bc137ae16682c11bd5526ea248d60a9330a4c298545d8c0249a2556c5a50b462ab275cc1b10b1d3586a4c8eb928ba3582a4ccd6109c63ae2a4bc03d255e04f2556caa3155a122c55354959ce220046ed54938c620adaa29c4d728a5521e306860b1afe20046cc52c3845a1eec96183c8952f16842d184eb152d3ae66b08d651d72137ca2284391aed3ae62198d5e9ac3521c75c4d558b4a169c306860b1aaa20046b0485388ae037c4295487a90e10dc2218e78a9230a7c702548f90021042a46c5a50b4e18343058dcd100238daa44c2931bed39d62d285a71bba200473a5487a9123a042739486a9133a04a4494872917012c954548988723afa734c5a50b4e18343058dd7100239a2a43c4331c91516e3188650a57f4afc3454ec78526356275ccd65086e35ba6c6c52b1b193a763558e8782120cca727c5a30b4e487a6a1c5a10b461d9c2c84a978ed6163254ac69d25fa4802298c5311c9e516c74384271d3914c674e8a951a8610b42228530952b168c2d3921f1d0e10a475c88b589be51f2429c5a50b46169c54a848b152d1a8696e870a8ac7168c90086c7036251b2298cec71d0d015634f87f90be20f4c45c80ff0d8e1b1410d81990d420c8c19085630a62051445a88bb108a214c40a93d300aa3db2a42c5a10b4a165c2d185a7193231ec0a493e10186204e4558812a907138c956548189a2514aa3fc061249151f62d085a303b6163a648c52b0e92) (ReplayFast.packedGroup 6 0xcca3cdc5a7019a085a3cac22502d51c8e2ab92aa8d8b25844b185e08c3716642ce8ca28c1b2c8c5ff811f15c11576245855d2051181633685e08b830c1405e84850fda49122dfc7bb236513e635586d689d3023415b448f8f161e4c3b743318f92510a197c23f01ed08462af87252746303c48781df26b506d60c882071055049e10f934482471ecc9e140c1a8f612a2040c0351529015634f8320805f1ecc113935127c10016002802f25a25004673829f1bed00be00282150406082c0178081023206d402a8123281213940798d771b1e030468c8da5199e1c6406f927903ba296a091d4891b29015600281231b2a0a4c14c805519cd048e7279421281213949bd8123024e367c2158da4824f0a6467f8cf1085233d2091cdbb05323422040cd5109d2084202ad4091bed00be14b82a11b2a50246674005800a0a741508055000a0a5c24780810bd234643f1802f036a04041f4886d0ff204a4060c5a10b4606c4a378330800b08442748d51036a00dc2f483e910da1fe424781010e3200141c1815d02460634040927909f1001600282110e320cbc93c84e91aa200dc2f481b507d221b43fc8865091e040404085bf06e24dac06082931a3e504470440c1800a049c1ea80c1042a080c2d185a71a32362c6c38db1053e09343518437199e23346cf805f0c4203dc212800900fd16fe38c927909d235441bf815d031a048c27ccd7726d60cc668c81b71b610cbe355834106620cbc00984f88ac7524467d40818102123e6ac848f053e33eca0082931b55123e6ac8e0481030204a32848f1aa2337c2748dbb052e38c2247d4650102158c2478dba8ac751942b185bf28ea36c22dfc5a3286210bc6cf45638b4650c401b85e9036a0fa443687f910ca2264080800505260a5c6bb81290362350c6ff8e091be236343028dec891f0a4c7084081810213a46a880370bd206d41f4886d0ff2040438c809d0c7e1e7c3c686910b42168c094806f0c3a309c61587b327810206108829705420a7404042119be20a7c1498ce12802363a0b2cc71192611ec55140819b0e0156a008cda800b00143f18d131aa2346c6bf94811baa01540b28ddd097212d46e688b51bad01560028d510fc6346c6898d7f290237542f58247024e0f5406082111bba015434e815d0102123c6e6860d260a0fa437f8865290622644668dd70c4216fc6b28ddb1ba23b1c6c68dc6891f3774a408dd50f2a1e342d184e71c9e22d49bd8dd11bae376c3b78c908103001468980811afd08460028d511a2635fc0b2c4e9010101560028d510fc6346c6898d7f00aa020614b8dca80ab0614571818509c605946eb4005836a186c0028dcd0bd2432402a8ddd010206d4108879b02ba4ab438c8dcb06ae0d8c5fa4417a80e2fd202ac081036a00146e6860d0bd20fa443488dd00aa375430d869d21921b140ae85c0810306d40028dcd0c1a17a41f4886911ba21b43fc80551baa02046eb84e11bba1a742d08562810300146e685a30b4e10bc6e89449243e376c2268d1a800b001426f8dd71ba610a46e88e4f1a3651242228dda800b01546ea861b036a049c2d185a7010250246698dd3005251ac6e88457000a31b42f2852b1bb651146eb400580a60f5406085a50b46169c22b8a1718d631b49c9848f10f221c40028417119d020602a8dd5036a049c1ea80c10b4e37742f3869d1ba651ac6e88457142e103c66980812726188443b40818052049c02980551baa1a742f3861b036a0f5406085a30b4e285c9c98c6d10f221c400288cf0102105c2128dd080ab06d408c8127042216943cd85a30b4e0f84244920706b201546e6840f099a374ca2a86e7095206cc2ea801906b610946e8845718d630dc3748149263213da02ac5a50c3606d409383d50b4217a4306805528aa1b9c6ee869b260a432437f941480ab0fa443488dd10da1fe443280fb0b4a168c1f092071b8e0934244861b196e165c26584cf1bae377434f80548c3716942d1810101fe3754a288dc68c1b00dc01c8d131afd181602f834123be174419784f986821e8c10a84f8836b183430281b50e46186c14c8ce68c3712c4a2a84bb0c351c8e258860d28aa181439184bb0c4a0a5c71647238962183430281b50c4a0a5c71146258b42169438c818d0a4d183630281b5291218142f58247036a12c408c812707aa03042d285a30b4e13142608d7b1d8637741f0920709521b9c71080fd0032004c2e8869b0baa1094747860d06420cdc13b460d907e170c31294451d9d18160da86050c1a1c8c6ca84c51b811c8e25881190b4a168c40984c50e4635ea409c4b10b4a168c722872389523724373460d8c0a12c4a2a936b1b5518160da84bb096e12f46ca8e591c9250046db86048c1317fc6c0460599ce0a8471141b5824e06d430084b10b921b9c2fe860d28fa103c30441b5896235f425881270b4a168c0da86052392182454d84a88c13182467d84bd152e343a304c4b128d6085410182991a32367c6d580f310a63692302c6090c0a12dc6d5861b853233ea306c60d1d8612f4754460d898612dc75946098962515430284c31b820a6468746059b620a6467f41b5896249a20d9c78d0b4216943cd92b90e3a149a02ac8b9260a43243638321036606d402a856f2909049e09392d50c0a0a7c6fc46058b4e1694400812725aa0a7c6e245c18dfe)))) (q (q (q (ReplayFast.packedGroup 6 0x39d479a5395a5ca152a9b1c0ab038a481c9adc23d0f16387c0658ee127c94c169338b70a55b032c2e585c50f421e7c11880ab015a05c40e283a1042e421c576426d819a37b401d81dfa55a02da0dfc1bf03be07020b8c7a10f3e476c9de821715da0674136802282db05c40f0816ca57307a40dd51cf8a361b6a770c7930f3e1e2c3cc91df242139666f88e4586160c5a6f8d30516e137365488df114d20bf45ae4d7f923a37346bf8a68956f200493082e894eb3034541847b1855214e53a8311239d016e429805b1cb22adc4638d19053a4ae255bce5900b6496455b8e4505070a7414190429c8b35dc14e9394956f41e483b82bf209635dc143903a94ab1ed4488485380b639644298a5494eb01bc528836714e929567228a551dc20a6c95c4a558bfe1e643c58e1f248208e438e8a551dda4c1252ac30b06122adc1b78a54a5734f3c83c4e4581ea2472429c05b0f16214c9208e1f1c89473e0378bf706ce2baa539ca73061e0c4417c8a6e9ddb473c8ac868122ad214e72c805b24b224745ee80cb01f2214c47e8d771dd9214e06580f9046e214c94593d6a52b0c1c924c36f15e9421e0338276a0a70c1c1858c649e9b3d348294e258b8e171491b8e2501ed347e3248d1e922308944884f5d811649226d5c08f016506a60cf81a907592a461858a9080b74ae42e585c70b8a016c84383cb1eba19dc60b80cd01ee00ec03e80751b564a527aec3cb0b961e843cf80cb246e00ec03e8dab06fe4d6c10b83451eba4d8a9add237239700ec8d9508780b64ae403e8dab07053d760468dca9b57231c8e5405b8b8e396495c88c71b8a24747ae8a9100b6103c6d5405b87961e843cf803b210e3b0c02d8179042e033c05950878f261e7c3c58cdb00be0dc403f4f5da6364d6c9cb808d073a4eaa6d5cdab210e10fc7ae5397a12a0b2c7ab53518ade218a5eec30b17b94c6662f847318954ae69cb92b9263239642e385c526a219dc5ee80cd079603e29a8d24b0cea37b41838c4b18be11cc9a84eed9dda0a7c9cad39521454e760359246a7373bac1438ef8a7331c641c151df80ce477a9cbd3191b89414e82982bd1eb94e5615f9050a7270c2c982535ba12a4c6c16584e91ead39c60678e7095470c2455153519dea0a7c8494eed9df60afc7764f4d85960afc7a64f1f8f6a089478f531ba12a0afc8275319a572496407a5313980a392461552b9a5723964982c30915053b0e1038ec305d14b960d681a307592a465488a82a5bb0e3c19952d5a5aa08349ce52d58f421e7c3cc821727360d625eecc0505ea2f4a548c2f717a529ce5ee8a9105ea29ca95cc30b1cb1214e3c5879910a62a5294ac37f252a4ab6047840d08d54a563d0879926c6008c1ac81110f35016e3d0879f007601fc02d9080a5271b940a29292a397103c8e552878f66089c2d95279800e50ba72cce5916e149a62398e209cb339646e25267862a2d9218bc31714c147fe3d087930f3e1e2c3d191ff04ed49560ea80b4a4930714057524585fe2b12907c14516e5481e17f8b4e9c63171c2e28e30a3ff001c8d951df868a09da8e5c7190c0546ce04581c5016d3f6642293e69b8b3f646e290a29fb31a0c34090929e3f4f4c9fc83c49bdb08fc2e385c5107a37b2763c0c311d93b0e1c9809515d93ace1c982b69cb339645b84ea9878a519c42d4e21844a3882747c31515953a0e1ce82b69ceb19045ba4e71811a0ba2734d27f0b6539962908b6e9cb347ac92c803f1cb139761cf83329cb30c5417f831716ca2d3c9128a609c9308b47104e45846602d271bc107026d374e6e9820d01e138c69258dec9c4b033433b4863a17e48c44314e218f763f8c4314e1f847a490270bc315171d37e63978f1e9be32d3c1828a609bdb027c33b4deb873a02da6eecb4f06062d926edcddb060a0c0c5314ddb96a60c6452f4dd783b602d26eac29f250d374e2e385c50f4214bc078879b019619da6e8c6e50e15373e0d6854c9b9b0c5c18a8a6291c74b742d946878d0e1c2c47d88e29b97032c1744dc9918a23943434dc786022d726e2c6852129370e0658dc1846203e26d5c43d088a3d4a6ccc08d0165363e8c591a708663f426c6c03b0165362e0a38b7286471a7c07f83229aef171c2e28d769b0308c4078405581fe01526bfc313171935ee47b87089aef0b8c92380110569356617182b29aab067408b42118f5e0842621c3d9188535462f48e8299631e4c6584d43860a4b92696c5e71b851fb611487ec9a471ea4a204d1f8aaa4f1a68dc47b273134669e893ca99db08849f14cdf8f5a4e5266dd3ff23fd1c8e11087228b8308ac2e04cd38bd24c9265dc0d3239532de062931a93b3066c4ec45af8b3216ba648c7cd248131c6268940e98db08d49dd491787a6245a47ac24711e9218e3dd8862986f046469144dd89ba5012607c0cd24d92fd62d18fd8964707ec10380f695d30bec179899495cf095412983a7157b0ebc0d0839a9537011c99e4a978c024972040c4bd01012a569eb828f053a3be250bc5370845016e046805b00be483c57682b092c700f40c1813c92c3023404491e688bf16c49cb845e91e3068c2a448b58f321e4c35b92e0915f08140fe81dc90f3019410b485380da1c742ff882ba7ae204e14d82a127b91fb618083c324aa242a3f1c2310192085a3d1d2a704ee053498946af8d5e) (ReplayFast.packedGroup 6 0x2422820c05b08be4104179866b17a1410622f82f32081411e9ba874ea083016c3358669179211cc8234bdf860e0bcc5ef445fa082148422f806ea08f1a4c2fd866b0b8a38c460b93c69ed30a4c13d8f0496b32d941b68ac68e1b23bc785445f80b61a4c2fc85fb0f5219ac2e28f6908be143c28d870d158a0dbc1128f7305f62d645ab81470dc61afc136470d80b6401c349863f0bee17ec2e2866b0bf23da422f850f27e6153c28d870d0f522b2c5c38b851ee60dbc37186bf0e1223fc98b880327c205b425d918905264222386c7a90f16387c1ad931f0ea2243447d870d0526411a98fc6bf16d1117e02d86690cd6117c562924f274a0bec5ad524f85f62d52562c2fb1589410602d869316de016c334904120ab11cc5b350418b8a016c33585f91ed217ec718d041249d117e22f869300b5117e3d4805b0cd219ac32d85f70bf641545658b8b17062d4c1b7856b044e031423985ab08be4f1c71888c3117e0fc403686bf1b9222249df8b8516ee32dc0a38b89170e126c861524fa12609ec8635245982e4c7a82acac700b617e4803878b1c3e17141ad866920aa4914036924e96ab2d542398b5aa0830a4c1439040a49f2dbc5b38473277e051c2868b6aa48b1044286923ea0ab0d6c5b4877916dd3dce14f82850522410a785c7a90d7e3c2a7a6c6bf0f5241549e14cdf9ee63d323bcc2271a461afc3bc8cdea47b160c3f45055a6721d426bdccd50e11354e1c682b297cf120423b8be694df1ecc2d94a63a7f635ea52fcd5314be0c1c1798a6e94bf298c17d8a5e9aa70c246a9505382b20d62825c54d09961652803c05b0cd6401c536c30905e629b2823c287208d401e02d866b161d3da660b939d08213d7e9ba932a961f298417e8b4e94af295c17e8b0e9c6346e4149909694d729ac17e8b5e9aef01f46bb4e258616491255cc30915712ca6594811f18293746588811f16d137260a289df11f605bc14f8dd080b7016c6f8805b1c89362e1b9871c8433415415e8f5e83bf493c955405b843208f402d85c70b8a19541d18d8b0cee03347188e2500f2077a6e3c30b240d362e10c8dc724952ebe5dc8baf0f6e362a6e3c0cb00b6086411e86550746171484080f698bf317c7a882bb1ed1317e16382bd20952cc615e8f5296370bcc5e94219843237246bf8b1b00fa2b5c57ac30715e92c6e6bf805b0f162c6c11f92130b712c6e59890ab0cea372410c806d00b617dc3c5879916361c7428a835b060e2e645db8bad0f76051c62ec47316e52c6e5988d7f043242ac33a80cb1b920c1c03687a117322edc5de83690f7631745d6807500da2c6a62ec14708e64efa58dc50d1b8e2e9491e8b1a966308646bf807902ba42ac33a80cb1b92016c2e385c50f162e346258c5f27a208fc59880f70b72195428d852123de02dc738808b0af6313c82980191dc2317408f9295027210548034c5f80da17dc3c5879918be089c9fc871d0a2a14741ad8c57189e051c9e289df11864c642b285aca7f3317c0ae806d20a64a543d993f918ae051c98c8b72a7f31ecc3d0807500da14346e38c4f247a2cc29f1c48b09ed4f76118879aa42f485c0b74dc9862a35fc85586750432016c1858dc8a7771c0c9df4dc78462371c07b4dc98bee18fc3c5865b0f322e0c03e8e8f0d0e385c38e85210a2a0d6c5c5847927751a1e1b7861d0c7e196c6e48b8b0a1e11d45c386e30d0d372623c82271b914f465ea8654a7970d846e84ded823213c210ccd7f1bda4f2c1838219215619d45cc8bb700b617ec23993a2a79735fc6f68219215619d498c805b278f17ec9d153c187064f5a9d1d3a3053e0a4c77a4219862a0c2c6bf8ded00b617dc3cc878b04321c741ad90ab0cea2e0c31f865b171611e428a852527772e2c5c38e8f0f6e051c1138b73053e37229d2c36f1c414ab62a58545034e4a7a6e9c0ab02e108666bf8ded2156016c31f8e171716187432a8675170611e42e6865b1b9208641108dd3255a2c4a9d1d09305223cc299cc8ef11f1495e3db85b2a4671edc2d551f78ada4ce2343c7b10d0d376e2bd854a9b8f17342e5925694e729cc6ed8a691b8e2e32855cbdd1bbb37745b8405b8b9a016a7b2cec3042d3cd637283670e1537263db8dc90b653c2e2b887509cb315ac5d44d77819a4c225aec111042d2166919885896a301bc8fd8b6a84db05bc8fb870880b73964136805b047a389202dc26d00b62d441648f73058e35dc13d8f6496a309b472c9267171a0bec5ae867501962e6407a80f700fa0864118823f15ae2c6c5db856d0f7611cc2d888cb10c24b12136ce5900b6171413682c905763c2c13d829116a23cd42e385c51bc2305c855535b815607149ad4f35807642048d980ab26b53c2e1368f07860e0c2c6024b519e1635dc783426d9cb2171c2e2930516a209b49d1867684db3cd413653a39e6a17148408dec9e6b076c9c44b5196e24c1472c809d05fe3cd41d1839f27462c3c5ad8b510f6e088423f856d032e4ce29d1c23d074617148408e30a6c711e4566923d17253cd617f930500b60a4413d82931cb2171432d93631e6a2c3c5af8b5b0f5619049d2847f1b913cd63c5823d1c3e171458890811e6a2dd2840c78b047a387c01d80b7236601f40468ee121013cd633a85c50f263cd42c892e51dc239d47834f358b8e47bc9ca8f35172e114c5d84f358ade)) (q (ReplayFast.packedGroup 6 0xb7c0f0833b96ca0bec5a742df80de0c5c11c878b24820b7c1d18df1073a41045b4837106b619a40f0865b06762dd42b3890886772e5c5be8bbb1702167c37287a914c50b7e18b904116d208e43c5924103c219a432d8b1106e20d6c5b78b4f16ce2d842cc87b325b608841db80c504d21b9446188bf1a46211441988d1200e0cec16f838716c50c5e563806f062e0e244cf904100b619949f985891255267e0f08d7107124104332805b074624ae32b869292131ea45a78b6716c62d841db859f0e4e1b94976874c87130c5c28d8388914b167c4ec872f170d14d610d853507890e261c48b1090232e0c20a8b8887130e245ac88a5062e4104408821b1ba24fcc2a7857b16ca1ed41e28b6d10be06649c54811843637440f0881116ca1ed41e2885b10be277c407816b03d215cc0dd48a587120eba408cb8516ae0c045324805823e08942ba89090a6b216c42f89df101e2eba1c4c3890a360c5a1c4c317071207848208b0f09934fcc3b6869287130c5c12090410cce078402d813b1ba21b6c6f88389248a09847f74389862e0eb46f886db1ba24104772835b03c21e4c3cc837f14ae2f84535821b0f5215d466e899f07120c9c35b8489099222944088805175d0e26333866503c2016c4958fd925c10c5e5a8831707122b5c56c8ad5159619a45668473134d0e26037924f16dd0c6e20a819b0e5e0e2429a8489063622d295cc57f20f5267e1f083dd2186267a93fd25d23c200fc07a524f862e2d445b28b71274a19a40f0924ea4cf11cc5c148258f421e4c3cf879925c2488412982551049495e19392e082ab0d541a98155248d117e22f8b84862f2b1c18b806ea467083407c4317862e2dba7f7cfe704f63fba24ec159093a0d649ce90c2862f3a3c18b878b23f70dfc70f431796a20c5c8fd8b70a3ff083407b51fb8cd24152710c7930f320c9c412ce2106b1100e29386670cca1e640ac835904aa1a1c86183dd26aa4b84201840d018e0ca401180ad01e90c5e3c58e8f1c3e1ecc113823d06b6078402d865b0f3229bc45f888920821994334866716ce2d3c18b882516d60fc40ac90c30d0e49141ac504196a22dc2803c39f16e93f6617e89889d1f07845874be197c22d5a33bc5d70ced310e1268c429c4308141cd4e17823e35ea6f8d31f16e9374e3158650977f094412a8352976718d46f04bafa57205aa5cdc727120e1d325c3c8b311b52d460f08dc695a718ac32946058ce21812568c7a90d7e1c22567c00f003a02da55dc49f11e1269e5ac8e48900726544cb85e08d0f09541f086b50bc107964d289a70bc1071e0e380b683c3079433581e1261a35fa0f2c66b03c235fc3c581e5047e1a1c56b8b8d044a0da4290851b0a1e16e441e8bbd174a2eb403687b5028e1b8c0b787fb1006229c47f84f72786122c35f8bb30af62efa343c66b03c235fc0f2823f162a032c33a8e8f0a42143c41e80f71c2e01b403c87b106de0c5430e899717062e1c34391fb1dda086c1c08dd3162514b60b7829f0e150c5e3718147044e16cc5b988c3053e519a0f2c66b03c219d40f28ad717322edc2398316867b089c08f927f25b50c5e5c683691c41079693381e1862e07843c58e1f06e208f406586730f421e7c03e922523fe3b0ca0541e1867a146c0f0866b16e1078619e83170f16387c1ad86750f26196c28e850d159e2b3456c8ad515a2167c23c861d0f621b8c38588ff11f648bc98b888f0b6648cc0f181e103ca08842a7845d09ee234c55d84130a5a0e8c9ca8ad2962b094c1288dca959f14345b7878b1c3e0d6c33a87b7044e2b3c58a8baf0c3a2d4258ac2270f6e1a1423c8b9b23f62e52567c06d2495253e6e88ac6867b0cf418b823d019619cc91b8bfd210203e219ec3170cd62dc43c58e1f200e0dcc1ad805b0cea145438c8acf16de1e2c70f835b019608f433986750f6e0cf423c923701f24d6c036936316290cf63db878b1c3e0d6c33786730f261e647ec88c3115621146f8894f12a22b2456885e10dd2052427b833d09120c6c35b4df18f16387c1ad8673044e2dec5b98e6900da37449ad9224959f2b3c5d18b7917262e7c1138b7b0f6e11e46f885b2a00f1e2c70f837f0a4e0564037878b1c3e0d6c5b480cb0f421e7c11e821703222dbc563877916ea0e8c6e892e316213f6692b923325b6089c2b38abb07462b6a6f8cb7311860a147ec492b925624a42f043178cd60c5c6f84a9580b6194a14dca9505364f5a5ecc2f317b1117e17d8b5680b7016c80386692082117a42cc85926353d363d68f4ca77f1c9c35f874ca1cb036410b50418b8a1a4c03e85170bf24c2420880c9080d3d362b585aa996f01f407a4be185fa29925aacb551c612d7e04882b48ea31d44179830717c11d465af82fb1721117e02d875108be1a4c32682f316e9222e4ec888b196d2f7e2a682050a15216616490e48ea3117c02d866b0d2619345eb445f88be0bcc3a8805b0cd62b723a8c45f05e64104290805b200e41043a8845f0d2618fc9f9854f0cd62f7c28d8bd90d7e21642878f4c90b31ea4112885926553d365ed836f1e992f661838bd8a6eb051c4884751a08214843a850e5a1ca0aec84a475180b6401c82086930c7e1e2c70f93f308be19ac287851b00de0d6c2a782f30f524dd43a8890d11f64f0c5e653758d7e2f2a99cc007002208c405b532b86da) (ReplayFast.packedGroup 6 0x1eec98348eb8d1623ac43083c68d131ee43444ac3957e089410f8ac28943069c25049f388fe320a4b5c9f312d5312e219915091c7137ca2e41238f66238c091409b840a083404d91d897df08ac5f74c418d7e159c96c4919a51e468c48c844d089245ba601c54d0b192fbe05191f697d310547d54be580e2430a5f1c5752669191e3d4864697c319043a745578aae3db23f4c57d0fd12f7e41c884695eb0edc57a48a58ab22292537c22b14dd2f6e477874a8d431ecc3504bd7822a12b25e9c57b0edd2e060378a7706da2942553d35917012a360fd85b894e3062c12141bf901e06fa180c301151a29c2180caa7060a0c0462b4aa797b60c645f74a8d951a0c0c5534bcf801a006c0584bcda48207f41ab4bc98f261e645ef4bc790060d844ac49f394260d7c4f94b958f421e7c3cc8359042e2e5496e4bc58ade411a5d7c5f70c9d2e563d0879f021a2d725c4c23f170f033407b4b818f6a0f1233bc3dd0ced2d8e267854896ab042c09c4b518bf21042597c64123852cae3088406894312842a6467787be19dc590c0cd08d52c7e23a8b36963b1ed475444a18a9612842ca4abf845a08841138abe95eb1ea44524add83fa48ca562caf304362cba55dd31908fe11d462446778ba619da535c6330841298e6018c2b06062f424dac08b0112085a4c4c18d248123fe9f280b482e305c44c488fe934f1e843cf82e305ca3d9247fc171134d117e3d0879f11fe2d7c90641c78116071a0b8c45f02e226d49868b1b03c126d60b88cb7046e01f46bb866711fb03e4064851f0d264dec179c4110a2e101a0d4c095042d05c60f081a902e20bcc56e480583f64dca244c6650cad0c6e5068473140506a60f082f303522aea0e0c7b506da12220d4c06f14c620143c58e1f047a19940b881e100b606a49f993b30a9e36dc47e83a3073e2c842bd876d24fe337c04e8acf163a2f2c4d6821b0cd2016c08f81c1100e2f245e78bc5109622c418d48fd94c620140d493f302e21994333866903c2016c3c9851b0cae08f49d9927f19be076c2c98657075a4b9493f839b19be1a1c47e480580de20145318171158a26d458e8af517a126d65e38ac500b62cac1b686690f26218c9348553136a2c7c4db8be514d64b82595cbc70cd20db443192690aca2f8a57ac58927e52b160f08bc7158a2bd45e88b218b0a4fca57ac7b506da086c1e2885f101e2bd49f9854f0af614d408f8be9014e4d0257ac36d0f6a12245f54ac586da15b4431492b83fa47fa402c66500b624aa3efc36d1009155e3ef874e8a5b16646fc87228353078417981a88807155c0cc91fc835305c45e88403074605c458e8171035214b42014abb82e206a45e9452d8f66089c0f0839f17a619a45e48bc5032e11cc595449d9faa0afc7f2440382e22f44531878b1c3e0dfc0b881a914c612745e9878b047a387c1ad81e100b6100c5eb82270cce19a43328793135a26bc5e48b1d0bc229ac5e784731a3d100e5eb86670ef22c849228402893b1e2c5318e1f035205c45e9837f0f16387c1ad8bd117ae086c4848bcb0f66199c0d8805b0f3215bc4d689af25562aec97088c313be23ec24e8bcd0dc6051c2964abb935e495c1d64a6382e2269a0efc56f03be33b24d3ca6d03c124263d98a6291ff18d415941a99b8e05c60f0866b02e206a422f8af48913047c2b985348353016c33589a7091206a411f8b15019605c433981e10f421e4c3cf878b0f32146c287883d17aa03dc2dc890900f202dc2bd92970032022c73884a9042e49f41a5876b0d6d12260f0817108be06a44d383070cd619bc33a87930cb6319463387a91896167c11f80cb0a36313c28780f7252a1afc62b91ef0dc64f0c47f88f7262e4fec9f08c410912373c96b49a78cd605c44d341a988be06a247cccd50e151c36568870d11f106a60d4866b18552ae616482c71e8d06a60d4806e91fb47bc2a641a982e2117c2d4866b0cea078494a81a9060e4c6219dc2e311f90cae9e793cc835316a4989417193120cec3398171074606a484092368353492c4c441718f16387c11e80cb0bba176c3378673249601d403c837f02e23b846e592d509d248da0b8c5dd0bb63b0c0d482e302e2008c19583ac95470b2415d8ff294c70cf40f48a6294d7160455d4a63823e4b8a4d3c91d03c126260f0866b2725200e4ad836713c91a8653786e30d410cee02d833b162a200c94b490986160c1c50848038cd6275c22fc30b03c10cee02d833b08be19ac6bf878b04a6094417481ff0ea30dfc920433b8f320cec22fd297070f0f741ed92b308210cee129825104aa4ea218bc30b15710b7e1858aa283c30b7c29281e11cca0b7a0f0c2df0a3a410474786930cce19a40f08317158a2b34565823d11be49144844317a0820b7c74786930c7e199c33281e100b61e2c3cc82270676387c38e845f062e1ae436587510f5a159c7af433b9d1e0d6c19d90410d26237c0f090410cd20b7c3338273070e200c4d385151311269e4d38b60933f267c9f34a5784d24f9a4d3c6e904d23dcc19f899fa7424f124c4cb95121311cc718480385be14545bd43878b522d5219dd04105be199c33281e100b61e2c3cc833b1c3e1c740aa86ab062d0cee0f082df06e60cea18bc38710050b7e18b851f05bd0e263b3865685bf0b7c2918316870f0e1c2f08ae913110e1e17d898a85bf))) (q (q (ReplayFast.packedGroup 6 0x1f5443383f507d2131476081db0b8e0a641498dfd28564cfc67c4ecb9ac650ac6b54ec19a6e34446388d2a80071314001431f8d3e0c7a758c4c5099639ca746c537084e3a126dfcdbf092539ce2cd859d0b3232142878c8e89af135c92f4e2f89ae38ba027c59f0b3a013c03083f71cdd1af625c86bc9b7f36fc25f84b9087e109c7394dbf8bc610fc21d84271b7e39cc35ec3e90d7a1242739c5c71a823adc742942b1d55395e75e8d451d1250ac75644918b36167434e84909b7f00e46da85fb087a3b126bcc03b240a118c047853d2412085a0a6c69d197217342e5859b0b3a126424880fd020212c46ae804303ae008c0588139029a05fc3cd4d49811e008a686c6831be9124e98c8d790b3616746868e57006e10fc21d843d084e35247608ecd1d1a18bca158eb1020212ec249889f10d20fa42fa87ff1b7d34362078d0d1d964c646bc93351d6239cc43a889f263612c4a2e82991b7d4cd699a85c70bf23b34222844108563524760942b1d194cd699a8d49008e3f8299ac445085a110c7668e8d1d8218bc2698a1700120fba999c62f142d0fd62cf859d07e94c6e2cd859d0202124a739c59d081e102468683fb1ce54c6698c931b1d194c6698c8e57085610a4999531ba66a4c6c6a45335a632395c222844326673b34a3c8ec0a6374c6472b808f2636075c76084411d9a4c7e273948aa6374c6472b804b016d4c6621f843b084e3524760942d1d190c86351832085bb031416e5317890a11f46054ce98bee33a298ac57b27114c4e1de86f10f494c3604c941ea60f1bbc38e53038f9619a42dc81ff08dd3dd602d86968433086416382bb1ee94be62eb85cb0cad4b6e1ca93a6a0c719ac83192db05d54bd64f092e313994bb600880cf04ee418a971c6bf00dd1ac634c92e308411ab635886ad0f494b8e06791e6a5bb1f347e952db819e0ada96cc63f24394b5e35386a50f494b562ff86de97f31cdc1cd41358e4a156c3a5412f825e04d4979430d84520c341e3490b818a2fe2376c66104d2242a375c6ed0dd6178294cc36925314b1e32e847d0d154afe11f87cf2481335618c8cd4a5431f2c34b529980e60c4c9e292f924511e560a386e30f6a0f2442d89df115623ec3ca93e1097a1c2294ac7c91c3d495e3db9256a51f1ef43b7526987fa4c0292bc22b090a16ca927c231247b1db40ee52338cd2489e3df8696a41b1f3415250a5a14a09f613e8297051640e2905c6150f49301e3a087a4833f04c409683bf25e6085c0cf8c06a17b4fdc01192f300be0bba41dc27b051e42f2178c25105e10b76330931510760b723fac14f031d04863fa8120a3ff442489284c11ff1401e803910d226e13147fe51fd8982442a67ec5c519f9097e23e825ea14b44048529058a3ef443489684bb1ff947b63168650a3a71e4c3c3869098af08b462b45af8a9e16ba8e0c14f070520ee447883a8257001429841258f8a1a5a001c12b000604928bbc4c5150945be7c282c121b5456e8878f8508664472040c5f3010145462a8920a9b5b337c6d64b5583ae2d526edc7351bb5356631a8d58a29f1cd491e51478c324e7286ec47d25e909f685b827d20cd42be30e8ceca14b0a048574fb3a2ee3e667d9843d088a10ac7cc4f959f2a429421e84451f1542967c7844b22893e568ac914d087e3e52850c67507be42845354fd9887610a48834dada3a63f6486e82c11f0d2de66d68b789be3428c6f88fcc9f673ecc216843f22dd3ece7d184271f65428600d9296a00b38c4802504182f2085a805d00b15753b8e7719040a10305bc97c83c2a08f017c7b65043897a3e727aacf57084e3d52820d1c1097640ca815d26f1ed93b8e25c84c51dc60a048154ee3897213147ef46c98be200dc26293030d91319e7718c67258d40a67c282811ec1402e18a8a2508e62922804c44308924422803d007200612fc7fb5007898613048895005a0c2449c14090b49fdf4ab4a198019253e4a62770c23f24c9184e30982728d131a2466a45ad8f6e16b26d0cda11dc13f8e269945c9fc313341f74535823e14d27ecd1d3058643727decf1d053241a2344d3330d113da63d0879f02264a7a793c5f915a53c1684c8fe1097a42826d0cf731ed24e6a542cda10bea00e45424f018be2429277cd005201612e48044ef1820212ec8644eeb8be644f2144c2891e023be4775828b1de13c06780829704fa3c12780cf011e4d0a267de82a105120a548214fbd9f7a40ec14690769f7b0a6413f90bc9edb184c9234f0185023c023ebc7d70be617d488942498492131425d915a8493453c25e914680b30164124808725412d5602184d716a93b867b28f1b1dc23bba7b2cf65244e40e27b2c29904fe42da7afcf1b052e3bba771d2c7097a13148854ebb80163aea770c29905023bfa754c69d0d8d3a3e78e8eef05863c22738d1290586435a732c08b016d37e63369205164137c616090ee97af00dc262923a8d6b1ad45eb4dd1a72e0b247de82c7272d373e83082cd1efd33b683390db058644e2561ccdf03c12afe215843d220d23ae5618abe8f731ee432288ea958b1edc6764abf957e2b126e3c7a10f3e35c608984a89a47003400d80b699db11fc32291ec92d7200c4b54cdda05212e48084cd58f720f225e3cf850e063e22401cbc706da200a633cee31ff5315e7f192288b5b4afc2d64c4f845a) (ReplayFast.packedGroup 6 0x166c2cc864517610746044850f0c6618bc2cd859919561a3c3df858d09be10f472640898926165c209867f087a11b42f1861f197210ac2228e3b1a4e023c24c8e43090e022428081d10c6e18cc3d285b507fa167c2cb859918fa143428a891518de2a7435f8c8083a3140c65c859723de4814231853d042e074405a40899c76023c24c8e430c7e16742cc867923de481423080890af21a4c65040898b3a16640448c87194236d434786bf0f7e3292044c59d0b6e16d42be80890d1e357425e8c888cf3167c2ce85990b9e18cc33c841b080e31d42be92788cf3166c2ce8599193235e464d449989f6132c29b8a170baa129a243c43d0cfe036c2cf85990932226c449848689331a742cd859d0922126425884bd01fa471c6ae461f881211b22f1c46d0812104c21e8e470882104a236c413087a11b467c841308da000c2f184ed8882111427683ee8bc711b42098003092612c422084450cf213b60238d3c88db104c21e800309da38d426f844508d913b6209867f0856124c21e85e70006167c2cc83d50c160fd443a88730faa21c444f889511ae121c30f844501b613b42f184df08d9178e7218e3b1a4e023c65e44ed8bce132c2368e3b1a4e14dca1586b51ce6188470a86bb049a233a236cd7d2392517427640618b3616742cc80611909104e20985e308d91fa631785e08bc7000c24985e309625174a458d7d0fd212f426185e30962000c1f780091afa4deca2e87ea8fd3331c14c8d4e8bc7000c24985e30cf200240238041009a10243f484910fd71fac43ec293053233623f5cd171b5236bc21693331b391fa644d887107ea33ac14c8d968cf30fbc20484df099a399c75383f51a7612422f1c4930006167c2cd859d0b32153c2f183ef0812103c28d84cd0a1a31d464c930108864fb462286790922226c43883f519d634ac14c87ff1b2d19e62ce859917da34dc9db8de905522eaa2f1c0470082013422184ed89da345a236c4130006124c2368ebd0cf2178c44d887107ea225a33cc4b109860fbc0258d748bc7000c24984911d5a13341f7804709af110c6a2446d8826137ca2e8cb4882711b421f846d0bc6124c2f3841309721af4248802d1136341c43883f5081a39ba209c413084e3a22209c43b08263ab475e8e570a6e175426b8eb11ae9178e2498003087e10ec21387eb0fd239fc72585e30b3e16643b68dd70caa036c33c84868bc7179c44888930faa226443383f510fa12441f480370bc521f626284b90bc51fa631786530fd2195a3f5cd2f287a34f23f4d23323dd178e2ea862f1cf6396c6388d6288db000c729846d1a4e10b42218e3b287a391a236c00308da178c32986570f7e1fa4152859f0b3616648f7914f18f51fa633c859f0b3202d406d8487112221bc7e993b71bca106471d933d0076011467282991b2510662cf859b010e18a420c45e38b3e166c2cc86210c5e18c471d8de5010e106443e887111260fd471a87e9016a036c2f147e98fd638ec8a787e88fd7167c2cd859d0b3232641fe8c7a8fd3167c2cc86550cf2121c21480db1bae391a236c0030926167c2cd859d0fd618842e7862d0c5618bc3188e3b1bca021c20c887d10e20fd471a846d17aa1fa428d8e730a1e148464f86bf193911b605a8ab308da143c20347eb8b3e166c2ce86530cae2f5405a93f30a1e15ec63994310cd211b2379c6530cae19a43df87350f4a1bcca1a414d8b9e194a001c0030c02053468687eb199a361614c8d84999b000c666814c9b6b167c2ce859918ea186c33487c50d1d33363008d0d0fd6103c66c47eb8cfe167c2cc840f0526333407187eb090d33ae2048cea9a1b17e43008cb5996a36e2661c109027932d620782991a0d225e2048e6e8fd722443ea83f50812365a276c29919850536001814d1a8217e42228ec4829b000c2fc8ec5029a11040ed8eb6829b000c02386011b6a17e476285c70926167c2cd859d0b32383434182c9029a02c406d84871122225c44c882311ea35cc220842b1d6e3a14276942b23de3aac6bb869d093203f409c414d811e10ac74240038b8e124c2cf8599000632d43f58e53088a10ac6938e3b011e50ac8f792051c8614f40a6889b112636fc68684868fd71fac72645e38bc6121a65ec1db092202c425e8cbc9b7f036c6eb4d798b6a1a3a65ac003196a393267cc4411c8d32f60218d5c996b000c72384411ca61fae2fd8d93052637d22f1c6851be9000e6df80030bc5180e21e8ebc8bc7178c21e843b1d79178e2fd843b1b5e0a4c70340618a363262027c59f0b3a166428d8c74800710fc0018dbf092617342e585c70bc6165c30187eb09721af42488025005a00dc44d887107ea10f421380610bf635d47378cc11a0e3a240eb804f197901862e685cb0b8e165c65a8ccd1a9e365c6ce806103ae32f604791ef004604146bc47eb8006180c2e387eb0bf636a4a1584271b391fae2a785c7087a109c72b46039a2e17ec21e8d44800736fc24982570c0610fc00140898086165c0588e5f011e02240458139197a4bda001c4270bc600e435e85c70eda195433c8cf91bfa02d40d881d71d9600e42cf81e703e607dc2cc84c507d221b443382930ff2224c00182970532121c3f580e49bfb178c01c86bd0b92171c69b8d2f142e14dc00c84cb095933e633c85e300721af42e4859f0b32036c24388911126)) (q (ReplayFast.packedGroup 6 0x180c283804f0002166c2cb859d0602314c5048a070af611b4136841b0b721a942f081ff0c2a11ba180c78108ce1ddc00086b9009e141c384890110c2165c0f3859d07921fa42dc93f103fe08048f2846f07fe1a5c18092d724c64a423f4c6030a0e013c000859b0b3a15ec3b391f3062a326a39ec361121a23ec56846f7888a10fc72946798d4e1aa447845078a0e180e23386ff09621b6c0004507809e12c42cd85990b3a326439a80010ed61da4283853b0bfa22b427684d789ae3af2283d2ad0d52178a233c04f08ce16742cc8c1c88cf013c233800085a70b4c9fa44678a46166c2ce8521193a2c1c6368b450ae6047c233857b0b7235b40fd8ce30281119e2ce8b45160e1ae43be81ef03ce1ddc2ba8ca884db1cd42bd87a5040216e2027c04f0cf105a62fb868e809f143c30184670a8213f423386030a8205a4234841b07be1bdc37786fb0f22084c2cb800125ae033410384b10b32152440e851704da1b5c2f08bf5128625944c1853d179e013a136c0010d721e040f381f30eee16642fe868f08224ec4036850709062a241368a528a0f30fc1368b0a82d31e4428381688a83084c10685970f4a0ff4285854108d1119e3cc8603041a119c28580010d520f8423280cd0a1e19a42cc86890e79180e28a86030cf21014258800107fa11ac23787e90b9a177436e47e987be00043f484130d5214dc30287390fd717f429d47e98e6a000410284ff0ed61522301c4b10002145436d453b8fd2180a136c36704d9128e2cb87e909461e9429d86038c06391a251ccb9087a3302249d1e509261a243348dd3094515d62ba82d317c51fa621d84411ca51016338840508dd1ce61ef85f70fd11a2600085f70bfa124c251ce89084e394a1fbc78303ce0dac1fb4493885610f471d446380960fba0d3c1a700450fde18a868882d3081c231854c809f047c0518d108003166c2cc804f00023092044c46908d61e64001c20d0a150006000808909260fdc00187eb08d211ac3c982070a99000e1fb800102d211a400083f702d22c841f0804f00061664334873909461cf63028a470906250a39cc59d0b321ce4650416982d2022424984091c9a12fc7468eb68e7316742cc8b2109062a92385c7350a991af6234846b0f264dfa2f1c5450a8e1e4c9c1449f835a20321fbc04f0b32167c6054169809e000400181690b3e166c2cc850d18de28bc6478a3107fa0fdc5e484a30c0905a602780010112000c249859f0b3616742cc8a3b193231d451c8c8702d21e4c302849f0fd61534103846a82d316742cc804f190e1474651851f160a167c63a8001011247940ff8168809f143c2cd859d009e306a236c7c10d79013e28d8001009e11b42f18e3b087639fa2f1c4270852391a236c0010112000c385404f8a46146c28780010112000c249804f0bc611b4385d1c91a8210b4742404f8926013c000859d0e721024385473988d22c843348a9f09063222385c08909261fac7468e4c8d7b15ec5468dda8bc710ec25c843f084e131473f8d2f1ac62d5473d43f788d2479427d8405040e1534071c7390e7a1782000c00101123adc071843b1c99038e071808900060fdc6a0850d11590fde000808908863ada071c00101c602240018eb70876110c72688ad1a81038e405859b0b3216740718c99083628e400083df0112000c28f851d160a328c0b481fb03fe41ec30285e103a30ffc237416986de16742cc85e300da027c0398aa481c7148c290851b00024e2440580890006124c2cd859d01c61f2c3e0816910e6074464e8ca71952106c2b886410c9e3af20e8c59d0d7e2c241fb8c5882d31e040f3859d1916313435e8afe81c7148c290851b00024e24044878103ce1ddc2ce93f102d2322c6268aff153e0db438585e31202038c5e14169800216e411a93f10a46148404484930b3a21cc0e88aa9168a15cc0b441d1a7121674572859d03a20db4600487389863ada405c00101121e042cf81e70b3a166463a9389188e121c63b852315f21af61b68b1c890f16742cc859f0a4231d21fbc36d03a31e040f381f30eee23e20dcc0cd08dd000604480030926074429b800082d307bc0f381f30b3a2d14583811f014606e40398168809f167c2ce859918ea013c290857b18d631dc35f8c7880031fac2cf859d1cd63aac243840f1c9a17c425c86bd092200041fb44879d561fac735859f0b3a1044681848700a612441fbcd3b07ed1fae204840d1a063934755802d0de717c435e41d183a21aee2cd859d183507460e886798b3616642878c248bc71e040f381f30eee47e2209c79908c2142a0e8c50f0a1a124c209853703a2131425c8d6b0bc610fc69b45e383ae145c97f41d18bc6000c04481d108260f7c2cb8599145e10f421f86790de63b1233cccb31b7a330230fc1db0b29178e04481d1082647bc21f8d408a7b003400f81388827124c00180890a6e104c2368487a56a3aac25e8d7288db022472644138a6e143c28685150b3e166463780890eee325428b83fd1602430c9808c3b17d609a48b941d18c6e18bc31981d10a6e106c209850f0b3e16642868c6e8827104c222854f0a1e145404484930b3e165c0f781e703e61ddc2cc8c7f0d7e32045fa8b370a2e2bec08f935f1016277c47d816b1e6a0db461c8c49077a1bec3e187a483a318bc0e8841381123b120e8c1d10a1e) (q (ReplayFast.packedGroup 6 0xafca0d8d250776177c21c8e38857f10047288df31bc60b5c15f83fe880337cca0c8de3080a0aec2008d90880b37cca0c82d707fd10061dd820104120ee4a2583a7074a1ffc91e43ff877e2d3a16bc37d05ae378a1fbc3e31fda10fc21d8fc8879308941148a5285db0f241fb8ebf1d2e0bb46d8925d0b8e35942158e8087930bb46d883c926d233fa1fbcebf1d2e111469f43c98a620a7c70443a98496020c3e9436780861002176c53105263822152c101097a07ce34e849683df495c9188cd483a3156c48d41ab83fa4902030c3bf0ce61e92027d2e10d2d000e110934c8003167c00080030b36013c2ce850f18e50006027851b03a2013c000806117aa1b6a030c1ab009e000c00080610f821cd42dc81fb0a921aa40f7853b0a1e3fba0f7c6a90bfa0fbc005850f253d0186027800300021ae43be859f03de079c3bb859d00c1074602780030a22121a0d5c04f0006000435c877d0b3e07bc0f387770b3a15e42be857b00c3143c2918c79166a31ac2ba8af8809f000c2cf85990b3a31d428a859d0b32167c0018c75009e2cdc0e880010f02079c0f9877718fe06ac63780610d721aac28b8afb054a385a0d5c0030b3e16642ce850d18e9069e0d581a681c700ec6a440618b3a16642cf8c750a1a145436e404f81c6167c2cc80030b3631ec0278583190216042a781d10b3a31d400086b90f021df43bb85150a2e1b5c63f84f915f6175435386a9279247bc030874b121a23ec38482a586b60d9c18e8c3880c3111403040e38006167c2cd859918f6013c2c1858103a2167463a800107de002428a86d70baa1a9c35484212791013e15281d10002358400082a505da167c2cc80030b3631ec33c81a303a2288450f859d18ea07741188a99090631f497080e30a1a013c34740e38cf2068c5108a1f01c50a9600080030b3e166c2cc8c7b0cf2068c0e88a21143e14ec071c0e30b9e1da45d786d904db4b8409240e381c61ce42a541d18d1200042fb85fd0b8e000c8f781d1000217dc2fe86f683a33514030c43d1a4d013e3e287bf0dad000e000804f0e2a000c03084e509c214ec2fb875b0db10186000804f0e2a000c03087bf0dae17dc34940618002013c38a80610eba49da030c061009e00049c381d10a7617dc3ad941c83a3013c0309387000600042fe88ad09da1b5c3ad84d680c3166c2cc8c2500c2013c3e086ff239e0002030c04f00c2166c2ce859919321f1c64e40618a1e013c000859b0b321c546564003809e1e2c3c480010d721aac354806103a21f1c3e780030f121e042cd81e70eee16746298c9d1a9a16742cd8c5306b618541b08771187907462cc80610b36013c3c4878b00021aa42ce800319310186136804f0f0e1e2c00086a900c24fb4478854903f60744103846f03ce1ddc2ce8599081214ec31f875b07fa4d546438ca5168231145528573273d09b6027878700021aa403093ed11e207443e387c10db5074600086cf0baa139429d8baf0f9a0ea2030c04f00021d7438a927680070ff4001846e809f00040e884e100c2013c2cc8c1283a3166c030859904da0744027850d191d09b60e8826d0bc613ec35e426d83a209b410384650a821e4427e854884db0744136879307fa11ba136c59700020744152840508360f7c1e4826d0fd61782136c061009e166413643c98b2e00040e882a5080a018402785990e7209b61368a2e854b1aa42a482050412104c96b426d83a2165c24d8549040a082420987a50a0211ba0e8c061009e00042cd859d0b32326451d8a39190e09b41528ca50d9e1cd436a8605270a106c2f081d10b321674030804f190e00041528ca50b3632641368735040e2d8a152c0610b3a16641528ca10e8609b40278c870b3632640008483154a03341e485e309b2124a1e4c061009e16642ce8c8704da0a941fb8ca10c820f243a18a391476166c64c80010b2e106c2308baf0a7633042fe92d70bc10fde2cc859d1942120c55280cd0c821d0c2cd8c9900022c84237841b0f262ebc29d8ebd09b215dc4788b40879316642ce867109062a941ff81b88603038c2f0841b0a9509b615280610b3a16640278c870b3632642bf8ca5000213ac2a78a3914761ae43be877719421904241874b154a243406688fb0926106c136861b0d9a1b4c3758605283a128a136c7810eee16742cc861d0e0e0fdc1ad8e1f18a90186000806109c2143c030854f009e000435c87810efa166c3bb859d190a15ec64682a5191219043a5890d0a46148447d8aff19160dbc3844169a8b21b5a030c50f009e01849f8804f02d2167428d8a9e82d316e40fd9391009e08040ff80010b2e1674241851b14523224334930302d24b5c61091e4809f00042cd859d009e119c283860317aa0c0459f857b262a16e49f88b2d04762974560848306da2d0c334816904d90c0602784670a0e12c400086b906021e4c35d85b9271207ec11d87e927221524354929f003e18142fe83c88fd31e042cd81e703e61ddc2ce86151c2e2c0a35dc6030ed60002180c60300021dac180804f08ce141c30184b10002165c2dc938903f607fc100823b23ca11bc96b83df07fe10241e486150e6a106c2a485e1003e4a7a30ac59b0b3a314c1b68b02879300042fb853a8603180c2838001060217f42fb83c90af614ea1e4c04f0d750c063018507000209b43b5938884db) (ReplayFast.packedGroup 6 0x284c581c7c525b21d3a4f2c3dd07c21b9437189e521862822441c3e107be2214505849f13ee0ecc2d1888f0a9e24dc1158afd140611dc3f380bf0b3e0efc3df8bf50e6a25e43d281971106284c3d98003132d220e98986ef13ca28240a492b088a3223c2a7893704562bf45018477017e11443ba845d111249aa228c93715fa280c23b888f0a9e02fc11588831606114431f888514161f9c2d888c110120f841ef849f13ee153c9a2897927921e1c90e4b0395fa280c49b80bf08ee08ac447854f1106221450583db07be0f8404e80a312f2453c2c093c9142a281438f87ad0b622304477844f0c7e3eca227c3df07c2113c3a58aff8972464a442c88f0a9e24dc1158afd140611dc05f8415110a18fc44188e908a1220e441888711122314a34845c910b2bf45018415111e153c49b822b08ee1f9c05f8aff0b6222fc46088891162221422e89d9132e47543bd89f7142a240c1d0897895ff1e9c90e488f926e1f9c00e800f01662bf4501847707be223c5058553082a3ebc474c0a5132d223e1ef83e1093e2bd49c8854513ee25e41038735257a2854153815690f7075427847e7942224dc3f38311132d11b649b801d001e0f7c5ea846d12f202c450580a317d11f9e57f8afd1406284432e893708fa0f6c1ef8b030fce2c2443d88e90d16190450a9107111e16242a0488f926e00741ed800f12f202c40518f7a90f711f405f87ef111e039c3e880a3082a2c1c4bc47e788fa02fc3f3887b01ce2c26111895b8a46256a583ca0b160b15f457a487b88fa02fc219844b0fa221ec96347e78cba1f9c3f7888911d21f44218868a96071ec4580c52114252bfe49b8afd1406284423e83db07be28343db90dd0c7e490a57ec67507ba0f7c06b847086270c4c17d892c95f712f48084af98cd211a257ac1a327212b962b8855914892b061ed83df12312a961ee83e1028a051c5524aa9803a003c0594aa593d2430c5154a9f86e61bc41aa81fd23312a363f09270951308bc9de4a5d84721f34529c371248128e611e9198945f1f3433847418d5a12b21cbd2e5072e1d023edc7bf1a151df61b892de8007065c2b680a700051d6e8bc9027097646ba360c7c71f6515be2b782210d810a0e3ad82830ef909ee517827b0fb528be7b182931e9528a6315862d0f49260e4c190aa940f26d4872498991564fba4c1cd7f02e21b3a4b2c66b244d24565b2831314c123e61709331292523c63c4924091af2ca457548cfa69208c410b80f70156476a44dc62b0c624d4a44bd27114d6225a1e6d2db079a1e923fec6e9028e485c3fe48978d320baa44acbf715d60d7c60246d18d5212b2365c6cb0da21782449cc2b09022a0a448c961275521ce938869890e31dac96a44d789ae3f3426b88711f75205e21e881690e3135c21e8fa0901b00f4406483b90760a1c14990449077428c13d90cc902f10ac8b648158de20d62406c1810279202e25085908def18c437b47eb8fd640f414390848fd70a4c13d90c08fd31fa4149827b21891fa68478287207d1f9623b8c488fb70a1c7ad47c7819a031c2104795a2ae10fc7c947819ea210fc839477d8eb640ec14390768ebb1a4c0b892270cad1d6e149883a8e73258405b47078f121e6434b46f7a9260acc04882ee8dab258485e46d38cd22caa367c0cb05dd1b3631884e88d7b1f147e946bb86ca2fca35ac14f210d1a9e0f08690891b1bec82943fba27a3e2416290de87b308e43fa402780a6182c1ec80270bca092c0418627119e205c43887db091a0fea347d43f07f51a3629b84ac8d1308740518d428cf32f9418e43bb87760ee4a0b46718472262230dc4b10276401a299c7ab1c4d078e20a872f0336276429988b703c6223422e44eb89d618562fe83ee8c07041c09e813f02ee4c9a2f1c3b5028a20522bcc579161611d457d457988e62bf212fc0bf04bd15d62a984150a6716c49ae85328a8310c48f142f785ee02f4073453b89022fba283c7ab17c114063e68e1e82ab0ac4159801902a9100630986968493032c6e591e7042e19cc84341a9856202440d44235860a197c3db9257090a1a320fac2491df10416772852106fe041477241558b9e17541998154820b1f3c9c485870a9e2ff41dc810517aa08d41b9927703b60e740fa4031858200c20fac40112562e2403a840f0b423ecc31f86550a1e1a5c3cc865b02e214048ad86b518ce141c288806f18322f2c5fd870103e914468898f89087e44aa283cb9f17262d5c5d38b7f17522e843718af48a030d648158c07182d041608281d9271113e61c1835689db3f0487382c12131119e1ed84051f650416290851b08ce07649f887890706258c082810906a9136622184411f450c8608183208173136405c908a89b310b421f907c89af135c21f844b236d135e8c3844522e9128e3cc904706ad119e11a846703b216e224dc62f0845125e1128794892717642e68656890f121c7c58f8f084e3e32243c487228a10b48a14487887e312a233c50f0f9e1f1c3e5878f17aa08d42d08075081e0e049458467020e056c993446781da19547ca43f7887a0fda232c5e91e0102a621f844b212900c6018825d0fca02a2230c36b2491106e586836918c9084620a8210882717642e6864e880b175c2e5864e88032e249b7841e85e3094c17843ff877a05445ae82d78de20d5215fc4011ca2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ae1ee83df100d02fe05f895682471ecc391411b86da295205fc1470b5e155408e83b112e6046c4e889310a36274c3d980bf080504762bf845c823716bc0078021026e25cc3718147043611b428d89d3005e1ecc48f83b10aaa1d0c25883d10636272c4d7816b133a048c350811d023615fc34e85e713a21b1c7638402935f0d6c48985818f86387a236c58107ba0f7c240846d126116be2aa89570b5e26bc5ea89d31362120449849b197aa274c1ee83df08db2c8423649af8aaa162c2c0899d828e0f6c1f087b3044e048c73486b91bd916be1d1891282d70f6c1f087b3044e35ec0b586b913be13c446185ae8aab15544f0456f87ba0f84371856e911f317c447487ba1a24164161910286a70f741f086e30dca0d4a2aac51f10f62724489806f12ae0894995885f245e15542c0c51b13a5155685f855526a227442c0897290f7263c2e5800f10f6478400e85d70782055c15a85cb001e195c05b8dac932f0dbc037488fa1a241641608f7890f7172c00791e1003a175c1e08157056a176c36c887b25f2223a43dc3db07c2076c43d45818b022bd24bcc50d147522361ee83e10dc61b94446446787be119a4bacacf1f6525361ee83e113ce430c50d477587ba0f843ba456f8dca15ba479c3dd07c226c486189ba8b630f741f086e30dca16c245bca37218627b2445cbdb1181210613b82ee900f033423846898cba197c5108afd137d193e0b1864e876f120c34443b187620edc0ab89ae8417082c3d24353938a430c4e743218be21a7c190884111e63872062c6f106a502fe05f80c513962bf44d740c5817a03143d5c9310636272a385c17101d115be4fa90c3147d11b623989ca85070a0c85244538aa6222a18dc3dd07be2c820dac3df07c21c2a0b1c3dd07be2be20abcafd036a11b40b18643140625e450a859f02ae284432e87ab063627dc39385770c82141c23a89070ade4fec50689e516010c6e0b181b508da190c50a815714222bf4501897907be0f8424f84531415055e23681b502c6190c4bc87e7141a08848ee82a7142a0f7c1f0831b02ae27dc24f8a0b1a3e265a18dc46d036a190c3f38afd06351f9e33592a08ca30e344784643959e48da0b1c46d036a032c01085cb003a175c1ed800f07be0f844e491e102c60e7c15b93530c86194422e857f0a9a1dac09f91b31b5a2b0c633899c8ca30e7c00e85d7056e4d4c3cf80cb15da1f0c70f823d077e00842e981af23be085a321c39f003a175c15b91dd0b96194a277c57b08b911b60da89c9019600749f284ef08da2bd41d185db0b9600742eb83db07c228e436c839d056e47749a9880702e213c497a87e688db11b4065801d0bae4f943218e8326a5190e11887990f161e7c3c98e1f068a0724908446d819600742e993e524fa076c91241b5836a22dc236894d12e624c44eb8afd139611f42e585d7074627844c786510622190c8944951815e36b24a6c33712e6175c1ce84ef20c511b645b81b508da172c00e85d7001e28144a6897312ea076c1ce82b723c228244a84991868e09da4a8c99106e225424bac2330b96175c64886510b96003c8f085db004200742eb81db073a0adc1998dad132223c44a8494d940a1f0c1d1894d12ea08e45294a098cae36b2502c15d070d24de1ed83dd082122de45b893691e308e41b8814f11e20d524adc371029e480a49bc98f126206c400e800f015e02842e585d707b60f7c1848f7d1ef6195c2188f8691df06c42c848b7836a22dc23648e980e63b5a45bc1b1003a003c05785cb003a175c007839f0eda0adc8f0888f9b5a263a446c9ef218628ea443c3db07be3eca442c41514311dd649990c3127d11b60da877508d9220e4418a4b0f6e293a441c7b10f662922403c5cb0bae0f6c1ef880690970f7c5138a4527d22932403c1d50ca224623bac3a30ee91f9e1ed83df07c2401c8909137226214ac51647758b9600742eb800f0166195c560446d836a007400780b108d916c64ba90c312fd058e00e85d70f261cdc0b1446d9582172c2eb92f908ba194c3e18757073e008400b801d0bae174c83182b7035e09dc95e81ff042a08349208347242111761ef83e12875116620a89d088a3433c7bb82c120ad06d60da866b0fcd06d657e8a03126e0f7c1f08477036a27dc24f8a0b082a2aa447483df1f55113e9be80b0836b1144506893715fa280c23b81b508da28520dac44f08a2283449b8afd14061f9c00e800f07be1c9c9be897901620874051857716163ebc4038415109606d49c88a0a889f1144506893715fa280c3f38459142a2c242274459926e11dc236444f8a9e0ecc57e8a03017e167c1ee83df07c21c9c2278979032e2c2c403884b11621f744ec8143141606d42a687910a1628240a3895a889f1c9c2a787cb15fa280c23b80bf160a161c5058a05082a276445b88b1110e2234483845d0eea4b642274451926e2bf450184770bb6172c1ed83dd07be0f84115888f0a9e2214505849f13ee11444418a150f5a1c9c2d888c1101223bc58384591606284c58589790b02281436b86bf0e9610c48b24b0b81464d12581c7e715fa280c447854f126e11dc1158883142a1eb42d888c111de0f841ef88851416127c58189f6960f223c2a7893715fa280c23b822b110628543d685b1118223bc45f83e107be2214505849f13ee1f9c2cf93fb13ca) (ReplayFast.packedGroup 6 0x5ae393822d1881049e2a78af515c9048e0918727000606c405f81950b26087c2ed85cb0dae01bc00e800f02d628b40df81df03ca02c409393f3101e28cc487850683cb0f7c2338faf02c622120efc09d0146119c9f9893c837f048c03787a9032e02fc5188221178a077c31f809d03c905ae3d483db07be0f8435f91a5237e46143a68433097606fc4874123800606c405f81950b26087c1d9806f0ade29143978235149a1ecc091852d117e196c45889d9144e05ac1114235817e28d452281b10042003c1f08523027225b408f855d0457143c51f421f8aee15cc51a4195832a06c400e800f07be0f8411a821f0f2215342a2822b016e2c8a11ac3df07c21e1c2da8544843f0f7c1f0821f0a9a1e4c0d88003003a003c05b8234824f01bc3d48003017e049c4e492bf25ea0d6c3a6890d11f60d4c384423b8006278211ac69708cd08ae0d885db0b9602fc00186d700de00741ed800f07ba0f7c058846702c608ac49e894b12761afc7d4929d086610fc8cd422b8006119c0b180a30a9e065c2ed85cb017e000c36b806f07b60f7c7d9863f27ea203c487822b146a1ea43a7422b87be0f6c7d9863f07ba0f847858a2708ee3ea47db84b91f35087e0ca81fb0b72007400781b1043e02c410485a30bb6172c05f80030dae0f6c29f87a525ea05c4288421f8006172c2eb8657041206542d1822b0a7e1e942a781b1000601bc291869308ce027433b81570c86087c0938913154d08ae0fd85b9032b06c400180bf0b2a16bc9c887910e3e088c1ee820507c2142c05f81950a4d088e00e800f036202c40f2863f032e000c03780bf044628c452689450ae61ea435f82d28447065c3d982210a762f144a541e5817e000c0d885951581000e00183e117ea2b3c0f28003164606d20cac2070329079600183e117ea25cc00184ef00de07943d989d283cb000c0da819109de274c29d8930837702fc4e640e987b60f7c1f0916b233a12ec80d400393a2000c3e080bf003a003c1ee83df17aa03a42dc93f103fe08ec058846b037625f44bd89270ab2105423b919483774e2405f8561037624f450c80a308ee3ee20ddc9c90ac201bc2ed85cb0bae174c0dd81e50d8a07c44ae41e58f6a0db429a41bb9392087c03787b503360f741f090c30a2625ac1e2885f101e21540dd89d9023e25720f1c3dd07be196c32e846912f503a60018bd507b60f7c567802681cf3e6c1d88fb6804f1db47d9400380de02fc01380e7145a29044d187b3000615944c080e91282120411581e30b6626f4465815710c20c32074c385003a175c15b83dd181e0e8c8ee8a1d139226f423982f5266d039e013806f01ce1ecc07489c90746263c001897283c712041158a6f014a231432c82f681d3154c85f88bf116227640b1806f017e28648a8894d06c2218a073c027017e039c03787b5017e28c42ac83850bb6172c00e85d70ba6058c51089d903c622ec3308861137e079415b830d23ba2512073ca310ab20e142ed85cb003a175c2e983df02ae272415c89bf02c6288420a83a303ca163c15490e0804f1a8403780bf07ba0f84229867d15fa009c5198a49148627044a491510b32066c05e8481045628f453790c3119627c42f1851712d1009e229867d15fa220c1d9806f017e009c2cd872f01d2223451889bf0d1225143c288db0ab202f418284830cb22394459868b04b2246c21c8a3b01ce145c111896681d3066c397859b15fa220c1d9806f017e0f741ef855308fe16ac465922f01d2235432d865f08e226e449680bb22a208ac47989bb0bc6145c4a940e98dc61b9447986e10ee9009e1d9806f017e0f6c1ee83df07c228b452089bd0e1625042b2859908fe16ac05e8305046a197c11585c1117e23142d6883311a2196421c844b05b61cac0749163004e45a2229c883017e0f6c2ba815708a6197423a81e3145a29044de89410aca0c141158d1b0b8216b404e88c88aeb220c05f857503c628b45208a431282159423985ab045a0c6468d88c50b5a19642bf46a1910602fc18d867d0d661c8c0ab857503c628b45208a4313021a8497547239106114c32e81e31482260400189a288a7292452189c108e6114a359c31b0cfa1acc391865d0cc22702391c883017e078c5168a41148626f42b283a313920c0c960470b87ba0f8437186e5116d1ace0ab831b0cfa220c2ba81e31482290c11686b3158a268a359ca4302ae1a8618789a283c71a842a9847303c51a861d9806f017e22344528a308aeb1dec32e8a49148608b4239819b0ae919f644183b300de02fc50c8a21144a28742cc915108fe1544397894d0b561b94461922f11aa23ec32f89b702ae0d849e5867d0b7d16be1ef83e10a9a500c2a2457f88724d5a2aac4c51f5a075c80c446d8a2604e21d8c4b91f7d07c61ef83e10d6504768de91830972470a05fc06f0a3e14341ed83dd082201b405f846d147a146c1d885d70ba6172c2ed86c5044e155408e8a3707ba0f7c23f92872472231432c81f1129a2c842358469127e02ec38541f188fe4a1c45f888927d210543e884e1232e07c49dd919a88db146c1d885d70ba602fc2e585db0d8a089c2aa811d146e248c3d984b107a20f6c1ee83df02c6286c2a993e908e61054955858b231a459c45f897f09c622c44819197202e1cb439484038bd2334c305886a876325e405fc51f017d)) (q (ReplayFast.packedGroup 6 0x27fc23989f8823b03a402c81bb017e176c1ed83df07c20474093843f027e3e647d6881d09723ed209fcbd5159d049e08e80890f7e0f6c1ef8127220e05c434a412787be0f6c08e83e122d22f5407481bb017e176c010800f103a45c425e81bf2019047602c8bd509de03a40448163037602fc2ed802107b6003c1ee83df07c2109c21681b51f323e5c7ce881d08ae3e9450e84bd09163cfc2368a1a81d3047402c8089003a0f6c00783df251a03a45ea93f301623ebc2138f9e81d301641ed83df251a04740448163000604fc23989f901d2109c7cf83a1159d03a622e808900b2058c09f8473143a000c4fc811d037602fc010800f07be0f848ce80e90916049c50d413f8112058c22e811d0376000c05f8021001e27fc5208a21032a07c40748a3b024f145c1d0813881d712ec0eb901c81cf0f6c1ef83e122d6467425c91a480b301640dd80bf0bb6172c07586dd01cd03ae1ed83df07c22bfc8b340e787be466a02cc1bb000601bc05f85db0042172c1ed800f07be0f8402c80e7093e13bc58286d714021afc8bc91af097606fc81340e780b202240b181bb00de02fc2ed85cb01d61b5c09f86bf01ce0074007812727e6113a093c3db07c2164c0eb875a81cf0f6c09380e6827f291420a8a2681d701640dd80bf0bb603ac2c481b5110e064440e8415130204fc4d141b58b122b3a0c8c08902c616244bd81bb017e176c443881d133604fe05380e681d702249f9811d037602fc010801d07b6003c1ef937d016203ac8d18769027e077c25c8afa823b06ec00180bf0a9e15642b9812308ba27f41d0898080b306ec05f80590a9e047422e812280b3000c1ef83e103a2127c4ff805907c20f7c24f800317ea25dc11081b5032201bc3d985ab118220241f083df093e25dc4c980a703790166037800307c20f7c0e8849f13fe1ecc0dd80bf0bb6172c1ed86d70b5e280438f86bf00b245e20e8c08902c607420efd18508663f2a0e8c459139506565208415144105ae1ef83e1233e109c8d740898112275a093c43322f1039e1ed83e101cd048e10f8571024e261a081d1531f2103ae1ed83df07c246748bd84331f8102260dd800301d60224081812308ba27f42ac816b0ed2077a081c08901d606ec001806f017e176c2e586d7080a040c50041238a9e022407581bb000601bc1ed83e10ed6319c0f181d1074616240ca89c913fe048c1b092c283a302fc010800f03a1078e08c806f0f62000c05f8021001e0f842778bf5036a27fc4bb8139032207ec103847f23e202740518935030603c2044c0eb0112078a0f2c3a10b1d078e0f183e107be127c0dd80bf0bb6172c1ed86d70b26319c0eb846683c70f841ef849f037602fc2ed85cb01121b5c57281df87b60f8489b912d097244320e8c58f037f148c09c419583760f6c1ef83e103ae2744245910b223210cc7c0416b87b60f7c89a85412235040e35f8641227903ae0dd800300de02fc2ed85cb07b60f7c1f081030dc61b94091849f0e1603ac36b84050ade1afc32091a703be462a091c3dd07c227ec86189e28207000c081898f061e0be40ab89c9073e26ca08ec5650ab22902081c10300de1ec40dd80bf0bb6172c1ef83e10dae1014091849f15ca16340b58a4d08fe16ac46188fb023a1a0497a8704823b0f6c1f0811c82d71afc59741238bb6172c05f86d700de1ec40dd800307b60f7c4ff8a010ad61afc32091a72316470c02c858d0e3e16ba081c0eb08ce040c18a89c8820706ec001806f003a003c772835b020637ac50041038c821c32075c00301120c540ab89b305f2264a044c5cb0bae0f6c1ef83a10ca625d2001c003037501662b584270862222c7a640038476176c2e580bf00061b5c1c2806f0042005c00e85d707a20f6c2e983dd07be0f8435f8571037e0cd4044810302ae0ae413c80eb00b1040e0b5888d0f5205ac9df873d13dd03ae05f80890006165411d806f0d7e176c2e586d707b60f7c0ed92f91b1e4b4c8b884391f4902260378003024608ec0df8973160a0e1401085db066a15c435f85cb017e1b5c00b801d0bae0f441ed85d307ba0f7c1f08089032a055c15c827901d601668d291bf230a46448a090ed21961a8c08183e507ce183c314805881d7172c2eb83db07be076c32b8fb2811315c435f87a90e4e0f6c1ee83df07c21b8c372870b13d6066c075929d011225320cac5710d7e1ea41e093bf121a23ec5688361100627b4289819513d506fe11d857100de1afc2ed85cb017e000c36b802107b6003c1f081bf03a22bd409f92ca83a307940df83dd07c2430c11d857100de1ea439381230766088c582897f0b3a0744468865b0b6a078c34b8984844706fc1ee83e1218608ec2b8806f0d7e1ea405f8003004216bc293814f12b627240b593bf1476243447d93c306b6480a0f2c1bf07ba0f84861823b00de048c05f802107be16c458293c9111a05ac4e4895b0a4d03ae1ef81df01d622c4483919b087a1d2a0efc5cb0bae10542188427129a193c8dd41bf847615c403786bf0bb6172c05f80030dae175c1ed83df037e46948c284310cae470a0dfc3dd07c2430c11d806f0bb6172c05f80030dae164c0df81db08cd06fe0b181bf13a1074635f87a9173506fe2b886bf0f52065450d89d91162241c9df41958ae21c9c1ed83df07c2122c0e8917f233e22c421889070e95) (ReplayFast.packedGroup 6 0xf141d8906720ae41ac1d9905a878b095412890b7215a42ec85883b380aa4b3466943b18356093c1c382511b42103c3eb840d004e0954122826b050243cc89d9115221e1a7c02a83d5150a20fc15585c2870f093c1288387050506ae128825303550e1e1c387690e321a4c037824f04a62754857898c870f17742e687190db10dde7eb82811ffd0d86112908084170e04945888e8413082410541bf84aa09441bd81bf15cd0d7e0d684930d250d4e12a825110290cfe17e86ec867b01b4415431b934e07a209fc1a5027d0c4e2fa8464861b0dc41ec422d845a0f22185cae9004d0c1604692da800300046b342fb8002380a17cc0011c7d0bde0008cf285eb000474d42f180023a5216dc0011c510b4e0008de6857300046d14279800234ca12cc0011d3d08ee0008e76846b0004748422b80023a8a111c0011cc1087e00182d5004e4bca10ec30b163507ee1da929283e30d8c6e441ef9bf206e20f4c63508bd07967b98f6483c7086c32341df86be3c7a0e8d291156d06fe3c88358837b39c483041ad874206b40dac027138e0aa44c641ad849e09441299049035742a414090da8337066c41a4195819a47920c8c481036905ae24180a50c8a1fc20b1c02705f60bfc507415784aa09443be4149849e006c129800d12a1009e4d6825104a60a8c01340bb97f20e92013c9ad01762c5401381570292251c23d8a2282af09441279004804f26b458a8027049e094452390050293009c4d680bb02ae05244a14157804e26b405d848508fa287a0a4c479127102ee06b867505e1009e1298251135a0ba49fb81ff01761e2c32d82a3162a177412785cd214205245e785b9004e16142098dad135225bc49481e11356028c10e84830a65009e4d68b1504a2094c15193f70f160ba40ff85dd0b9a42840a485b9179e02ec32d824f001a0fbc013857b082636b47cc89a912de24a40f092811355009e00685cd07de26b458a825104a60a8c9fb878b05d207fc2ee90a1029216e45e780270b2505263c585cd001a2f542dc84130b0e0fbc0ed8fb2828710346074021835a008209fc3250735049e38787150f49048e609848514f503ae01b932081d303a47ec911b084e4432074d117224a10bc884402184aa094c39f839a802f15342a387350b29003e7be91070896447a001c98f032a005c0ab92ef1392058c074800f024e000c23c84850f55005e0b180e9044e008400780eb032248a40f7847910b6049c916801681cf17c41f440218616003a001c00f01d6000c3db920f16e6050c0a389eb06e602fa00bca1b063624fa007c16b01d6000c0ca81df0246003c4f88949024e04fc18d8521147a25a45248149044e05bc3fd89df1086230c9f382691382055c1e087bb201616ca007c0030f8a005c2e9827701d6008400783dd07be049c0de8c0f25d204fc349851d037e27240738e1f0e32237c09e87e9200a06ac4f4895f1456286411384570ff906fe00b85d304ee4ba417d8307131506f600187c5002e174c13b81bd1fa60c4a0dec0030b96003c4e48331256606f2091c1df032a005c0b585d304ee03ac0df812703a2055c4e480e7024624cc09f893f125a24940a48269133d048e00187c500420f6c00783e11c3e06ec28e8719027a048a073c0e7000625144f781bb00061f1401083db001e0f8470f8521137e147438c8269146204f47f541d1824e005c2e9827700060f740e88c0f25d204fc29081e513de26fc13481e283cb03ac116922910b6277c42281e513d623844ac41e581d6176c2e585d70ba607943628a5712a50796075932e83c703ac00183dd07c22884485883713be21149f38a3b0a321bbc2858967028608940b741bf82d627c40ca80eb0006049c09f8521147a25a452486e902924f143fd89df1086216c0df833e83bf036c0e8c937027e4aca0dfc2691382239c0ab41bda3c236820c8c0eb032106ee3e283771c3d06d62b285be82d705ac0cac06d126d05ae001816b0e32000c0b5800f027e14842e591e106e6272407580210a3a04f40ca81ab12be28cc5528a31044a1af43dd93c51372277c17d937083570f6c1f08c671fd61fac1438ee2832b000c97786bd13ad06463dd8c5682d70f741f090c3032228f409f8969028e05ac07580030a3a14845198a490f764a6419e8949130a0c6c51281951b8201b462e41958006083406592ef017d064609f838700061af49778693017e24ac3ff828282d7000c4e487c902ae4bbc0d580be81d703ac0b1c957027f149400140eb81d60d6c001929506d22722093c5150005048e63389cc823b02841548f6681d705741b492b325e2055c9778da081d3274c073c521000502fe378835681131eb495540598916007627b81e904e9000e001806f017e176c01085cb07b6003c1ee83df07c206ec044805902c603a436b811d003a127c5828a0113f21afc94e842702d6148c25d8139203900760dd808900b2176c2e580bf01d21b5c091811d003a01bc1ef83e10b260744073843f024e467c0758fb4824f0f7c1f084b90aa9039e1ed83df07c245a48b886bf148a122c115401d803a0f6c00783df251a039c9f9937d084e02c47cf411d817e06ec07481230bb6172c36b808900b2058c001806f07b60f7c1f08127093e163442580e70d7e109c8c240e9811201640b18003017e0f7c1f080e9023a049c24f81e4824f))) (q (q (ReplayFast.packedGroup 6 0x186002806087ff00141ff43e9800a35c21e4c0050d5d067e002819e876700144da43b1800a1ab218fc00525ad0bb60029312859f00143d142ab800a1f8a154c0052779044e0028112842f00141e44215800a4ada101c005242107ce00283b28367001495341ad800a336a0ccc0050761041e0028106825700143d240dd800a085a02bc35b10260a6c7af4005836614c4002843d087e109c06e8e8b1a621ffc02b82931bfd03760d98005087e10f4a248e4f1a8d015e00281b3084e10f42d185a71b76511c6cf4005836606b417680570dfe14740028e9309aa514ca318ea501ba35a2002c0050a62066475284db02560a2c715419980ae1bfc0d984b90d3a2f5c91d8d130072369202bc1b3000a14c42f4840d1cc632fc03681ad05da16842d285971ade35a401b820302ba149c25884e109960fa47528e9310ca21b4434869d02021f5444c87f911ba12540f981291a5a3aa427a8199043605bc3fd88b10fba0b3c02b845b11b106ce0d9840f000906ce72081b31c7a08542168d291bee1ffc29882931b29085672081b31c7a10ac72a41b39c8251247278e55088a34a206ec2a917ad001600280dd0a62333c14f8d8681bb03740d682ed0366339c26f946b19e21444684842b19e906ce0d98cc50866112c67894491a11080e0d682ed1de23a4c26a94631d4a141c70c41b3835a0bb410a820301f2375a06ec2990a61001600281b3035a132c176400581ba0aac71681ad05da168c2d0800501ba0aac71981b309621a7426f8e230be2138c18f80e710d2237436387430a26356a155c2ab054214c2155c0051a1e06cc25881ad05da137c26584e3063e339c67d8cc90be2040434e90c906de13ba0d9cc37000a03740d940058a620374002828d0516338206ed25901ba237c9688ce71a5214c43cf82150f1a080c0788df70d220aac6d940dda4b20372289c10110da1fe4477812881bb237c06e8d090896331206ec8df0a5a351c06e84331d15037646f852d1a8e144c6898215040614cc76784c501e2384406e8a7a8a67168c2d382650c1200242ea84248a5b344c296844b28ad14b62988d130a2614cc2d285a3053e14b407e84a91c0914b648b886d0ff200dc0d682ed0b42168c2964533806e06b417685a10b46040425d891710da1fe4296ceb90251144e2988d13006e06b417684b109c2132c2898cc51a42352c69c891710da1fe409481b10a59144e25888df0a6214cc43687f90a2514ce48b85348a27344c29888df0a2614cc29ac44b1a1114ce2588037020204a40d881ad05da138414f8e130a5b245c43488dd0bd206b417685a10b4651b47544513835a0bb426585630a6114460d6944505d9013602694228a0f17c467b44f78ba21b72277cce72476343a26dc1ad05da1384312447d800e4e32238c1d91a2910a6003924686eb138c4b1431f863e00dc0168cc8863f357c0148ce6855739543408df6823b047463742a98d361a7434f86e71c3509ae2b38551176909166858276837f17542e48652836b1da432a41ad835a06fc214842f1c8206b40df81b50852103c67a41b58a6206d40d681bf086e10a469a82990ffe36920d6d449035906fe0df840f0a620914678425b8bf2194a122c29f1bfd06fe71e843b1cf106d60d681b5088210d473c41b59d1610a475041ad8b46169c90f81ad0882113469a41ad9a8e110c75041578af64fc202cc90f10aa2434455805882930024008809500fe061c820411d88f611f464940af80764dda050c5a913e500869229339248d007e1ad85012515005608084bb0929003612982510bb217341278027014224bc17e898d001a270c13490a920720b0c32b90b8801b028412a8251091a00341ba815725be053c0df400d931a009c49782fd0bba095400f8015049e0944129800d00fe25540398f0d1dde3c2477f825b036a0aa4155826b188600842578f16814324bc01382fd014206b44b840a1804e24bc17e892103620954127801b048a0944129800d015e26340a493af014204743b4825b1ece3d847bb8f89055609a4135869f10320c7a236d1c106b1119e034887888cb0f940ee4099813218ec15a445f8cba0c3c3dc445d81aa008a22cc39b042e0b8496743f990ee0fe2229d1ef093d113e3cc878b0e391056025810b09b604f2136c6112415000e001826c880b000c467440380061b2a071c00301c50c060018300834f000c0d3404f8006013a1f3c003217904be001812e87cb000c9a443e180061baa0cfc003033d026e001809a87bf000c30243dd800620921edc00311690f6600193ea87a3000c94b43c980064de21e2c00325c10ece00192208763000c92643878006488a1bbc00323b50b2600191d882a7000c0a940238006008a0d5c0030bc106060c082bb185d060682782bd1ead020e04190a681b7000c03c86d501ed020e16382c91fa100c612782511b420a0c00f800d076200c47eb8181026e07640ea90651e9e1124a2f905a80630e1c12782511b420a0c00f8015001a06ac04183770502060489d807f026e17cc06d81b103aa00c47c240838356093c1288da10506007c00a800d216e3fa42f5818100fe04dc06d81b103aa3d84018c08300610ec61c3824f04a236840138255048a094c206840f076209a481c90b7215a42a485d90b321621a7c1ea8a850556100a1d8c24f04a23684207838704aa) (ReplayFast.packedGroup 6 0x98c1248007038a18a2033c00500ce247415192bd00c609dc2e285cf05561f141f08533243907ce3ab81f285574a2c1c0800500ce247415192bd00c609dc2e282ab04c2223a155c067123a001415192bd00c609dc1c085c524ba0a6a033c00505aa009c1df80cb26a6372c13187990f16016c0b8800700ce0f4416583a5055607146c042cb84de0684314426fa50604de1bc871c800b0f343708005066205c409b890500fa231c13783a30aba0b7a137c3cd000a01f4370833102e2224409b890504de0eb43e1867084df01f4198839f05bd00161e686e1026e0b2c19d872902e2180c16a8027077e032c11e807905de14c470f87870f86001420283ac800b09bc16a8027077e0e34157839306ee0012165c3cd05961b84119839d0ca2231c09b86d50e560caa301c0110c051b5637083cd059608cc1ce926f0ca30b5401383bf011a071427480af042a173c31a80cb0e460bba165c3cd118e194437081370daa0b2c36a8651026e0cac37046d58ca248dc3704651879a02346d343cd8dc20b54013871f066208e40b883cd0ca20dc4186814f275a49040cf86d4879b1b8409b871f066205c448283cd244a4e4a16fc51f05bd0f36046870f02c20c14370871f066205c411c83bf0e5a0e740e284e90b9e175428b86fd02560f3465d858510811cb638780b486771f2454f851323320cec1c682330ea60eb238fc1370dc21c7c91287290e571f2490e939285971f2490e82ca865705c4482885306fe0caa38fc6e1060a1c7c395833b8f9246641b9833b05d91cae38786e1026e1ca60b887288a630f2c2984723815a181238fc6e1026e1c8c38f82e50e5324149c947278f861d4238fc71f0e46023447f86e08c4b189420847238e3e3b0c04686e1077e032c11e82ef27ca03740b88ebb156614540ad471f8dc204dc171890527261c3e92586e0893f0eac2ca85910996127a370cf07026e1a4a312c515165513c63de82ec895f47ac13080070c490c1e33986e0826f0efc318866d060e1d8c3ab876d0ed21c7c1cf83a30bbe524c2a580090022006438781bf286e397402d85f902561bdc388860f153e23c437d8ee5026e12bc278471f860e1d8c3ab866d0e3e1c9c326826105aa009c31883bf0cd604ac0d583e106f61c8a393c3bf286e35fc2e2805b019608dc2ba82ef0afe421a38fc3070ec61d5c783864d04c20b540138631077e19ac09581ab07c20e0c3914307860e4b7432a43078cda0e9c1d782af0caa342c38f8307061229da391c283035a0a6a38fc2d5004e0efc065823125d203742b7827706ee02b449543e18cd60b5401383bf0f8a0f84095470f85aa009c1df866b0c9a1c3c831471788220fc44758b3315ee31a463189090ada3144955850d1186262462c4711836609da387c12b036606ac13b470d868e04aa385cb312099150e2a18f388983130429d47098a76131496546f599622af2301c0070c051bb693e92e88dd7175415b46e9a71e200233bcfdb0a760b1c36286771f491b9e5a488628dc30b5401381710cde1b5e201844e8dab1f0c1d646cb952611e4550460d899e1822187c60d061e235a362c4bb098a3f12359c113253d1abe79f8f4909723d02356c765025506ae37c86f503550b2e28e82ca8cc3198424e42df8db60b7c04142cb8cc204ec165449d95461272351d2db0cb91a8673e80b302b60eca31bc63702550b2e55c8f3905963f9234ac7110e2e04aa278c4f10a4d1a2e3ab865c8d1300640ad4681a0a20af47ad467d8eda0eba33bc4c31f3d0c5e23f8a80805f2bac60f802f18550b7e16f92e3062d19b61c980952925198608f831111ad197e3ab876302551976389871b02551966100821301f104a697e81288c9f195c39881aa8c8f05dc0bf80dc8a07140c20846438d323eca31dc097286518a6732852e8c4b171413b460f8c2e264200bc50d09f6005c2c7460584ee0f941bb80dc8c07004c1f345e18f221e1c38e45db808e19ac4b080b31b8602da2ebc5c11136096a091c1231829114e27d8800884b023431d85df08a610922e9c15b01b90e262fb83888b9717e432b45c387c206622e0c047016516fe44d8a9526a516e62e285cf0ba2000c3ae4187830e05e41d94189847a03da0bdc17b031203722d8c3b3016516be1f280dc823f29ec528811f14b116b683591d1227916ae6e88dcf225116a67ac909f20c9069e0d385488b4f1d8c67e45a58402084c07b45a386564f3c881454385763cea0dec8590379060639d809d0302418416090d68413150c10441af8e6a06ba2d0ca6d161d165e1558ab28b133dec884842d220d161e9218abf223e109c888411782a2045a2c2c1ff13b915fe1de814f01b915ee8c0840f1e6515d611b80cb01b915be033806301b9159e1039235104e19b423745638bce50922aec03b00fa36622acc39901b915562f893248a83131445c927501cd14fe00c813c8a2300f4288453b8a7614fc81684bf201d14fe25984b5202914ee66e902e8a6b035c93645338eae195a298c3b9068e0d141e6852d812a0372289c6f11b151166210841f0c6e1522002c00508b1119e0028466815f0014057426d800a09b20a4c0050291049e00281268a23001471b44ef800a23e2271c005140d136e0028a2889ab00143a04495800a2a221e6c00507991016002840488b7001430141a9800a06a2124c0050491)) (q (ReplayFast.packedGroup 6 0x4a7a2dcc36f06d62b822bac0b91ea90d860a383608237051c08d45018cd6411a1edd0f721f210bc87f439b9f12082e83582c121bd05ee10580ed048a0e6c1ed820b01da09141cd86970f1e05ea1edc7a102f50e6e207820b00ea091465880ed01de00ec34983db0f161e8433586691766037466585010aea124c20283af1c3e0d0c1cd83ac8aeb1a4c00285138eda03a2280c69307b6082c3348ccb0f1647ec28043db841601d4076803b0d26001461486970f1e1efc2498559003e0e0487d90f7084e10ec87c83db21fd1406002801f0702144a105ccb7081e1404495866b208e19943cc8005041613e41ac81891aa61f1c1848180841714043c591fb081a082a2aecf7921ee10fc87d4501881a1a4c383892b18521a5c3df8cb70a0217e403c80751a16124c186820b09f2305c0658559880a0eba2a1cf7f22121124892420b981e007c10583810d32121a299c18d0505140668586572872226c60b85008a6340a47a74513a1f643e421390f68a0313e4105449f800a3dec82d82c121a512762158fb089130b0c1668f708853438c1619092880709848f585c508510fee2ba924487cf370c01043db83b64cf21d8c23d24890e4e7ad82c520a10e460028d1d1c1e0b346c14159877a05642ac831c869301bc1b586ba86630014747432b882203a420384fb0a1a300a186d41906190c960ed867c861f001443d430d800a377c9dc8d1c8613162421f84271ef90c1e2f485e522210b7e00283fa85ab434488182c51ef10b1e5798c6127de315215ec005093e03a2155c5ef1dd502be01d9251015d083e04a8eb2815f22f405742018402083c0c742a3812a0ada124c0750e4109168e58804843b37840de4219827e0f620f4c6390545056e3df8690800b056c0028a6c82c3073c35040af80763d74057415b82b61a4c10e415b82c201e403a807d000a4da412286ff04921d0c3b1876d0ed21d5c10e864d0c96145428e869707de113c0ad892b057a08f41d181e9027608640c082ab087e1b242a142bd82c2001434b90470cce1e641858bd906f2013c1ac86870652203433b415b8f42103460780ef01da47bc8d980dd0a96371c15e83a314723aec0ad42bd86160de41a183da843b001410e4249848a19543e28248848b05c415e81610ec60b1c1cf80751c3e1d5c1dc812b0c1e1bdc03e823d0e4e0d241d1936900f20914165c3b3016d0b1e002869717b90af615e82c70a021952163c2bd02c24da403c807d000a2f741858cb1058e24ac1d783a704620aa406383d9276a04fc10542c7800a05849b48d0b00420a0a15ec171058e30a432a4245848a09ec1498287057a40da163c16100fa0e0a15dc0110d110586002816114d90ac6233840685571c2c15d82c71ed50a8e1ca82b284df0ec494f42458d020aec1638f7082c3058434980f5048a058415183a304dd0a8e0b08245038a196456e8597000a1ffc18585b9248e368214dc51d26f61892124c2490d2d09160b0869301ea0584122829b0c9a192c6918ab31d76058411e809f185203e43ae83d9008e189214dc161048a09be3e68c2904933dd42444245800a4edc0b083af074a0c2c3df864d0c9620142dc8697009e1d7401087991c4214941374161800a2a4407a800515224964783823d0772001456e83b3048a0e741d182b10caa058458d42459e0e08f41dc8add0766001405b8047019d07ce19283d882c306f46e286830d0a0aec877402f805e01ba06cc01901b104962b78270819f10448a38da080cf1334a2e40638eb21ab202dd2ad094d001602d800500c619ac15180cf024a30a403341258f7e07cc3ab81ac819f1a4c031406780c619ac00291dd257a033c106805b26d2058412283a7024a092403d83e7027e063403342498706223c1848b80848b016c00280630546342c93e4161800a018c95e80cf00b647746c6406380b60014783939326a6372c11e81710ce6466493e405b80b64b7402d8063048a05840b88373060d05860028160848b016c03180050caa09144788331061a05c408491e7043e01240218cde848b195402d8063000a09143e48a39153e144c8cc86ab046614748fa92d50cc10916002817102c34d4c9c9405b80b619ac092805b0d26001402d92bd041a07fc03182a30cd64eb416a802703e605841d383af033e4a941a086f483e719ac16a8027077e06ae32587bf0c9a1d5c0d5812a82c30e0c46f829a80cf1e441c8835480b7018c00282d5004e35fc9a9878b0f26016c0b886730cde0f44033816108061dbc28e8525000a35fc9a9805b04c2337c0ed92ff061e12720b0c3a7064e2af2033c0050b7e35fa031c00500ce0584198817105d6479c03182450f9a24140f982de848b019c0028249272507ce3ab83cc82c3019c2928067000a092448e92bd0546018c13b85c504c2185c2e883bf02c2337c0f9800500ce092448e82a3257a018c122416180ce0014124891d257a033c10681ff02c20dec0c74249877e032c6e5823704921dca033c00500ce0aac19587c905960e4c66f93930cd60a8c95e83cd00c61d5c12243cd877e0bac8f380630e210e4e13091eb0b8a016c003827705d50cee03182768597001403382ab059619ac48282a3257a018c05a83a304890cae002806702e20bac8f381ff00c61c9c16582df848a2412165c00500ce4e4c155c3bf0196372c11e92250493) (q (ReplayFast.packedGroup 6 0x1e40f293f3047e143c07980ab125603dc1ac80c716be0e0c12a8023027e0eb4636810481571a4c03c807501da47bc0558ebb1b363abc0e3854a81570d7c05541e58286078e463866b208e19a40019005037741545b741818d261ffc07a414382861a4c07a87ff02de30a4001829b2781050e3498d0b00064a8461481e302de0a6c044818100f201d41de8c17019610148ee8c2907560abc011869311361a5c3d38c29196201b4950800302861ac440584a1037614340f88b490dce0794408919483e32e2c56a937517550796373926683c70c2c4ca89ab00624c444d2418182de30a403c80750e0e02241de84f9041a15620b7c7c50d7a1a4c34b866702de193493f818101ea077e0108da083031a4c0b787c50d2e000c0f080890a2a193493f86bd147201b4823827d054d05be3e286970cd21a4c28e851502de03d43ff937b02e3523c6d0416f81121af434987c50de20ef426d8cb1147201d403c8ae7077a0ebc1d3840516be0862044c08902de05c40ef8003254230a434b8b8b15962ddc1c08b8f0f4e1efc11380f3172207c412488c303c62c4a0b7c0890a5e02240ef800315962ddc1c08b8f056603cc5c882670fc209249e98c0f162621244238b83245e20e40f1890b17161f9c5a940898f8a1a5c334800303c20aa407986930a420de446f90051b42079438c851d081e02241d1876d0c3609145d140898006145428e852106b619a45b78181064a089c5bd816f13be230c0448b7483bf0f0410b838103be0ace3df8965080203ca0efc1df07820eba154c7c51fa61002134cb7d04d22d6a079c69301e60a0a124c231049209c41548692842f148428e82168553342c11891dd01964ba497690870552524a10bc7c500060af435e86970a2a0784334821683bf08c400182bd07820de40ef93f30f9631b40ed8b8701ee03d4063840f083e121a0efc2b300060af40ef42b38a42147400182bd05662dba15ec36906ba2b22159c18110c5077e0ef8863065639244318003058e08c428682b316f62444036809f05790cae001818083bf000c56a8bb916fa077c133826925d22d6a194c36b00dd0c9e39a812a864b11cc56642b38ad62b6a10bc2b316b62eac5be8b9704d2085c9f342b3a4524b0c42b88330aca0aca168cebb0a950b1e3da87af17810af6239856b17390ace5ab8b9316f2242a153cb6516d60d8456340bb81760eba14dcb59171e0da456c424588e62e4a10bcbdf12150856133827303670df40d941bb83761b9c5dd8ad517722e8c3ef8b1883772e2c5c78acb17221de45c241818aca39620bdc55b1761000e349800301e717ec93f40ab815602b405cc3bd06ee008c06e811106b1007e05c85751ea5000e00180f30d26124c1d18d2301ea03cc001869309260e8c69185d904a608f40c04003803e03cc11e87c51c3e0ee434980030d1619a40bd801f01e608f48cc86930006192c3ab864d07c20ee41cf82b3074606ec28a818101da091475d81f28303103c00281808007000c079920d003e03cc11e8693185205ee07c80f501920a6a001c2150d26007c079823d1d5e48346148cb1000617e428e86650d263abc00285210a2a165410b92e502f5085600f851d0d2603cc00f8eaf000617e46148665196208f48cc839d1a161bb4619920d000a01d403c851507ca08540bd8217a88e03a210ac00503b606060c080f70f8e0c220bdc549272a1f1c7b441379e4a457414c907481e705ec34980f31d5e124c00f87c5000a1a5c00183250cd217e409b417b81ea007c0bd869301e63abc249818d0f8a1c1c00185f70e3905ee0bd80f483e708542e9417b8d2603cc685801f0f8a3f4c60b8eaf09261c1c49580030bee1c7403c83af074e0de411882a903e60d62079c17b01e61a4c00f87c50cb2201456e86970b2e19a414d417b81e61a4c3b6801f0f8a001434b840f0cd204de66580e881e732dc07a86930c9a007c3ab864b07c21f1409b823101e60ef437882ed208e2c8c49580f706b2493c1a980c70212085a09bc6930c9a007c3ab864b07c21f1407986f105da411c1d2892b06b20c9c1ee40f38d26007c3b487c50e0e04da00fc17b003e1a4c0798d0b01ea35dc11b88fc81e7007c11b817b0d261efc3ab80f307720e8c04f80f515ba0b2c02382a681e71a4c3ab87bf003e05ec07983bd01ea08046bb82a68403147c9bd40f38d26007c0bd80f306f62b7498f908281e703cc1bd817b0f7e1a4c3ab801f24660a9c1dd8200854f104411b82a7000e16e423340f38f7e1a4c3ab801f046e05ec92980f324ca0324153c41104da0bca02bc05727ad007e00f817b057a0a9a158c36d092d0a9e0bd801f077a0a9c34993f30eda342c28784110562076c5598407241a0eba153c01f02f60a9c15ec6930bf20ef407a8707100a2b742ed80470b2e0af41ac84f904aa1f3411e804f01ba0ca41ec42bd8d263db401087db0d2d0a9e00f83bd02f61a4c00282a70f9a08f404f8411196203d4402824904da332c289832a854f007c0bd841107e21a4c31f80050e0e03d456e809d09f2451c30c83e71fa625948ee88eb07561e9c153838d05a20d544168831105e0d6c455922f10ba0f0c38b82bd199649a4163856b0111007e00f852f8f9a47ea158c23f0a5e3b84158401f8702007c0bd80051e1e4f6488045b9a36614ba2a6c5b900dd152e2a5854d0996) (ReplayFast.packedGroup 6 0x91202ec2450036017487d9369017d0176122801b061200fc2069369003e18bc154842108464c0423b9004807f231c02e803f00360a3a07bc7bd0e390176184803f081a01742648d7e80bb00fc00d801f061218bc10c838306f20cdc38c8d7f0f8e03dc118805d20fe424c7ab90970892424468a8fdd06c2219407d805502da41b202ec309003600fc00f862f043235fc3e380f704620e0c38c851d27020174149917480bb001414991b922ee408a01fc8c70036418402e88c7007e007c122862f0f8e03dc118832f00363dfc804912521f60de419b83830dfe442438c92ff22563fe426282b30996448c1909005068243c20b6c341200900fe00d910902da00fc05fd06100bb0a5c893403f8a9a0d6c1d5803f263a4aec03f85c90bfe147428a805d253e44ac05f9123097207920b6c3ab0552006c7bf801f21f60e0c12290090936449487d851d0e320dd414e85210565006e207801b044e14c411381df081a05b4495801b061209ec2b193010372298c251847f112909ee113830904f6107a113c1df00363e549b4822705260aba0b6c30902da077c206856483bf006c0ef824509824da414b83b08a633b94290854c87633d3c21f905a8037103c00d83b904f60ec4591892b047a1e6a1d8c01b061209ec20693011b9a006c184827b081a4c04154801f048a4da424d83b108ef0ee402f860f182e411c67e83278f860c9a13dc01f02da48dc0c480c70f8e50cc2e785c7048a305c98e827a82db007c18482a92866091426b80050d0a29a423b8b9880370c24206801b260205b40dc9047215609149b483b082db006c1c185210a3a007c1bc83bd0e261c6c2b9871906120aa4a4b857508460a74091401b8706148428e801f06f20ef4389871b0ae61c641ad830900da2aec2bc8421083a0024008801900360aa4063840512c614c418a8b2902da277c42d92c5185514c614e8478876314c421f83b08aeb10349808a728ae718cc31b4563819a062214ec29d200d121e39b86de8567304c9618bfe853b14dc63341e38a6e12a200fc40f03c63ecc9b4801e83c7231c20781e306120a74159856300ea103c7d98487038e08f491b83b90c1e40ac60b865f19f9158e207856326d23eca2b2d3011b99158e2b1840f003f007c159456386120acc6e691e90ab31564241847514f115665418477181915068f4849794ea4c5c18b429d881e3ecc24b82b326d21504147c29d051e424a2a0c4970a9a148418482b3081a35fc590841e892f103c7d9840f090e4da41598541003f007c1499175092e465a2a0c3830a420c24159840d1afe2c8455d83150a6b30ac2398c0c8567103c15944799812304c23c8c1480c301848ef820286db0db403742ed85da1c4210cc21920e50dce3e486f106e50d961b28ade88031004532452f885a417a26ad1531f1513260f090ab26a64c0432144c1a21e3e1421f912689431b040c4449788663eea13dc83b0fd6112c13d445f88be4ca47c344938f8e062222fc43108bd11865469300876f1ec41db445f88723dea1eec03907b9109e37c8c168837118420d441f8af20da455d42bd857a2ddc1b18aca880f3fe4261912a850344e48348281217110065d184851749046e5c68bbd15ae046c5d643fb840e479a0f2c1e5186a0d8c57143e7a20a3fd426290f687c30c3432f43b18762443a1eec0331e9d0f0e88490f122560d7c7fc43b1a1620a0482d414d8b8a0532131d3ff00be4ff406582628757002c95741d1a28e18640e8437386e62f32041c0830b590e7e23a845e80b3156c02c40eb897603aa0cfc22f033d0e360028cec86ef191473a436b800a41721b0c0370ac50d7e01b854086a7001435341578f82055a195cb1500190c4629b84d30b8e108c00c85c9095906ce13381b282d70c440b543258f621dfa185cfd71fe20b0479e430980060aa46c6840f00060aa41848c290cd229ac15981e1800a0782184c00305520c243e283250d2d0c261c1840f0d264da400182a9061230a43348a6b06150c2600182a906120c96334866b14d6297c15943098d261a5c3df8d0b0f8a000c154840d064a50cc18443258e0e000c9b2926d0a6a08349238a5f06ae4a2c2ae430b890e0acc147801e8613121c1598005053506060c0857116990b1e59e818116750ace1848589222e10cc7bf42af8f2a452a154c00924a10a9e0028fd720020b3479e4217807639b403f4201842e080213ec7cd25350526048814884ab111c8924249896e13048bf4245848a3e1c99d8f7e848b0914884844b22510916222843f2221085e10b843b08824532113c78120dd08661499156842f45648a2844722a908068af9149087a4552088c11101b907c6707844b1a3907961b4835d15e1078e00f828f0611077e87b843f1ef1071e80287e9084e1faa0c0c5730aee325a0b7d2cb0e124b9c29d4143a096164209fc11309a90416148909c81e73abc0274089a29e2ec203cc26706fa08dc40283fa800701e4001930b0112451c03c8003196e1a4c1008410815719ac309408980f206046d0407980fa000a010c56f248d000e01080f50006489c92c866b0cce077a010c0210992000a010c1e3244e000e0a18003004219ac07a8667076249646d04021828619ac00180f515ba199c0b7808900421e6427c4003828619a400181e10cd619943c9878b0f3205bc044904700ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2c25e8fc0823b121408e40a3816a2c5c0518a64805f02e401742e590e6026214ec2e516bd0886110847f090229a2110ca6709062eda039c01b00ad00be037836f0f66088453788c3053a22ac0178c1f15d64fbc27a807316e50dd62bb8374877b0ef426184b5203d1016203912481ab47a48a380d487ff449488b84371efd0fde1de91a9097a40821efd12d1ffa12f489b43bda04e46bc25b91b4862744ac89284b522450abe15783132112179c842403f89fe13f401f43b781a211ba1d9c18d00350ec603e801a87571f049f8439f86062f2a1c7c52306c10dd62b08cae84432a0c14e8a5904422a02174c21f05d1088611085b286e70a7c1498ef686df01bc5e88b2718560edc5404369a4c20bba1b2c3bd06f10d8e8859113096a44321b0c52107050d768fb84b723f90d2e1a08dfa81ab11ac23480d51ed9028e05188e886870d0c9a19124868740247bd843b1efd0816102838f06b10cbe9d181a4864b087c8f34321a0ca44cc14c8f1881a3034422e431788de034424d431588da0dea184c17501b90bfe07385f10d850af6004853e85671a7434742af862617cc2f59188853b187419240b98172224a140ced305423d6a0e5c1cb0b6106be13981b30e6e099c1be827304e204940d98011002606ba13dc29505424272131c6af0d8a410c7d242498022524a113c0910c8d07d632486c683e7024429641e582120f220efc43f235a12ec81241c78d26237c02b41618ea6049a059c0b5016600440b041a59e2a06568308299224d024e0498422825f07fc09781dc8313119c369416391ee1c120acc3b30161031606280ee82a711ec60940a7814e029452d4151836600820a1c5090d65046e08d8ed8827f0ca45b2411b9f260a647a8403f807e0372089c6e9228d04468ab8f23053241ca086c39f18fd03be0778ae106ba2b7a077c36906c62fca071c3df032902ee08683328173120c18b40759fda0fdc03a40b7816e12042398a8a816f1f94547407589b2460c2228f9e80bb11fc23a8c0a8063074c0e480dc804f075429e401b881e02e40c4802700624a541dc805d06e6147428a8719003601d400280ed01de00ec8d980b703e6076c089816f16d102e62078189004e00c494a801b01de49641dc807500ba0dcc01d851d0a2a1c6400183b9016e0e8c0ed8655200e30541bb828080630624018805d0117000c85581e10d9d00c6207803080eb03b4077827a80630174018801b24b20a0a018c01b031203b40778379077a09ec01383790de20ef40c4801b01da03bc03a805d0076147428a87190062101405c808b011a0ecc1a180ba8063177401886b318cd02de05b82bb0595036e0e781c501b90176013801b0076017c03f80ef00ba1f248cc811080bb006c01d805f00fe03b4077800327fe009c07180052156078406d896123ce041c089840f0a3a046c1ff927d057a171430b805d027e07d47768ba48237006c01d805f00fe03b49ff8003215607848f389610d45038e013801b0076017c03f80ed01de000c9ff840f0a3a145420680e327fa098c93e93010b8a17443598425023504fe32f945a823750dc2c340e381c6006c01d805f00fe03b407793ff04a210141ff8023011602341d9834b0175038e00d803b00be01fc07680ef27fe1c6c071811184c60c140d640e384a210141a283b301ba008c0d283a4804f103c0c4802701c604440ac806e82230dfc70f878b00364964088828300761ce49fe41118b02000c0ed86550401038e0c4800301c6058c2a6801b01da03bc013837f0076260c85581e127fe098c93e80db12c2185c0898111130649f4002806d060a046c0d685a71dd9038e00d803b01c60ebc05b808f038e161a071c01b0a9a009c1bf90fb21ee076c21d90fe815f146c2c99388804f0ef400d803b004e077c0f080af000601d4076813f1dca387c2c087890f0e2efc10484051d7646cc39c80e30286054c4cb8200827f006c05780ed01de000c0f0840d000a0ef4036854d2156260c9a980db12c204fc0a884ef044d02be1de80ae83bf009c00d83bd0076062403a80ed03ca387c2c08789177e08242028ebb03bd079600d925903ca094414141e5877a006c076803b080a0ebc0f281c7803600ec99e8512804f0ef41248005015e000c0e3802705fe26a20e3c3bd0036092405780ed00ea00ec20292591d7603bc1de803b0046038c1d98345038d02be057801a84f70754288424987060624001801b24b2092413d825300de26344ea861d071909ee209876d0ed20e8c30d80308493062403a801b007603b41de84051d76062403a801b0006038c2c385130ca9089e776811a842f00dc9914153800a389456b411182a61034285410d821a0442104c0030ca9079600d8ebb1a46077e07185868313085c00d413d820e04f20b7c16f0a76130c124405d80ba0efc38a81e1063e1b3c093927d0c72171424382b682db2ffc18a8c148207454c08184d5085e3e320acc36f06c904fe0ac8678817f3fdc2598ffa8153285c2ea868c80bb098c6e5403f841204fa00fcb6506d22b1a007c45f001d006e207801b007e017405f801f246e12842e785c7182e4c74718401f80ba0aa400f830901524aec44b8dcc8153017405f801b09ae0a4c83f80a91ead02fe01f801f0c5e124c154801f00ba103418485652865017601f801f00ba06242b180c72866) (ReplayFast.packedGroup 6 0x5ca139c79d067501ae1dd806a828707f40a141af8f8206ba0a5c14b06fd005e001801683bf112c0ef423987c236b20a1c20d028506be39a8bd280cb019434940ab8cca000c1ce406591be28bc3e68a5d04720ee46d080ab00ca1d5c1d181af07320b3a032c7cd14ba368411c83b900ca09cc09283970429019652e8da1015609f4001806507390906120847f08e62ce2086c36f021a10e425b8fc4821b12d42618f4081d33c140748fe7096e426a074c4b509863f7a00bc017047e104c23e40178caa0ec400b847d077e01e407a924b03c21b3439b80e90cba0e0a074c3b1021a03d200bd43706d21954034847d08f61b3404685d70762492c40287ff00f217242088ab31d760b8c172801701d10b8e2e2873705c609dc278838300e511f61d893b701e9005e3aa858f002e152a23dc65508f60e84619447b8caa11ec1d086cc88f708c49374467845e119222bc5f91b1110ee07e8101253e46aa21cc457206a10ec21c901488af237c7f39003052640ca180d07b060110ee21d840f1dd110ee801829f206510e621e9026884f00ec6d544258872465a135c0050b523e0c166913482f709ac0bd8bba81132f5404443898c5e0e22209c0cb059105e61178079001a01ec03b8179006211920b9c09102e50f5622b83d4880f11a414e846a87ef45f48c584bd20250f9603c838286cb0ec407a8069821a01a43ff85f90762000ca1b814d15a619649a9865f06ca3682136c07900e501a628e850d021a01e403487630eae0e0c1d8841104da48fa086c0790ffe01ca071c00301c5028655d8c830142043212dc62f04b50aee15d81f2824f1d9c27083891d5e342c315881d0bee0f940934317862e511a1f2c62d0c9d05fe03c817f02ee05621dec4c50aa90eb63548870855317dc8f68dd30d2a33a20c3c1870551022e0458a5e873f1f0c3df8d7e80cb173c3188064873b172c01743998cda0f321cac0d1268d0e4e1f4822f0a4d0dfe0968d5481cb08a40724371801a002c0098e7d08c9083e274820f03b90d8e9488b69033729ec5e58c11182a066c5fd427589ba497c398876e819f0d8c067840682e74b6c14e812a80ff00f403f8173033d04a634f80ff025107b6371872509164f8445488ab1166234c0f6827486d301e400d80f4859301e400d80f885871344a0642ad8c4e0ab2062c0c50a990ad679d8f4705863ce210ec21d0b55027e1d8809e84a707841928a5e844f094c16482b4804704c4096825300460f9411342b5856e0ad410f849486cf43cc786829920ad0d961a3827286a33d3c76b82991f090cee2b7860e861349c433a870c840b375410240e38ca618bc071427b877a0fda11bc4d307dd05c63248c3080fb070c184407980fa03d49848237015a145c28f827b02e20fbc2e280791b4105c6066817084f70334064851f28ba09ec93f430d86a2109c3b842f397fe0e7c60a423780fa0bcc11b80f901ea1614063836685e703d411b817d0cb20bcc02282ca85e703d411b865902fa0b2c023823701f2033428b817085db3b9c14c8fe484f717141794097812e108209bc27b026d0b1e2e284f685572e8c6278b84812b02541cc86eb0175090658f8b4a840b44e479b8285219907469ed910322c20a4c83c41cb8be21f620d4c2ab20d21794833405d80ba14d20d2cdf1072612246f84189861a06a20a9c43b2221044e8b7906681b3078453983bf025501ae05a8043039500be0178525003601aa067c4bf096644c2035c02f0a2a104438d806911be368440081d1022601ac8a38675072a0bb2053cc0902a629ea051c8df1b4101a61dc836480cb4af419d82ea805f00bc3b48068805f0ecc46f802f0822184403285170316028a032c065005e10440f0806911be0e0c3b683a32712186c053850d07fa04740d240a787060f2c20886110147028c6d0402f805e062c28b806911be10443b187571b42451c03581d10c1e19b4030402f80d201941c1837f0ec61db43ab83b907464e2409586f9068e1bec2088369005d028e8ef831b03a101a632a806580ca1da42fb8eaf0db101961d988df00ca19ac0674065a44e0ecc03284110a2e05f446f8da10c321f848a3811306e20ebc930849480cb10441c1837f014608cc1ce8c290cd219ac8a380650da6140c2468eaf066603645ca406580d201947578b9481470e0c20880a3270211f4286842481470e0c3e683b906fe10440c49389040a149c37d84fb09b605bc57180b5058e195c7ba80a7014508161c183b906fe104428683cb075a1c1c61486690da62004102846683130e0c1dc8411031216542c9824125ca104a0c4c38307721044286851b0b220f2c97281891851104e2338412805f0dfc1ad863f0df600ba23bced7051a3d82053c0a71f050a3e292801a843311dc147821888ef449c830829721f511d6633811c88df1024235446d8a4a1b6a22fc7a90e95117628e838286eb0dd45a48b4d0abe2d1a21fc4e50821107e20f8aab0abe2ad20c0c2c7167a0602212c6d31851107e2b58553155d104e950850f0da5101e89684b9226d044608884071e620a5c77a440785420a54849427b84f63ccc14b8ef687233cbc848829923610c2e002830a86eb15b41ba432787720c9a186c30d07210a7631a829c87f3094430240178a1e005a1eac3d507f101e635a807882cb00149a7411d82ca0474365436f9e86)) (q (ReplayFast.packedGroup 6 0x3b94291829b05b505c69db80050b3e16742cc8b9724d22eaa0b5c7830b36079c0fb87770b322ec4555816b19550516253929f0afa397a07cc0ef05ae1532074c37702e22dc2060c079003608c407c409b800a4c12025c0c1094d008e07480230962148c117809b0096077428b82070a4a1024188856708d605ec0a287690ebe0a1c0f083ff0a4601e40ff417b84f606ec002825e8137026c090c22f00f204b41b8409b804612c430a83ef0bf2123c0ad85c9095a10242588523045e01e400683b7092e09ec154821f0b42026a074c0230962148c1178079001a0104205807707de119430a85c90bf204b403f848f095a0edc2d0815b0135008e20780228137125c18940238962148c2c6822f00461954a4581dd034201941d340238962026c074812d0262118c2e382270022008a074c09b261a12c4291858d045e01e40ee8517040e06841518525062211bc68281ff04f5026e25885230b1a08bc04d80e903ba10242b340e9813612c423185c70126209c16c409b8962148c2c6822f00f2003407481dd025a04c404d80dd01a212c4a2e8dad096216340bd81bb072103a60e182070962148c2c6945d0a2e1494188846f0db609ec07481ba806b00d4090825c8587451c05140f981ea000c32a80c701f104f636b82c281e30afc167403d80f204f401e804301e10b1611e841284bf0f7c12f8ffb096a10e2086c2b5058a0b347ea40e981d2043416082cd06610ce60f992da866b04a41b343319fe643ac25b90e884bf0f7c25b84c32261061e53d8c1517fe097c604408b8116061a043c08b010d0c7e04593dc827b022c09e42bb81160aea0bcc08b02f107ce04581f28623022c1c941278116049a184c08b0611008e045802280fb022c03e409581160252010c08b004106ae04581aa8167022c059403f811600fa0acc08b02b1079604581e48287022c0a1415181160542137c08b04dd02ee04580ba8063022c01842e581161aca06dc08b01b50b8e045865e80c7022c03142cb81160b2a16cc08b0c8d0b3e0458710824b022c09242c38116170a15fc08b0add0ab604583f88293022c0a442ab8116138a154c08b08b50a4604583e8851b022c1e4428781160c7a142c08b0f3506660458198820f022c083412b811604aa06ec08b01b909f620082aa84cf451c7b681b8849b0f449a94233811608bc2d74161811618d40b0420596d22dbc2b4855116222fd45b641f181160aa2051c0a3003607c429941ff8d26125a0fdc517095507e604585b083e3231c051cda1014607c40fc88df089608120fcc0a31b4207e414f828525a243020fcc0a31b4207e414392d11e0507e66d092d11e5107c60f880a31b4207e414392591da907e66d092591dbd07c60518da124b24a22051cda103e2028c92c8f84814707c40518da125a24a1446f844b227107c60518da1051a07c492c8f6083e3028c6d092d1250a0a3422588df2171072e354860c8147028c78e8f1b1b42072c022847725a2112c78841cba3d636820d2c1850585065e265868c81334c0404c84068327449c87d8cef2255031e92c80c6819317bc2f59138818f031c06580ed0192064ca148da0832703b4198838d0532064c0ff82130b9e06f400280cd018e41a4215842120bd064e0768da0828b104421f932c81b308bc11983788117022c0a292d101b105166c18dd906f903661be814501b2064c1458dee8327064c1d880d9057e064c4638197013a0ce20c9c0d90326335a0cbc02f03e1064e0a2828d06f903663d0878f01b2027419c87ff0d220efc1dc90aa81b31e5c3c7879d077234042d280d8828b382c045c37d04ce0efc1dc808a80ab13ec668405189f60152014c5ed0d3e00a40d283bd17ae1d1c3a2886500a2219a01bc037098a0692061c04527a90216022921f011e064c05840558996078c00c849880a30d7c283821b01f60c8c0cb80550d3e03fc12684c5006e0f4c061838b0c4e233402881cb0c0e07ea028c051010a1f4a061c6e5076a051407f824d006e0f4c4278851109a211447d81f911b62ab479a80c30c0e19ec31182d90cc5091e0cb874f07e6155c48783a900a207e20fac69f0fe5072e2f189011e6906960e580e6830f0ec40c34087868a0492015c02b1eb6517426f8fc708823eea015c02b1f7611047e380871f8602a618884d307de002400580a8810f3eec2208fc7010e3f3c27580411dbe0a546db8f92810f091c7a280351f7611047e385ef04ae00ac31f81f5097a14a498681a511ea208440f80870fee2374900921b1d51091e7dd84411f8e103c2388edf052a3e4a0bfc5ef1142226441188ed06760972043c81f11ba1a748e284df1f8d00ae13e829108620b8c17282cf052210aca1080471d3246e426f840f239a1024015902303ae05fc09d402b86fe3cc48c780530056091c1eb829522ae0e5c40d88290faa0dbc8718087055a1f4c1c280fd01fe10ec89f84f3066a475c1a090c686ff095c1bf439791ea0014893437f88520dbe04692188677192475442e5852210ac21a91b0859f0a44215843523620b3c148843105c710ac8ba42cf852210ac47190928523465c148827c83eb17b434e84bd054a228444c882311da07d447a4291885611048d08817059e137ca2e83b11e5a423c148911c859f10ac2208dd7234109f613e8445093909f62128fba8427104c92241738426) (ReplayFast.packedGroup 6 0xe0c11781dd0312081c04a93ad01120094094817906cd0026002925923d60984004800b0b8e172415b833306d60b7c67782d507060c54117840307f60772007c09f000a018401892d111be47ac13080090b8e004c2c18423001d004e01891eb00160e8413085c9066600242e382b70b8a001c46f92d100c2004c04f8005010a2f54457848f25921a441ac92472522125c2a1403180c2004c19b809f000a0e84042800d0362028c0188d591b5a0154185876d00a23b4419084c303ea015c1a0836680a3006c02f807b08cd00c604f80050026028c03083a10102018c3c886f1068e0d3c037807300ae08bc1868051074207cc170949300621dba031c3a1013e004c03080a30102001404287430362018c171812b047222bc0d4826b01060a9c39982b706aa130c0a48ed1066902061a6828d025608e400c936080c3004c0e79259038a028c04082bf0f321e4c7b682e700c215fc039408197aa02141d08013039e028c0e29259001a02043ab86cd03560b8c0a882732522125c10c4081813e076c34880810ede0c1492c81bc810302145ea80b8802702c43c98013039e071405f40138186237c3b680b10f26027c00283a107461d0c0d88081014606b41678d591da2004c02a811306160cb42f384c302521142040c8af000a06c47fe9065226e3e0c04082c1225a4364038831b1ab208bc06c80c521fd030e0588793091e074c0e480bf81e2028a058c3a10d2e02c405f87590e66030c05140c78f2207a40b982ee8187027c1d083a3095e030c6d6820f045e036407785a281870e8404f84af010a2f540e781c509d204949488497037902fe1d080b10ede04ac0e981c90146185c15f827681631d5c17180a3042a185c13b82490799027e1d1809f010a245204fc08507462f545b28a6116de4d2c42f922f013d02b65ea80a983222dba04fcbd516de2d942408c2c812f007c292813e8113053c119408786ba02fc8fb408586d20e8c04f8089012e03b40658087010a3c540fb80c70152025c044808501da3c542c5945d032902a689492d1224a418413f8b4f16ce10d416e4089810a021c04b80ad000602241ec80a90162075407e80c304ca4182061cff9221206c42fa821703b647fa058d10901fa06c405881d51ff102c689585f1098a085a054c3a3013f025c00280cb0006377204bc231059102265ea85d90b9a093c19591ef0ca6076c8a7821d134226949f48998810f08c404f408597aa08c4001809f00b9019e0518c1706a10156002839a80a3223c089870304162f1a025c62f00060034326876d0d2e078433483c5083a29ac04b91ef257200241f78342807b021c15f82aa80730d0410a4033899e0152000c039000200ca01cc2f70072103411140018002519401e403980720be402583b1007a000402882f100ce00340934051876200f421784270475012e01c83f10821010e2728614807f3a742de8cc3074211b201ec279007a00042258259007e10cc1c4823a807f00f41f18088807b0be401cc00109ca502417b945d00670ae414c82f4800300f41158279007e00cc01c823500960be4262800100862ac2025c22b007a09e401f8033007208d47f180e6807312c425c84bd05f2000402381d71d9100ce01f803d04f208ac01982f9008e00e411a8491113a21fc1b781db05a6106454d823a807300fc01e827900660be4023859f0b3616742cc80a909a608dc2e6803918de323c64384a5072900e601982f9007e00f413c84d30b3e167401c850f18d500e626991cd0a1e012c94f81450a72043c11f8284806700fc115803304b200f413c8085057200e411a805103b610c411d942b0baa397c0cb4051886208ec29b921f00a207ba01cc03902fe1242042c03f007a09e401982590456055c17b802d010a1bcc11a408583b601142cd85990862030c11d808f0a6e50ac058921f010a18cc00180cd26a62fc465582fb24560c0c62d4157807a09e401f803300cf09640ed8431267e08ea01fc03304b20bc401f844705f100fe178803f0456019ca2e80e785720bd4207887c80cf103c17a859b0b3a0bdc2668409046a0acc111403f845612c425a84bf098608d417c800108c617249518517082900f6019825908960be422682f1081e238c17a82f705320ae2019c22b007a019c17c827900661bcc11a8433047618bc17a80e7000200fc25f82f10a6e38bc028841d012649b40df40e780661bcc11a84330476131417a803f806600fc111805108920bc2033c22b0b36103c20482f505ee088c1fa8875113e4c7c0008299054a0ae40338234811309e4178844905f100fe073921507e900f60bd80890caa01a417d816b02f618bc04487c72862332c11581710caa07dc2cc800525220be40ab8ba314c608f40df8655007a131425c81e71aae35ac3b081e1007e0b920b5c17b0caa02240fb823b02d60be20fbc06926f505ae0448079045605ac25f84b9098a0bc411a8b55000105ae0b882d3083221bc4328881113e08ac0448079092208d421782f116aa0ef4000408982f605c40b586550112332c94880b5074629ca044c005016a166c2cc808883cf12fc2628d6c82d705ec32a80b517aa05ac8a78dab084e011466c8d851c1905ee17d817b0f9606860f0869682f70bec0b880050006167c2cc8b9714ce4a4417e8b5a82e30bec00b808d0b82001401781710a42))) (q (q (ReplayFast.packedGroup 6 0x3c4a00cc1eb0035004e0db8ff8801f06cc9234009801e00a400483a3273201ca007c51f00be02141d1800f1afe0e7c1a9400f80260024042800f074239f4a38400f80260024042800d0742006400784e90b9e171c31a819926d9003e00c800f002608bc02f8029001202141d18bd50ebe1d4c0e2802306b6025c2928030804701ac187852502fa00d200cc0090742004c00c806309d100663cc87910026017c0048085001a006401185fd115a18f41c340238026076c00486a5001e00fc1178085010e050c02a818e8033004c0e281db00121a94007803f045e0e8c292827306f61b7424685fd010e0484668400f8742004c117800907460064011800f0a4a0dec0a7875f0ea6071401a8347014500d601e8314804700243548085001a177c274914f0b9e171c31a936d094e1bbc0cc400f80be00a41d1800f082e0c3c5b4400f8012006435483a3007e08bc02f8029010a2f543b8831d0fea4b7c37c879905ca305c0ad80d7001d00661d183a1002600fc117805f005200245fa814b0032008c20b85250ee21fd496f86f926da1e6401d8c1709d20c92011d0fd03b62da460890ff061e14ac2ef90f88033002438c83a3002608bc004837b029e036c103801904e6028a00cc207058e0c5401082e70031004e014805f045e002401f801300c2037401a819d00320c6c6d681e10ed6068c3688b690046021a035ca6101522d9201ac0090ed600fc009822f00c2125402f8029006a36b4107806382c24db201ac0090ed608bc01f801300c202141d1878900be1e643488d7f01ba06740d186d102ba00a45ea81b1040a3ff4832912d019200d2030c2070ed6077201fc177026204b4117800903aa00fc030805f00520024042800d07462f543af87530032070c01e865b03c20c6c06e82e906b236b4068809716ca018c53382690fda2d6a031d22910ae20cc5308b4f16ce0cfc5b04061826205dc096822f0f121e440e180dd043e0544051405f8ed2002202ac03b03f100d6080803480534dac0044001800200a2028c001048d007e00081ec80331d7c3a9812a80271dac457400f823a06f413e400b801644a40a991348017002c88484412219002e21e82548013002c004931f0016003c042802e801f003c1d1809700260024042800d003235fc52f80d300fe071a00cc00b0012007c009820d0012021403540138012021492a801300160024042931f005d004e00783a3012e0e8c04280130032002c004801fa63e157200ccd7f257a297a009c3a1001618c4007800907460a8ca4985df00320b64a30801f057a162c081400f801600244ed83a3001e004c1d081d5039a070c3b1875705c6079402880dd0a0a0b6402a94930dee0d3c15d4055911e479c0a880c480a30e84009800900161d8c0f281d5001e276c1d1820d00aa223c07c812d00a10156048949280a308341d080130012002c3b181e50eae070c0ec81cd001e00141d180f9026204cc10f815125be105c1a4851904de522c06740138016003c00489db010a0e8c1d081d5039a07640e18013020e0374028814f28c20154447844f0a99015600285df261d01463c9878b13b600340788051111e524c619801100fe0a22028c2d901dd004e00481c3039a07543c9878b0f32003c4ed83a3041a0a7401e888f06ae03dc1a4400f80120e8c00787990f161e4c1d081d5039a07640e18013041a00f40c2829d041a1e644ed837907060d640848e8700e21a6c37f8055000a1d0ca30849f019e0f7417f403d84060542009c009039a01f4083800b00120214a30802e801f0e8c007838306f2002c37882e2801f0614004400b8012276c1d181d500160e840e681d9091e003c6d6801300fa04b40988175043e0622009c379070613c43de8339068a031a007c00900160e8c007813308b9003e005835b010a0e8c5b28a61122a02b45b4400b8012075404283a303b2002c00787bd073e04fc88190ff089a3de2007c00b0746025c1d18085001207541d081d92592002c3b7800f0e6a070c5ea801325f604b4098827504a6081487f401393b601ca007c1c303b207342ef8173020e0b64a308918801700240ec92c9038607341d081d513b6021400683a31b5a168c07b854d0692053c2bf815501a6067a004c09f000a0e8404283a317aa003c3c4878b0f7e1ef43b187650012002c04e81cf038a004c028803106f60e0c2bf851f007a035c0c38497080900f6042800b001e1ef41d183a1013e1e243c587630eca0024009805100620e0c0e7851f062a071401e80210a2e174402f8371253d017e1d1800f0f7a027c3c4876307421e2c3b280090026014401883830f7e00140428bf504be147c1b1403180620c3a028c3a30742027c00787890f161ef43b187650012004c005809d0f7e0014042807117ea097c028805f061e153428f819a80bf0e8c042809f001e1e2c3df87bd0ec60e843c487650012002c04e8013000a01c412f80510696028a028c2eb252216ec18781870a3e1532009c00b038a073c1d183a1013e003c3c487bd0eca00142ef941309d232ec2e785d5002602ec17080a28027004c1ad80318a9a00963b88348802702340e780a305c209dc00980db008e0d141ed401385c20ab2005c00f0ec6027c00283a307421e243c587bd0eca00240d48085001a1d0c0d888af0472020c1538d1904d633bc26185a306f6) (ReplayFast.packedGroup 6 0x440018efd03fa148c29083810f96146c3838cb11fa613e400780070065004600185210a46484c01a4003802a010c001802500221704045803985860112008c011004a17e401d8041005a002405180d5007100ee012800d0065004601285f9000600b4008803b092d00460218003004a17e401680b500be4b44028878b0cd202ac0dd876d01460044280804706a101463838c2905c60eba021c019008600944b285db08ae47a401cc02508ae017c2fc92d1037650e41a880390a5d011e216844321c20b0484640438006009412d85408073009402f82c10bf20004016842d21a900ae3a1802a80674aa4012402f89062e02012c003005d005e28f81fa8007000c0da80030caa0d940288003008e00cc2f081bf0caa1db43de9307007218bc02d85c7002e1604012826d289651740b782f30ffe4c3a01cc0030caa0534023803300a204f42fd826c8067014400186550b0206fc3b683ab00f2149c021803308f215e400480528067014400186550b0201e40198039000a064a029cabb044a06ec12081c1014101461b482090eda0eac01983b100a2237c02f807900d207dc30d8c13164a15b419040518ed2000c0f8404f85020a5c14a8ede80970c64000404580421042018cfbd053e0a4c77d40258656093200fc55b003d00660278019008a017c9b483b1081e0ecc00d80010e0e060c29285230a3e01dc28b803118ce0f9c25580248063028c0ae804b0ee200c4053404b855e12ac5ff83290095013e207805f008a006c00081830a46147c1d881232426401a025cff521ee3bc487e4019a6d2017c02283b300360194338876319fa006c0c186710f121034207851f0a2e000400c927d0505006600d80791dca019400c88f1182e12ac9808474808b006c2fb85250a3e0112024c00300b901163b4816880770354051403780020034a2e4033800601aa016c62f0cae194c3b1804a802b017c000c0151e2a449c000829920c100069688000802b0ecc10c8015280244aa00ac063224d004e0c1801a8003442478a802d07a638042088033122e00ec43280fb113201247fc80130d7200542a7804521e20f0c07f869f00aa141c191803700021c040af821b00a1005620880330076442478a891710ca22640248ff900260054022d25b014500568928ff9221243c42a1869f008a013c01b4013a21244ac00984e128ca0182009d12b0396448c2f486090d3600542798db70396448c029815d01d6519400940538e32149c9c49398809300ec024927b225501268848f15006600ec2f4891710d2237402481a522461a742389125009e1b1a019c411049e442425880331ff201241e7912b097e12e48929123034a13ec08584a90a72078c87d828b216a114c06882d923ca04e4227857d0a4d00ce2088f152212131425d912b2246072c01990fb022a014a01dc03b21f5018e87d828f19dd01869688542802704640098db72249014e87880ff22123544258811923fe059c283912b09760eb4891404f8e924d9c89440478bb2173432940438762038c1fe8b50807304ec4a7829b00c100ae36d92e30871004e0098f7e804f043415a8fe505823fca011c4450055003602184df099a10241f683eb004649b457c8669040e003418b8692801b4d94001800d034e05041808d0b23a5008e20484cd09be010c01380430d26102401084e5099a137c02f8043081e146c28e851f008e0fac03180230f7e4b44001800d009e028c3838cb100e600e435b4023a88e18fc0018a9d001a3abc6858657078a18849688023185202da011c1bb045a1ed402980670046107a029c4ed078e4b0442f87ef00e22f9c05e80a51ede05940728fcb1f4e3f1c7d7824b0be61a74029860b07a901c654c8ab504222aaa011c0df086e008a031d447000600344b292bd00c60dd47c1842d2235011e1f5869328721efc4b28011a76a30cc0088737001e028a021c4090086146c24b80470042088404c92d11b59011e12d8f2708d1010e010840f01e9009e3498cb10a8a1524103926d0c7500862078a9700ae0084021823f00fa011c402883d0592009c0518251042604941ec85c51fc201c2013c2c900f2011c20484e7004e0f6408584710101010e02184df0c3e010c26f8021100a2b7402391cd00fa01e4004873500f60e0c28a933d05a1010e03e8021008e010c03f873503ee4b24247928f064e0f9203fc07f00fa0084968840907c6201404084cd03020c841b981050af502062a485470f26023c0dc845880ff01f401092d103462b74060831f03760cba03ec02100f201f42908383008e4e2456e81db00f602ba03ec409004207bc01092d100060174197407b847a002416540718682045a014cc15180a2bac1588c1e804301c4023807b0042147c28d8029039e07e203dc3cb03f100869bd869323921714023807100f6010c04e840900fa07540e281cf071e028c010930103fe061c6bf840480fb011c038815903160d84121407b83b605642db83cb14e101c603891c90b8a477c051407182fa143402380b3068a028a035c0090ca9018e103812e80c33fd402fc0611c8a01840029207058a017a030c06100be1f340d0405f80be000c04d4061800a2dc202fc0051229015634f8bd6807f1f2c001800d01e61a4a01ec14727c500ee1508f14806b4e241c1403188c209c2014c24302b1008e76d8f2b01c2)) (q (ReplayFast.packedGroup 5 0x1484037851b0a1e148c001801315de308c1588c18801b146c0274005800a00e2005c13b003d00060008009801201bc290802a8013120c005803f0056000c01780030086190437f851b0a46011401d857125c6002400c85b5006a31b402a400b8a1e00aa003c8a711620072001c51b000e000c5ea8523002a002ca2e80210812003409d848300460124008400d8276015c02d80270132011a005cbd50006006c291813b001a06bc019850f001500363b580150a461484001938900ea003401882008037005402e84830089002e03a8fb30b6e002c02982910baa024a005c26303be005422283f680131b6c97191c2800f006c00a8523005500160038005005e002a003c0030012001401980070489002e028800a8027004c00b401f80ae007c00b400d805a003202ec02d1829016e0168b7080af00b446b4029805a00a2028c02d01d10136016816c808f00b4026403d805a2baa01bc02d183d005e0168c30801f00b46134007800e003c0108037081e0d42003c0070015004e18c8042801f1114000400b802e002c0098f1c8017002c036800e8017005c005860100a24ad47c38001088644d200bc00b25a2003c00d840f222240040c6913903a20c1c00b94012279005e00d815d0a0e43d47788017225d002e1228047001500663d486e3007a006402c8135114e19ec0b14041805a30140208483005a026c000404f80be0004015c02d009d007e258802a80331ea400f400391be000c00c805680ab04ec024802a805b00b434940539f66115403a403180be00cc01081db0006002a006c031001901460189254809f00c405c404d80621562024c031023d011e0188dd6808b00c453d404380622a1a020c03114ed00fe0188a7c807700c452840398062298201ac03114fd00ce05a8031806200cc02f800306d2076c01a4033806201e401c8383006201e401c837906d20e941d787370f7a2acc019830904ce028a01cc3b1007100ce01983b1007600e6925803906d100ee290803a804719fc011403b87ca00c6018826c806b008400540258d7e0092019c049002900c692c8368805f1954016c0190006071a012c6e31d6900461769030801f00c49ef400d805e106a003c021081e003c006804d0006001c0888025085a3c8477982971e590036008840f0042000c006945d026e110c0034011801e103c0108f2f1dba10dc0128f2a801f17e493980030042103c00381110042003c008842d004a0a8484740258bf200b2008c0031ea241cc221842d20ea41c43b68456801f000c12b833c800f013c08d4003800600440038025271217e400740078022000c01285f9000e003e3b6803e800f) (q (ReplayFast.packedGroup 2 0x402085210006002400b800d00ba4b8c9c4854f00de1f3c2878523006e002c3718c6d001e1c94245805908be001c21e88a3098d0006002804f0a46000401e800900950006008804f0a4201bc28d850f000a08a41e0836d00020c640268025006d0006027852100de146c2878523078200040144011809e) (ReplayFast.packedGroup 0 0x15009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31161 : (runProg 6 (evenMask 217) (s31161,get4 s31161 0) p31161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h84 h86 h88 h90 h94 h100 h102 h104 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3436,(R Z7093 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z4512,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1798 100),(R (R Z5536 u26 26) u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2577 113),(R (R Z6373 u88 88) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z194,Z3666,Z7251,Z194⟩,⟨(R u20 Z974 20),(R (R Z4822 u26 26) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z2045 38),Z5834,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2872,Z6616,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z415 1),Z3864,(R (R Z7509 u88 88) u116 116),(R u1 Z415 1)⟩,⟨Z1190,Z5038,Z1190,Z1190⟩,⟨(R u108 Z2223 108),(R Z6018 u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3082,Z6767,Z3082,Z3082⟩⟩,⟨⟨Z605,Z4172,(R Z7763 u116 116),Z605⟩,⟨(R Z1445 u84 84),(R Z5359 u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2381,Z6174,Z2381,Z2381⟩,⟨(R u63 Z3242 63),(R Z6953 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R Z7154 u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4636,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1920 u102 102),(R (R Z5575 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,Z6448,Z2700,Z2700⟩⟩,⟨⟨Z261,Z3706,Z7289,Z261⟩,⟨(R u20 Z990 20),Z4885,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2116,Z5857,Z2116,Z2116⟩,⟨(R u49 Z2930 49),(R Z6648 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z3919 u26 26) u90 90),(R Z7545 u88 88),(R Z480 u26 26)⟩,⟨(R Z1259 u26 26),Z5095,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6052,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3125 63),Z6821,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4294 u86 86),(R Z7812 u116 116),(R u79 Z647 79)⟩,⟨(R u94 Z1536 94),(R Z5398 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6206 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6998 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,(R Z7181 u104 104),(R u65 Z65 65)⟩,⟨(R u79 Z794 79),Z4696,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1938 38),Z5660,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2767 38),(R Z6544 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3759,(R Z7359 u116 116),(R u15 Z315 15)⟩,⟨Z1082,Z4915,Z1082,Z1082⟩,⟨Z2154,Z5947,Z2154,Z2154⟩,⟨Z2982,Z6699,Z2982,Z2982⟩⟩,⟨⟨(R Z511 u90 90),Z4032,Z7629,(R Z511 u90 90)⟩,⟨Z1369,Z5179,Z1369,Z1369⟩,⟨Z2338,(R Z6091 u116 116),Z2338,Z2338⟩,⟨Z3175,Z6895,Z3175,Z3175⟩⟩,⟨⟨(R Z697 u30 30),Z4360,(R Z7841 u116 116),(R Z697 u30 30)⟩,⟨Z1606,(R Z5417 u86 86),Z1606,Z1606⟩,⟨(R u49 Z2517 49),Z6232,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3293 127),Z7023,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R (R Z7208 u88 88) u104 104),(R u65 Z118 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z4785 u26 26) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2015,Z5748,Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R Z6575 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z369,Z3827,Z7464,Z369⟩,⟨Z1167,(R (R Z4968 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u108 Z2174 108),Z5984,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3017 u90 90),Z6729,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z568,Z4098,(R Z7685 u116 116),Z568⟩,⟨Z1401,(R (R (R Z5327 u26 26) u86 86) u90 90),Z1401,Z1401⟩,⟨(R u38 Z2357 38),Z6136,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3217,(R Z6918 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4420 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5463,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6296 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3341,Z7049,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z7112,(R u65 Z20 65)⟩,⟨(R u79 Z749 79),Z4532,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5559 u26 26) u90 90),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2596 49),(R Z6388 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,Z7256,(R u65 Z221 65)⟩,⟨(R u20 Z978 20),Z4834,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2083,Z5840,Z2083,Z2083⟩,⟨Z2881,Z6623,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R (R Z7524 u88 88) u104 104),(R u65 Z440 65)⟩,⟨(R u20 Z1194 20),Z5046,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2231,Z6024,Z2231,Z2231⟩,⟨(R Z3094 u44 44),(R Z6779 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4254 u86 86),(R Z7767 u116 116),(R u108 Z609 108)⟩,⟨(R Z1470 u30 30),(R Z5368 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2390,Z6182,Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R Z6958 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,Z7159,(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z4650,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1926 38),(R (R Z5579 u26 26) u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2719 49),(R Z6467 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z268,Z3718,(R Z7293 u88 88),Z268⟩,⟨Z1025,Z4892,Z1025,Z1025⟩,⟨Z2131,Z5862,Z2131,Z2131⟩,⟨(R u113 Z2946 113),Z6660,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z484 u26 26),(R Z3986 u86 86),(R (R Z7550 u88 88) u104 104),(R Z484 u26 26)⟩,⟨Z1277,(R (R Z5112 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2295,Z6064,Z2295,Z2295⟩,⟨(R u63 Z3136 63),(R Z6845 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4302 u86 86),(R Z7819 u104 104),(R u79 Z658 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5402 u86 86),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2454,Z6211,Z2454,Z2454⟩,⟨(R u63 Z3265 63),Z7008,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R Z7188 u88 88),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4712,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1942 38),Z5728,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2773 38),Z6556,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,Z7387,(R u79 Z331 79)⟩,⟨Z1089,(R Z4939 u86 86),Z1089,Z1089⟩,⟨(R Z2159 u44 44),Z5960,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2991 u26 26),(R Z6706 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z4040,Z7648,(R u15 Z531 15)⟩,⟨Z1377,Z5186,Z1377,Z1377⟩,⟨Z2344,Z6099,Z2344,Z2344⟩,⟨Z3194,Z6900,Z3194,Z3194⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4380 u26 26) u90 90),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1631,(R (R Z5423 u26 26) u90 90),Z1631,Z1631⟩,⟨(R u113 Z2527 113),Z6246,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z7032,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z7213 u88 88),(R u65 Z129 65)⟩,⟨(R u20 Z922 20),(R Z4796 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2024 u104 104),Z5752,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2840 127),Z6588,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z378,Z3831,Z7477,Z378⟩,⟨(R Z1176 u88 88),(R (R Z4975 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2178 108),Z5994,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3037 63),Z6747,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4112,Z7742,(R Z587 u44 44)⟩,⟨(R u20 Z1411 20),(R (R (R Z5333 u26 26) u86 86) u90 90),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2361,(R Z6144 u104 104),Z2361,Z2361⟩,⟨(R u94 Z3221 94),Z6934,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4444,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u36 36),Z5489,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2544 49),Z6327,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,(R Z7054 u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7133,(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4544,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z5567 u26 26) u90 90),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2632 113),(R Z6396 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3689,(R Z7274 u104 104),(R u65 Z232 65)⟩,⟨(R u20 Z982 20),Z4856,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2104,Z5846,Z2104,Z2104⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6631 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z449 65),Z3879,(R Z7529 u88 88),(R u65 Z449 65)⟩,⟨Z1198,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1198,Z1198⟩,⟨(R u108 Z2274 108),Z6031,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3101,(R Z6796 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z618,(R Z4264 u86 86),Z7793,Z618⟩,⟨(R u94 Z1480 94),(R Z5372 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2398 u102 102),Z6194,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3253 127),Z6978,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,(R Z7170 u116 116),(R u1 Z41 1)⟩,⟨(R u79 Z786 79),Z4660,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1930 38),(R (R Z5585 u26 26) u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2733 113),Z6488,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3733,(R Z7310 u88 88),(R Z295 u102 102)⟩,⟨(R Z1070 u86 86),Z4898,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2136,Z5869,Z2136,Z2136⟩,⟨(R u113 Z2955 113),Z6671,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z496,(R (R Z3996 u26 26) u90 90),(R Z7556 u88 88),Z496⟩,⟨(R Z1285 u90 90),Z5145,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2318,Z6072,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,Z4320,(R (R Z7827 u104 104) u116 116),Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5408 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2478,Z6220,Z2478,Z2478⟩,⟨(R u63 Z3269 63),(R Z7013 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3595,(R Z7199 u116 116),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4737 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1948 38),Z5737,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2801 u86 86),Z6562,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3771,(R Z7399 u88 88),(R u79 Z341 79)⟩,⟨(R Z1100 u30 30),(R Z4946 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u108 Z2166 108),Z5966,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3002,Z6713,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z550 79),(R Z4060 u86 86),(R Z7660 u104 104),(R u79 Z550 79)⟩,⟨Z1388,(R Z5315 u86 86),Z1388,Z1388⟩,⟨Z2349,Z6104,Z2349,Z2349⟩,⟨(R Z3203 u30 30),Z6905,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z712,(R (R Z4404 u26 26) u90 90),Z712,Z712⟩,⟨Z1659,(R (R Z5427 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z6264,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3316,Z7036,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3644,Z7230,(R u20 Z155 20)⟩,⟨(R Z964 u84 84),Z4807,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2029,Z5820,Z2029,Z2029⟩,⟨(R u127 Z2849 127),Z6596,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3848,(R (R Z7494 u88 88) u104 104),(R Z400 u88 88)⟩,⟨Z1181,Z4984,Z1181,Z1181⟩,⟨Z2187,Z6000,Z2187,Z2187⟩,⟨(R u127 Z3051 127),Z6752,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4134 u26 26) u90 90),Z7747,(R Z591 u44 44)⟩,⟨Z1426,(R (R (R Z5337 u26 26) u86 86) u90 90),Z1426,Z1426⟩,⟨(R u38 Z2365 38),(R Z6158 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3232 63),(R Z6943 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4460,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R u49 Z2549 49),(R Z6356 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3399,(R Z7068 u88 88),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,Z7146,(R u65 Z28 65)⟩,⟨Z758,Z4624,Z758,Z758⟩,⟨Z1897,(R (R Z5571 u26 26) u90 90),Z1897,Z1897⟩,⟨(R u113 Z2636 113),(R Z6424 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3697,Z7279,(R u65 Z239 65)⟩,⟨(R u20 Z986 20),Z4879,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2109,Z5853,Z2109,Z2109⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R Z6642 u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z459,Z3883,(R Z7540 u88 88),Z459⟩,⟨Z1202,(R Z5084 u86 86),Z1202,Z1202⟩,⟨(R u108 Z2278 108),Z6036,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3113 108),(R Z6802 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4282 u86 86),(R Z7801 u104 104),(R u15 Z622 15)⟩,⟨Z1490,(R Z5394 u86 86),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6200,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),Z6993,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3540,(R Z7174 u88 88),(R u1 Z45 1)⟩,⟨(R u79 Z790 79),Z4678,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1934 38),Z5628,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2744 113),Z6538,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3739,(R Z7318 u88 88),(R (R Z299 u86 86) u102 102)⟩,⟨Z1075,Z4902,Z1075,Z1075⟩,⟨Z2144,Z5915,Z2144,Z2144⟩,⟨Z2965,(R Z6692 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z507,Z4018,(R (R Z7564 u88 88) u116 116),Z507⟩,⟨Z1343,Z5169,Z1343,Z1343⟩,⟨Z2328,Z6080,Z2328,Z2328⟩,⟨(R u127 Z3162 127),Z6884,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,Z4344,(R (R Z7831 u104 104) u116 116),Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5413 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2504 u104 104),Z6227,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3273 63),(R Z7018 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z7203 u88 88),(R u1 Z104 1)⟩,⟨(R u20 Z876 20),(R (R Z4754 u26 26) u90 90),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1989,Z5742,Z1989,Z1989⟩,⟨(R (R Z2805 u86 86) u102 102),Z6568,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z349,Z3794,(R Z7407 u88 88),Z349⟩,⟨Z1148,(R Z4950 u86 86),Z1148,Z1148⟩,⟨Z2170,(R Z5975 u88 88),Z2170,Z2170⟩,⟨(R Z3013 u90 90),Z6719,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4072,(R Z7671 u104 104),(R u79 Z557 79)⟩,⟨Z1393,(R Z5321 u86 86),Z1393,Z1393⟩,⟨(R u38 Z2353 38),(R Z6116 u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u94 Z3213 94),Z6913,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z4413 u26 26) u90 90),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5457,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6282 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z7041,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3651,Z7236,(R u100 Z180 100)⟩,⟨Z969,(R (R Z4818 u26 26) u90 90),Z969,Z969⟩,⟨Z2038,Z5827,Z2038,Z2038⟩,⟨Z2859,(R Z6604 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3859,(R Z7504 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1186,Z5030,Z1186,Z1186⟩,⟨(R Z2214 u44 44),Z6007,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3062 127),(R Z6761 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z599,Z4148,(R Z7753 u104 104),Z599⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5345 u86 86),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2375,Z6167,Z2375,Z2375⟩,⟨(R u63 Z3237 63),(R Z6947 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4484,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),(R (R Z5519 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),(R Z6368 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,(R (R Z7088 u88 88) u104 104),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R Z7094 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),Z4524,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1800 100),(R (R Z5538 u26 26) u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2593 u116 116),(R (R Z6375 u88 88) u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3671,Z7253,(R u1 Z200 1)⟩,⟨(R u20 Z975 20),(R (R Z4823 u26 26) u90 90),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u38 Z2046 38),Z5835,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2875,(R Z6618 u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R Z7510 u88 88),(R u1 Z426 1)⟩,⟨Z1191,Z5042,Z1191,Z1191⟩,⟨(R u108 Z2224 108),(R Z6019 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3086,Z6769,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z606 108),Z4174,Z7764,(R u108 Z606 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5365 u86 86),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2384,(R Z6178 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3244 63),(R Z6955 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,(R (R Z7155 u104 104) u116 116),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z4638,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1922 u102 102),(R (R Z5576 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2701 49),Z6456,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3707,(R Z7290 u116 116),(R u38 Z262 38)⟩,⟨(R u20 Z991 20),Z4886,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2121,Z5858,Z2121,Z2121⟩,⟨(R u49 Z2932 49),(R Z6651 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z481,Z3950,(R (R Z7546 u88 88) u104 104),Z481⟩,⟨(R Z1260 u26 26),(R (R Z5104 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6056,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3126 63),(R Z6822 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4296 u86 86),Z7813,(R u79 Z648 79)⟩,⟨(R u94 Z1542 94),(R Z5399 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6207 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3262 127),Z6999,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R Z7185 u116 116),(R u65 Z66 65)⟩,⟨Z810,Z4700,Z810,Z810⟩,⟨(R u38 Z1939 38),Z5688,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2768,Z6547,Z2768,Z2768⟩⟩,⟨⟨(R u15 Z318 15),Z3760,Z7361,(R u15 Z318 15)⟩,⟨Z1083,Z4917,Z1083,Z1083⟩,⟨Z2155,Z5955,Z2155,Z2155⟩,⟨Z2986,Z6700,Z2986,Z2986⟩⟩,⟨⟨Z512,Z4034,Z7644,Z512⟩,⟨Z1370,Z5180,Z1370,Z1370⟩,⟨Z2340,(R Z6092 u116 116),Z2340,Z2340⟩,⟨Z3177,Z6897,Z3177,Z3177⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4370 u26 26) u90 90),Z7851,(R u94 Z703 94)⟩,⟨(R Z1627 u30 30),(R (R Z5418 u26 26) u90 90),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2524 49),(R Z6238 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),(R Z7024 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R Z7209 u88 88),(R u65 Z126 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4788 u86 86),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2016,Z5749,Z2016,Z2016⟩,⟨Z2829,(R Z6576 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z372,Z3828,(R (R Z7471 u104 104) u116 116),Z372⟩,⟨Z1168,(R (R Z4972 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u108 Z2175 108),Z5990,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3024 63),Z6731,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z576,Z4100,Z7733,Z576⟩,⟨(R u20 Z1402 20),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2358,Z6139,Z2358,Z2358⟩,⟨(R u94 Z3218 94),(R Z6929 u116 116),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z728 15),Z4424,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,Z5481,Z1712,Z1712⟩,⟨Z2541,Z6310,Z2541,Z2541⟩,⟨Z3372,(R Z7050 u116 116),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7117,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),Z4536,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1848 100),(R (R Z5562 u26 26) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2597 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3682,(R Z7265 u104 104),(R u65 Z225 65)⟩,⟨(R u20 Z979 20),Z4851,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2084,Z5841,Z2084,Z2084⟩,⟨Z2883,Z6624,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R Z7525 u88 88),(R u65 Z441 65)⟩,⟨(R u20 Z1195 20),Z5051,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2241,Z6026,Z2241,Z2241⟩,⟨(R Z3096 u44 44),Z6791,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4256 u86 86),Z7768,(R u108 Z610 108)⟩,⟨(R Z1471 u30 30),(R Z5369 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2393,Z6184,Z2393,Z2393⟩,⟨(R u127 Z3250 127),Z6972,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R Z7160 u116 116),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4652,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1927 38),(R (R Z5581 u26 26) u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2727 113),(R Z6468 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z275,Z3719,Z7305,Z275⟩,⟨Z1027,Z4894,Z1027,Z1027⟩,⟨Z2133,Z5863,Z2133,Z2133⟩,⟨(R u113 Z2947 113),(R Z6663 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z485 u26 26),(R Z3988 u86 86),(R (R Z7551 u88 88) u104 104),(R Z485 u26 26)⟩,⟨Z1280,(R (R Z5113 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2300,Z6067,Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R Z6856 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4310 u86 86),(R (R Z7820 u104 104) u116 116),(R u79 Z659 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5404 u86 86),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2475 u44 44),Z6212,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3266 63),(R Z7009 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7190,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4716,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1943 38),Z5729,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2781,(R Z6558 u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z334 79),Z3764,Z7394,(R u79 Z334 79)⟩,⟨Z1092,(R Z4941 u86 86),Z1092,Z1092⟩,⟨(R u108 Z2163 108),Z5962,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2992,(R Z6707 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z539 79),Z4048,(R Z7649 u116 116),(R u79 Z539 79)⟩,⟨Z1381,Z5187,Z1381,Z1381⟩,⟨Z2345,Z6100,Z2345,Z2345⟩,⟨Z3198,Z6901,Z3198,Z3198⟩⟩,⟨⟨Z708,(R (R Z4392 u26 26) u90 90),Z708,Z708⟩,⟨(R u94 Z1644 94),(R (R Z5424 u26 26) u90 90),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2528 113),Z6248,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),Z7033,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7214 u88 88),(R u65 Z130 65)⟩,⟨(R u20 Z924 20),(R Z4798 u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z2025 u104 104),Z5817,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2841 127),(R Z6591 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z379,Z3832,Z7484,Z379⟩,⟨(R Z1177 u88 88),(R (R Z4976 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2179,Z5995,Z2179,Z2179⟩,⟨(R u127 Z3045 127),Z6748,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4116,Z7744,(R Z588 u44 44)⟩,⟨(R u20 Z1412 20),(R (R (R Z5334 u26 26) u86 86) u90 90),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u38 Z2362 38),Z6147,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u94 Z3222 94),Z6936,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4448,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1752 100),Z5490,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2545 49),Z6344,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3394,Z7058,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7135,(R u65 Z25 65)⟩,⟨(R u79 Z754 79),Z4548,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,(R (R Z5568 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u113 Z2633 113),(R Z6400 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3690,(R (R Z7275 u104 104) u116 116),(R u65 Z233 65)⟩,⟨(R u20 Z983 20),Z4876,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2105,Z5847,Z2105,Z2105⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6632 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R Z7530 u88 88),(R u65 Z450 65)⟩,⟨(R u20 Z1199 20),(R Z5077 u86 86),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u108 Z2275 108),Z6032,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3107 108),(R Z6798 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4268 u86 86),(R Z7797 u104 104),(R u15 Z619 15)⟩,⟨(R u94 Z1481 94),(R Z5390 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2399 u102 102),Z6195,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3254 127),(R Z6979 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R Z7171 u116 116),(R u1 Z42 1)⟩,⟨(R u79 Z787 79),Z4664,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1931 38),(R (R Z5586 u26 26) u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2738 113),Z6492,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3735,(R Z7311 u88 88),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1071 u86 86),Z4899,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2141,Z5879,Z2141,Z2141⟩,⟨(R u113 Z2956 113),Z6672,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z498,Z4000,(R (R Z7561 u88 88) u116 116),Z498⟩,⟨(R Z1286 u90 90),Z5147,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2319,(R Z6075 u104 104),Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z6878 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z678,Z4324,(R Z7828 u104 104),Z678⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5409 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2479 u44 44),(R Z6222 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3270 63),Z7014,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z7200,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4747,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1950 38),Z5738,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6563,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3773,(R Z7401 u88 88),(R u79 Z343 79)⟩,⟨(R Z1102 u30 30),(R Z4947 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2167,Z5968,Z2167,Z2167⟩,⟨Z3005,Z6714,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z551 79),Z4064,Z7663,(R u79 Z551 79)⟩,⟨Z1389,(R Z5316 u86 86),Z1389,Z1389⟩,⟨(R u38 Z2350 38),Z6106,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u94 Z3210 94),Z6907,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4408 u26 26) u90 90),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5428 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6268 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7037,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3645,(R Z7231 u104 104),(R u20 Z158 20)⟩,⟨(R Z965 u84 84),Z4810,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z2032 38),Z5823,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2850 127),Z6599,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3849,(R (R Z7498 u88 88) u116 116),(R Z401 u104 104)⟩,⟨(R u20 Z1183 20),Z5008,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2189,(R Z6003 u104 104),Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6756,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z593,(R (R Z4136 u26 26) u90 90),(R Z7750 u104 104),Z593⟩,⟨Z1427,(R (R (R Z5338 u26 26) u86 86) u90 90),Z1427,Z1427⟩,⟨(R u38 Z2366 38),(R Z6159 u116 116),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3233 63),Z6944,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4464,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1784,(R (R Z5510 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u49 Z2550 49),(R Z6362 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,Z7080,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3488,Z7148,(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4628,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R (R Z5572 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u20 Z2656 20),Z6428,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z244,Z3699,Z7282,Z244⟩,⟨(R u20 Z987 20),Z4880,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2110,Z5854,Z2110,Z2110⟩,⟨Z2912,(R (R Z6643 u104 104) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z460,Z3884,(R Z7542 u88 88),Z460⟩,⟨Z1235,(R Z5085 u86 86),Z1235,Z1235⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6040,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u108 Z3116 108),(R (R Z6803 u88 88) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4284 u86 86),(R Z7802 u104 104),(R u15 Z634 15)⟩,⟨Z1499,(R Z5395 u86 86),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6202,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6994 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,Z7176,(R u65 Z62 65)⟩,⟨(R u79 Z791 79),Z4680,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1935 38),Z5634,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2745 113),Z6539,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3741,(R Z7319 u88 88),Z300⟩,⟨Z1077,(R Z4905 u86 86),Z1077,Z1077⟩,⟨Z2145,Z5918,Z2145,Z2145⟩,⟨Z2968,Z6694,Z2968,Z2968⟩⟩,⟨⟨(R Z508 u90 90),Z4020,(R (R Z7565 u88 88) u116 116),(R Z508 u90 90)⟩,⟨Z1363,Z5174,Z1363,Z1363⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z6886,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4348,(R Z7832 u104 104),(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5414 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),Z6228,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R (R Z7019 u104 104) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R Z7205 u88 88),(R u65 Z115 65)⟩,⟨(R u20 Z877 20),Z4761,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1990,Z5743,Z1990,Z1990⟩,⟨Z2806,Z6571,Z2806,Z2806⟩⟩,⟨⟨Z353,Z3820,(R (R Z7408 u88 88) u116 116),Z353⟩,⟨Z1153,(R Z4951 u86 86),Z1153,Z1153⟩,⟨Z2171,(R Z5976 u88 88),Z2171,Z2171⟩,⟨(R Z3014 u90 90),Z6723,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z562,Z4080,Z7677,Z562⟩,⟨Z1394,(R Z5323 u86 86),Z1394,Z1394⟩,⟨Z2354,Z6124,Z2354,Z2354⟩,⟨Z3214,(R Z6914 u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4414 u26 26) u90 90),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5458,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2537 113),Z6288,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z7043,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3661,Z7237,(R u100 Z182 100)⟩,⟨(R u20 Z971 20),(R (R Z4819 u26 26) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2039,Z5828,Z2039,Z2039⟩,⟨Z2860,Z6607,Z2860,Z2860⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3860,(R (R Z7505 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u20 Z1187 20),Z5032,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u108 Z2217 108),Z6008,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3063 127),Z6762,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4160,Z7755,(R u108 Z600 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5346 u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2377,Z6168,Z2377,Z2377⟩,⟨(R u63 Z3238 63),(R Z6949 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4492,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),(R (R Z5525 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2574 113),(R Z6370 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3432,(R Z7089 u88 88),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3439,Z7108,(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4528,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R (R Z5539 u26 26) u90 90),Z1808,Z1808⟩,⟨Z2594,(R Z6380 u88 88),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z206 1),Z3672,(R Z7254 u116 116),(R u1 Z206 1)⟩,⟨(R u20 Z976 20),(R (R Z4824 u26 26) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2050,Z5838,Z2050,Z2050⟩,⟨Z2878,(R Z6619 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R Z7511 u88 88),(R u65 Z434 65)⟩,⟨Z1192,Z5043,Z1192,Z1192⟩,⟨(R u108 Z2225 108),Z6022,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3092 u44 44),(R Z6776 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4180,Z7765,(R u108 Z607 108)⟩,⟨Z1447,(R Z5366 u86 86),Z1447,Z1447⟩,⟨Z2386,(R Z6179 u88 88),Z2386,Z2386⟩,⟨(R u63 Z3247 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3510,(R Z7156 u104 104),Z35⟩,⟨(R u15 Z764 15),Z4640,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1923,(R (R Z5577 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6460,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3715,(R Z7291 u116 116),(R u38 Z263 38)⟩,⟨(R u20 Z994 20),Z4890,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2122,Z5859,Z2122,Z2122⟩,⟨(R u113 Z2940 113),(R Z6652 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3976,(R (R Z7548 u88 88) u104 104),(R Z482 u26 26)⟩,⟨Z1273,(R (R Z5108 u26 26) u90 90),Z1273,Z1273⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6062,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3127 63),Z6825,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4298 u86 86),Z7814,(R u79 Z656 79)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5400 u86 86),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6208 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),Z7000,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3575,Z7186,(R u65 Z67 65)⟩,⟨Z811,Z4708,Z811,Z811⟩,⟨(R u38 Z1940 38),Z5694,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2769 38),Z6548,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3761,(R Z7374 u116 116),(R u15 Z320 15)⟩,⟨Z1086,(R Z4937 u86 86),Z1086,Z1086⟩,⟨Z2156,Z5956,Z2156,Z2156⟩,⟨(R Z2989 u26 26),(R Z6703 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z518 15),Z4036,(R Z7645 u104 104),(R u15 Z518 15)⟩,⟨Z1375,Z5181,Z1375,Z1375⟩,⟨Z2342,Z6095,Z2342,Z2342⟩,⟨Z3182,(R Z6898 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4372 u26 26) u90 90),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1629 u30 30),(R (R Z5419 u26 26) u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2525 113),(R Z6240 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3295 127),Z7026,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R Z7211 u88 88),(R u65 Z127 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4792 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2019,Z5750,Z2019,Z2019⟩,⟨(R u127 Z2834 127),Z6580,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z374,Z3829,(R Z7472 u104 104),Z374⟩,⟨Z1171,(R (R Z4973 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u108 Z2176 108),Z5991,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3025 63),(R Z6734 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z577,Z4106,Z7740,Z577⟩,⟨(R u20 Z1403 20),(R (R (R Z5329 u26 26) u86 86) u90 90),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u38 Z2359 38),Z6140,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u94 Z3219 94),Z6930,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z729 15),Z4428,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u38 Z1729 38),Z5483,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2542 49),Z6311,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z7051,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7129,(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z4540,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5563 u26 26) u90 90),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2598 49),(R (R Z6391 u88 88) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,Z7268,(R u65 Z226 65)⟩,⟨(R u20 Z980 20),Z4853,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2087,Z5842,Z2087,Z2087⟩,⟨Z2884,Z6627,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7527 u88 88),(R u65 Z446 65)⟩,⟨Z1196,Z5054,Z1196,Z1196⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6027,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3097 u44 44),(R Z6793 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4258 u26 26) u86 86) u90 90),(R Z7769 u104 104),(R u108 Z611 108)⟩,⟨(R u94 Z1478 94),(R Z5370 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2395 u102 102),Z6186,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3251 127),Z6974,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,Z7162,(R u1 Z39 1)⟩,⟨(R u15 Z768 15),Z4656,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1928 38),(R (R Z5582 u26 26) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2731 113),Z6472,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z284,Z3722,(R Z7307 u88 88),Z284⟩,⟨Z1048,Z4895,Z1048,Z1048⟩,⟨Z2134,Z5864,Z2134,Z2134⟩,⟨(R u113 Z2952 113),Z6667,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z486,Z3992,(R Z7553 u88 88),Z486⟩,⟨(R Z1282 u90 90),Z5142,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2312,Z6068,Z2312,Z2312⟩,⟨(R u63 Z3138 63),(R Z6860 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4314 u26 26) u90 90),(R Z7821 u104 104),(R u79 Z660 79)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5405 u86 86),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R Z2476 u44 44),Z6218,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3267 63),Z7010,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7192,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4720,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1944 38),Z5732,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2790,(R Z6559 u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R Z7395 u116 116),(R u79 Z335 79)⟩,⟨Z1095,(R Z4944 u86 86),Z1095,Z1095⟩,⟨(R u108 Z2164 108),Z5963,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2994,Z6711,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z543 79),Z4052,Z7650,(R u79 Z543 79)⟩,⟨Z1382,Z5189,Z1382,Z1382⟩,⟨Z2347,Z6102,Z2347,Z2347⟩,⟨(R Z3200 u30 30),Z6902,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4396 u26 26) u90 90),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1645 94),(R (R Z5425 u26 26) u90 90),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2529 113),Z6256,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),(R Z7034 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R Z7220 u104 104),Z141⟩,⟨Z960,(R (R Z4799 u26 26) u90 90),Z960,Z960⟩,⟨(R Z2027 u104 104),Z5818,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2846 127),Z6594,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z380,Z3842,Z7485,Z380⟩,⟨(R Z1179 u88 88),(R (R Z4977 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2180,Z5996,Z2180,Z2180⟩,⟨(R u127 Z3049 127),Z6749,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4120,(R Z7745 u116 116),(R Z589 u44 44)⟩,⟨Z1413,(R (R (R Z5335 u26 26) u86 86) u90 90),Z1413,Z1413⟩,⟨(R u38 Z2363 38),Z6155,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u94 Z3223 94),(R Z6939 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z733 15),Z4452,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u100 Z1753 100),Z5495,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2546 49),(R Z6352 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z7062,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z7136,(R u65 Z26 65)⟩,⟨(R u79 Z755 79),Z4552,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1873 38),(R (R Z5569 u26 26) u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2634 113),Z6411,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3691,(R Z7276 u104 104),(R u65 Z237 65)⟩,⟨(R u20 Z984 20),Z4877,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2107,Z5848,Z2107,Z2107⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6639 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R (R Z7536 u88 88) u116 116),(R u65 Z452 65)⟩,⟨(R u20 Z1200 20),(R Z5080 u86 86),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6034,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3109 108),(R (R Z6799 u88 88) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4270 u86 86),(R Z7799 u104 104),(R u15 Z620 15)⟩,⟨(R u94 Z1482 94),(R Z5391 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2400 u102 102),Z6196,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3255 127),Z6980,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,Z7172,(R u1 Z43 1)⟩,⟨(R u79 Z788 79),Z4672,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1932 38),Z5601,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2739 113),Z6535,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3737,(R (R Z7313 u88 88) u104 104),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),Z4900,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2142,Z5887,Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R Z6690 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z503,Z4004,(R Z7562 u88 88),Z503⟩,⟨Z1287,Z5166,Z1287,Z1287⟩,⟨Z2321,(R Z6076 u104 104),Z2321,Z2321⟩,⟨(R u127 Z3153 127),Z6879,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z684,Z4338,(R Z7829 u104 104),Z684⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5411 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u108 Z2492 108),(R Z6223 u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3271 63),Z7015,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7201,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4748,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z5739,Z1977,Z1977⟩,⟨(R (R Z2803 u86 86) u102 102),Z6564,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3774,(R Z7403 u88 88),(R u79 Z344 79)⟩,⟨Z1129,(R Z4948 u86 86),Z1129,Z1129⟩,⟨Z2168,Z5970,Z2168,Z2168⟩,⟨Z3008,Z6715,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4066 u26 26) u90 90),(R Z7669 u104 104),(R u79 Z555 79)⟩,⟨Z1390,(R Z5319 u86 86),Z1390,Z1390⟩,⟨Z2351,Z6108,Z2351,Z2351⟩,⟨Z3211,Z6909,Z3211,Z3211⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4410 u26 26) u90 90),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5429 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z6272,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z7038,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3647,Z7234,(R u100 Z174 100)⟩,⟨(R Z966 u84 84),(R (R Z4813 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z2033 38),Z5824,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2852 127),Z6600,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3854,(R Z7499 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1184,Z5009,Z1184,Z1184⟩,⟨Z2204,(R Z6004 u104 104),Z2204,Z2204⟩,⟨(R u127 Z3057 127),(R Z6757 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z594,Z4140,(R (R Z7751 u104 104) u116 116),Z594⟩,⟨Z1430,(R (R (R Z5339 u26 26) u86 86) u90 90),Z1430,Z1430⟩,⟨Z2367,Z6163,Z2367,Z2367⟩,⟨(R u63 Z3234 63),Z6945,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4468,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1786 u36 36),(R (R Z5514 u26 26) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2551 49),(R Z6363 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R Z7083 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3491,Z7151,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4632,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),(R (R Z5573 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u20 Z2665 20),(R Z6438 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z247,Z3701,(R Z7287 u116 116),Z247⟩,⟨(R u20 Z988 20),Z4881,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2112,Z5855,Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z470,Z3885,(R (R Z7543 u88 88) u116 116),Z470⟩,⟨Z1248,(R (R Z5088 u26 26) u90 90),Z1248,Z1248⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6046 u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R Z3119 u116 116),(R Z6804 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4288 u86 86),Z7804,(R u79 Z645 79)⟩,⟨(R u94 Z1529 94),(R Z5396 u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6203,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z6995,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3553,Z7178,(R u65 Z63 65)⟩,⟨(R u79 Z792 79),Z4684,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1936 38),Z5638,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2750,Z6540,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R Z7340 u116 116),(R u15 Z308 15)⟩,⟨Z1079,(R (R Z4907 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2146,Z5923,Z2146,Z2146⟩,⟨Z2971,Z6695,Z2971,Z2971⟩⟩,⟨⟨(R Z509 u90 90),Z4024,(R Z7566 u88 88),(R Z509 u90 90)⟩,⟨Z1364,Z5177,Z1364,Z1364⟩,⟨Z2330,Z6087,Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R Z6887 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4352,Z7838,(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5415 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z6230,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z7020 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R Z7206 u88 88),(R u65 Z116 65)⟩,⟨(R Z889 u26 26),Z4762,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2001,Z5744,Z2001,Z2001⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z365,Z3823,(R Z7409 u88 88),Z365⟩,⟨Z1154,(R (R Z4952 u26 26) u90 90),Z1154,Z1154⟩,⟨Z2172,Z5978,Z2172,Z2172⟩,⟨(R Z3015 u90 90),(R Z6724 u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z565,Z4092,(R Z7682 u116 116),Z565⟩,⟨(R u20 Z1399 20),(R Z5324 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2355,Z6131,Z2355,Z2355⟩,⟨Z3215,Z6915,Z3215,Z3215⟩⟩,⟨⟨Z719,(R (R Z4415 u26 26) u90 90),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5461,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),Z6292,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R Z7046 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3663,Z7249,(R u100 Z185 100)⟩,⟨(R u20 Z972 20),(R (R Z4820 u26 26) u90 90),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2040,Z5832,Z2040,Z2040⟩,⟨Z2866,Z6614,Z2866,Z2866⟩⟩,⟨⟨Z406,Z3861,(R Z7506 u88 88),Z406⟩,⟨(R u20 Z1188 20),Z5033,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u108 Z2218 108),Z6014,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3068,Z6763,Z3068,Z3068⟩⟩,⟨⟨(R u108 Z601 108),Z4164,Z7757,(R u108 Z601 108)⟩,⟨(R Z1443 u90 90),(R Z5348 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2378,Z6170,Z2378,Z2378⟩,⟨(R u63 Z3239 63),(R Z6951 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4496,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1796 100),(R (R Z5530 u26 26) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2575 113),(R Z6371 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3433,(R Z7091 u88 88),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z7110,(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4530,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R (R Z5540 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u49 Z2595 49),(R Z6387 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3675,Z7255,(R u1 Z213 1)⟩,⟨(R u20 Z977 20),(R (R Z4825 u26 26) u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2055 u36 36),Z5839,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2880,(R Z6620 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R Z7523 u88 88),(R u65 Z437 65)⟩,⟨(R u20 Z1193 20),Z5045,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2229,Z6023,Z2229,Z2229⟩,⟨Z3093,Z6777,Z3093,Z3093⟩⟩,⟨⟨Z608,Z4188,(R Z7766 u116 116),Z608⟩,⟨Z1465,(R Z5367 u86 86),Z1465,Z1465⟩,⟨Z2387,(R Z6180 u88 88),Z2387,Z2387⟩,⟨(R u127 Z3248 127),(R Z6957 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,(R Z7157 u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z4648,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1925 38),(R (R Z5578 u26 26) u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2707 49),(R Z6466 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3716,Z7292,(R u38 Z267 38)⟩,⟨Z1023,Z4891,Z1023,Z1023⟩,⟨Z2130,Z5860,Z2130,Z2130⟩,⟨(R u113 Z2943 113),Z6659,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3980,(R (R (R Z7549 u88 88) u104 104) u116 116),(R Z483 u26 26)⟩,⟨Z1274,(R (R Z5111 u26 26) u90 90),Z1274,Z1274⟩,⟨(R u108 Z2291 108),Z6063,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3128 63),(R Z6826 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4300 u86 86),Z7817,(R u79 Z657 79)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5401 u86 86),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6210,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z7005,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,Z7187,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4710,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1941 38),Z5726,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2771,Z6555,Z2771,Z2771⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R (R Z7380 u104 104) u116 116),(R u79 Z328 79)⟩,⟨Z1088,(R (R (R Z4938 u26 26) u86 86) u90 90),Z1088,Z1088⟩,⟨(R Z2157 u44 44),Z5959,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2990 u26 26),(R Z6704 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z519 15),Z4038,Z7646,(R u15 Z519 15)⟩,⟨Z1376,Z5183,Z1376,Z1376⟩,⟨Z2343,Z6096,Z2343,Z2343⟩,⟨Z3188,Z6899,Z3188,Z3188⟩⟩,⟨⟨Z706,(R (R Z4374 u26 26) u90 90),Z706,Z706⟩,⟨(R Z1630 u30 30),(R (R Z5420 u26 26) u90 90),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2526 113),Z6244,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3296 127),(R Z7031 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R (R Z7212 u88 88) u116 116),(R u65 Z128 65)⟩,⟨Z917,(R Z4795 u86 86),Z917,Z917⟩,⟨Z2022,Z5751,Z2022,Z2022⟩,⟨(R u127 Z2837 127),Z6587,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z377,Z3830,Z7475,Z377⟩,⟨Z1174,(R (R Z4974 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u108 Z2177 108),Z5992,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3030 63),Z6746,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z579,Z4108,(R Z7741 u104 104),Z579⟩,⟨Z1404,(R (R (R Z5332 u26 26) u86 86) u90 90),Z1404,Z1404⟩,⟨Z2360,(R Z6143 u104 104),Z2360,Z2360⟩,⟨Z3220,(R Z6932 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z730 15),Z4440,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1730 38),Z5484,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2543 49),(R Z6323 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,Z7052,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7131,(R u65 Z23 65)⟩,⟨(R u79 Z752 79),Z4542,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5564 u26 26) u90 90),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2610 49),(R Z6394 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3686,(R Z7269 u116 116),(R u65 Z227 65)⟩,⟨(R u20 Z981 20),Z4855,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2095,Z5843,Z2095,Z2095⟩,⟨(R (R Z2906 u104 104) u116 116),Z6628,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,(R (R Z7528 u88 88) u116 116),(R u65 Z447 65)⟩,⟨Z1197,(R Z5073 u86 86),Z1197,Z1197⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6028,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3100 108),(R Z6794 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z612,(R (R (R Z4260 u26 26) u86 86) u90 90),(R (R Z7779 u104 104) u116 116),Z612⟩,⟨(R u94 Z1479 94),(R Z5371 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2396 u102 102),Z6188,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3252 127),(R Z6975 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,Z7169,(R u1 Z40 1)⟩,⟨(R u79 Z785 79),Z4658,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1929 38),(R (R Z5584 u26 26) u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2732 113),(R Z6482 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3724,(R Z7308 u88 88),(R Z294 u86 86)⟩,⟨Z1063,Z4897,Z1063,Z1063⟩,⟨Z2135,Z5865,Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z6668,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z492,(R (R Z3994 u26 26) u90 90),(R Z7555 u88 88),Z492⟩,⟨(R Z1283 u90 90),Z5144,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2316,Z6071,Z2316,Z2316⟩,⟨(R u63 Z3140 63),(R Z6865 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,(R (R Z4316 u26 26) u90 90),(R Z7822 u104 104),Z669⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z5406 u86 86),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R Z2477 u44 44),Z6219,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3268 63),Z7012,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z7195 u104 104),Z88⟩,⟨(R u113 (R u65 Z847 65) 113),Z4724,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1945 38),Z5735,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2800 u102 102),(R Z6560 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3767,(R Z7398 u88 88),(R u79 Z340 79)⟩,⟨(R Z1098 u30 30),(R Z4945 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 Z2165 108),Z5964,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2997,Z6712,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z544 79),(R Z4058 u86 86),Z7651,(R u79 Z544 79)⟩,⟨Z1387,(R (R (R Z5313 u26 26) u86 86) u90 90),Z1387,Z1387⟩,⟨Z2348,Z6103,Z2348,Z2348⟩,⟨(R Z3201 u30 30),(R Z6903 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4400 u26 26) u90 90),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1657 u88 88),(R (R Z5426 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2530 113),Z6260,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),(R Z7035 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3642,Z7228,(R u20 Z149 20)⟩,⟨Z961,Z4802,Z961,Z961⟩,⟨(R Z2028 u104 104),Z5819,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2847 127),Z6595,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z390,Z3847,(R Z7486 u116 116),Z390⟩,⟨(R Z1180 u88 88),(R (R Z4978 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2182,Z5998,Z2182,Z2182⟩,⟨(R u127 Z3050 127),(R Z6750 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4126 u86 86),Z7746,(R Z590 u44 44)⟩,⟨(R u20 Z1414 20),(R (R (R Z5336 u26 26) u86 86) u90 90),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2364,Z6156,Z2364,Z2364⟩,⟨Z3224,Z6942,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z734 15),Z4456,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1763 u102 102),Z5496,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2548 49),(R Z6354 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3397,Z7067,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R Z7145 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z757 79),Z4621,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1891,(R (R Z5570 u26 26) u90 90),Z1891,Z1891⟩,⟨(R u113 Z2635 113),Z6416,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3696,(R Z7277 u104 104),(R u65 Z238 65)⟩,⟨(R u20 Z985 20),Z4878,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2108,Z5849,Z2108,Z2108⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6640 u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z455,Z3882,(R (R Z7539 u88 88) u104 104),Z455⟩,⟨(R u20 Z1201 20),(R Z5081 u86 86),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6035,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3110,(R Z6800 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),(R Z4272 u86 86),(R (R Z7800 u104 104) u116 116),(R u15 Z621 15)⟩,⟨(R u94 Z1483 94),(R Z5393 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2401,Z6199,Z2401,Z2401⟩,⟨(R u127 Z3256 127),Z6992,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3539,Z7173,(R u1 Z44 1)⟩,⟨(R u79 Z789 79),Z4676,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1933 38),Z5625,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2743 113),Z6536,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3738,(R (R Z7317 u88 88) u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),Z4901,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2143,Z5890,Z2143,Z2143⟩,⟨Z2961,(R Z6691 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R Z506 u90 90),Z4008,(R Z7563 u88 88),(R Z506 u90 90)⟩,⟨Z1341,Z5168,Z1341,Z1341⟩,⟨Z2326,Z6079,Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R Z6881 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,Z4340,(R (R Z7830 u104 104) u116 116),Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5412 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u108 Z2493 108),Z6226,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3272 63),(R Z7016 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R Z7202 u88 88),(R u1 Z101 1)⟩,⟨Z864,(R Z4752 u86 86),Z864,Z864⟩,⟨Z1978,Z5740,Z1978,Z1978⟩,⟨(R (R Z2804 u86 86) u102 102),Z6567,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,(R (R Z7404 u88 88) u104 104),(R u79 Z346 79)⟩,⟨Z1130,(R Z4949 u86 86),Z1130,Z1130⟩,⟨Z2169,(R Z5974 u88 88),Z2169,Z2169⟩,⟨Z3012,(R Z6717 u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4068 u26 26) u90 90),(R (R Z7670 u104 104) u116 116),(R u79 Z556 79)⟩,⟨Z1392,(R Z5320 u86 86),Z1392,Z1392⟩,⟨Z2352,(R Z6115 u88 88),Z2352,Z2352⟩,⟨(R u94 Z3212 94),(R Z6910 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z715,(R (R Z4412 u26 26) u90 90),Z715,Z715⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5430 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z6280,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7039 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3649,(R Z7235 u116 116),(R u100 Z176 100)⟩,⟨(R Z967 u84 84),(R (R Z4815 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z2034 38),Z5826,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2855,(R Z6603 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3858,(R Z7502 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1185,Z5011,Z1185,Z1185⟩,⟨(R Z2212 u44 44),Z6006,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3061 127),Z6760,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4144,(R Z7752 u104 104),(R u108 Z595 108)⟩,⟨Z1439,(R Z5341 u86 86),Z1439,Z1439⟩,⟨(R u38 Z2368 38),Z6164,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3235 63),(R Z6946 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4472,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1787 u36 36),(R (R Z5518 u26 26) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2572 113),(R Z6364 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R Z7085 u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3493,(R Z7152 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z761 15),Z4634,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u102 102),(R (R Z5574 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2668 u36 36),Z6444,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z255,Z3703,Z7288,Z255⟩,⟨(R u20 Z989 20),Z4883,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2115,Z5856,Z2115,Z2115⟩,⟨(R u49 Z2921 49),(R Z6647 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z472,(R (R Z3918 u26 26) u90 90),(R Z7544 u88 88),Z472⟩,⟨(R Z1257 u26 26),Z5094,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6048 u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3124,(R Z6805 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),(R Z4292 u86 86),Z7807,(R u79 Z646 79)⟩,⟨(R u94 Z1530 94),(R Z5397 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6204,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),Z6997,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3559,Z7180,(R u65 Z64 65)⟩,⟨(R u79 Z793 79),Z4692,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1937 38),Z5647,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2753,(R Z6543 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3758,Z7356,(R u15 Z309 15)⟩,⟨Z1080,Z4910,Z1080,Z1080⟩,⟨Z2153,(R Z5926 u104 104),Z2153,Z2153⟩,⟨Z2977,Z6696,Z2977,Z2977⟩⟩,⟨⟨(R Z510 u90 90),Z4028,(R (R Z7615 u104 104) u116 116),(R Z510 u90 90)⟩,⟨Z1366,Z5178,Z1366,Z1366⟩,⟨Z2331,Z6088,Z2331,Z2331⟩,⟨(R u127 Z3166 127),Z6891,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4356,Z7839,(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5416 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2516 49),Z6231,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3292 127),(R Z7021 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R Z7207 u88 88),(R u65 Z117 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4784 u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2002,Z5747,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z6574 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z366,Z3826,(R Z7410 u88 88),Z366⟩,⟨Z1155,(R (R Z4966 u26 26) u90 90),Z1155,Z1155⟩,⟨(R u108 Z2173 108),Z5982,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3016 u90 90),(R Z6728 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z567,Z4096,Z7683,Z567⟩,⟨Z1400,(R Z5326 u86 86),Z1400,Z1400⟩,⟨(R u38 Z2356 38),Z6132,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u94 Z3216 94),Z6916,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4416 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5462,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2539 113),(R Z6294 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3335,Z7047,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3665,(R Z7250 u104 104),(R Z188 u84 84)⟩,⟨(R u20 Z973 20),(R (R Z4821 u26 26) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z2044 38),Z5833,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2871,Z6615,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R Z7508 u88 88),(R u1 Z414 1)⟩,⟨(R u20 Z1189 20),Z5036,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u108 Z2219 108),Z6016,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3071,(R Z6765 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z604 108),Z4168,Z7758,(R u108 Z604 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5356 u86 86),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2380,Z6172,Z2380,Z2380⟩,⟨(R u63 Z3241 63),(R (R Z6952 u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4500,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1797 100),(R (R Z5535 u26 26) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2576 113),(R Z6372 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3434,(R (R Z7092 u88 88) u116 116),Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31161 ok31161)
