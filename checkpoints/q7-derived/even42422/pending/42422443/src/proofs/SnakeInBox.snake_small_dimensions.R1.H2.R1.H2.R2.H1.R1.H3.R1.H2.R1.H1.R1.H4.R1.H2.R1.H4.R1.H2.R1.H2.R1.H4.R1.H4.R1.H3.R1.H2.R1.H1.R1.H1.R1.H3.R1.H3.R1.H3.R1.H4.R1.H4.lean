import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s35706 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408207) (lf 1044926379995103270) (lf 90117)) (node (lf 133053390700723) (lf 1080949679992700956) (lf 9003056064037875679324) (lf 133053390700723)) (node (lf 14027440328) (lf 1117024657037197388) (lf 14027440328) (lf 14027440328)) (node (lf 140753663492304) (lf 801734195516096520) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13892706439) (lf 3187075) (lf 8117513246216660074546) (lf 13892706439)) (node (lf 9224227824150619963546) (lf 981880382318805038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1761367) (lf 122604942458892) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 1098992666072973320) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 6107144219) (lf 864791188510081078) (lf 7453376421863937851452) (lf 6107144219)) (node (lf 47834058006599) (lf 1080983764853276724) (lf 47834058006599) (lf 47834058006599)) (node (lf 121510666338460) (lf 122606955724842) (lf 121510666338460) (lf 121510666338460)) (node (lf 2056431) (lf 7453367388276404027404) (lf 2056431) (lf 2056431))) (node (node (lf 417827) (lf 1080980471888609364) (lf 909835982286176326) (lf 417827)) (node (lf 1053962173398212802) (lf 9150485886046581620800) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282196226605860044872) (lf 122609103208522) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227943) (lf 846758101054357524) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106662426919046) (lf 3178841) (lf 8560172049193664806954) (lf 106662426919046)) (node (lf 11363716799950966136852) (lf 819750793317351470) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 118211795902611) (lf 9298239993616737894484) (lf 118211795902611) (lf 118211795902611)) (node (lf 66528306159669) (lf 990889780730806280) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5570224147) (lf 878301993364799516) (lf 8117414170323392626744) (lf 5570224147)) (node (lf 12685107357) (lf 8855419035764380090414) (lf 12685107357) (lf 12685107357)) (node (lf 8120901719) (lf 1004410478975811604) (lf 8120901719) (lf 8120901719)) (node (lf 8255266875) (lf 7231790286609372577804) (lf 8255266875) (lf 8255266875))) (node (node (lf 51131384569877) (lf 963877535123947578) (lf 9002947960054632546364) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 9298023804341949300790) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876645) (lf 1044940128856637490) (lf 876645) (lf 876645)) (node (lf 1056889) (lf 909804096448970764) (lf 1056889) (lf 1056889))) (node (node (lf 1515687) (lf 6715398554930970476572) (lf 9003056051943247773766) (lf 1515687)) (node (lf 44535388872717) (lf 8043735284817523802176) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 1098993770618060882) (lf 7181262891) (lf 7181262891)) (node (lf 3375413) (lf 8117504222524730900500) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 9002839868166017318962) (lf 13356032135)) (node (lf 35737953558581) (lf 7896026214343152943150) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972369429) (lf 105015306240008) (lf 48933972369429) (lf 48933972369429)) (node (lf 136355885498580) (lf 945859281344233480) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 10182981046450943836164) (lf 864786790262095907) (lf 7674755362948341383224) (lf 10182981046450943836164)) (node (lf 1564847) (lf 102259682132020) (lf 1564847) (lf 1564847)) (node (lf 138003542139091) (lf 860285396503117862) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 747674511205515276) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506572181645) (lf 1116998268757737507) (lf 891820484265033796) (lf 121506572181645)) (node (lf 48933703852101) (lf 9298276005921082507318) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315726437) (lf 105015977639996) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 990868890010189836) (lf 3227907) (lf 3227907))) (node (node (lf 129204361715851) (lf 981870486713958428) (lf 9003056054142271029322) (lf 129204361715851)) (node (lf 12322920481182758551566) (lf 1117002666804346952) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 1099005865245966440) (lf 1957999) (lf 1957999)) (node (lf 3440955) (lf 7674611237864660615206) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13624500363) (lf 3309933) (lf 8117459203021131530290) (lf 13624500363)) (node (lf 2039993) (lf 7822284274044454305838) (lf 2039993) (lf 2039993)) (node (lf 102762089264516544363790356) (lf 1004384090159480844) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 936857579513495560) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 107215269134388) (lf 101162318233656) (lf 14429642899)) (node (lf 1630403) (lf 963880277192015924) (lf 1630403) (lf 1630403)) (node (lf 51133398294557) (lf 1044957720237375526) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606779068) (lf 828739303156154380) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1826977) (lf 116561319460940) (lf 9002947964452679057476) (lf 1826977)) (node (lf 128107132035269) (lf 1116994970222952506) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1044942878508122180) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 7305712375291212873748) (lf 3326221) (lf 3326221))) (node (node (lf 8781505959233624260750) (lf 7379562406379015110684) (lf 990907372917162066) (lf 8781505959233624260750)) (node (lf 5436465225) (lf 9298276015816687157320) (lf 5436465225) (lf 5436465225)) (node (lf 8855513644349823500462) (lf 1098955282677071880) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342661) (lf 9002857875967457067046) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 90119) (lf 3162451) (lf 801734198066298922) (lf 90119)) (node (lf 33538930286643) (lf 9150512887853136592924) (lf 33538930286643) (lf 33538930286643)) (node (lf 16107839688) (lf 8043744299713359953998) (lf 16107839688) (lf 16107839688)) (node (lf 7718199347) (lf 936842186350477320) (lf 7718199347) (lf 7718199347))) (node (node (lf 122889) (lf 3416479) (lf 1044932977064869938) (lf 122889)) (node (lf 35738222026781) (lf 8855364992568851546158) (lf 35738222026781) (lf 35738222026781)) (node (lf 65426781003847) (lf 105012756578316) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284712) (lf 1098993765584617480) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361547) (lf 954870335600754742) (lf 8560181066288524214332) (lf 10537361547)) (node (lf 98531217821735768226848834) (lf 1135039055815114804) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 138553297895580) (lf 105014769844266) (lf 138553297895580) (lf 138553297895580)) (node (lf 2023647) (lf 8117450174931155845132) (lf 2023647) (lf 2023647))) (node (node (lf 56628540137479) (lf 1080981571400237142) (lf 936857580050448454) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 963875879145537600) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145191) (lf 122609103372362) (lf 16175145191) (lf 16175145191)) (node (lf 3162411) (lf 7748515297854340235284) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 936842186887659562) (lf 1409392645)) (node (lf 93696104730989123407855654) (lf 95662612316206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410953375891) (lf 9298239994716249522262) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 882806686598234120) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013707411) (lf 927848736091652124) (lf 7305793459875714990136) (lf 12013707411)) (node (lf 16980123837) (lf 9298239972726016966702) (lf 16980123837) (lf 16980123837)) (node (lf 8120901705) (lf 1004418175557320724) (lf 8120901705) (lf 8120901705)) (node (lf 16980599003) (lf 7748299120674179547148) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020038606868) (lf 1135014320964337722) (lf 990895278289256508) (lf 10478164998020038606868)) (node (lf 8486466157489704943750) (lf 9150485880549023481910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 942187) (lf 1099000916571226162) (lf 942187) (lf 942187)) (node (lf 1056833) (lf 9002920912068589207564) (lf 1056833) (lf 1056833))) (node (node (lf 15570763942) (lf 783712102170083356) (lf 936859780415881290) (lf 15570763942)) (node (lf 59929625468997) (lf 8043744292016778559552) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 127556167467096) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 945837291514511380) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138699) (lf 3342691) (lf 846774592386596914) (lf 1138699)) (node (lf 11511308769138242404404) (lf 7084387489496965791790) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 46734814781461) (lf 122608700391432) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 103361341259784) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408787) (lf 107214061273134) (lf 9002920936257845018680) (lf 14295408787)) (node (lf 11806492703664705601592) (lf 1135009369000722484) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 120410684874907) (lf 882810541465698342) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 8560054939110678544396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117288054694580748428) (lf 1135012667535679552) (lf 7674755369545411149892) (lf 8117288054694580748428)) (node (lf 48933166948361) (lf 7822284280641524072506) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 1044957721713770556) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 8560280119092047478796) (lf 3326211) (lf 3326211))) (node (node (lf 12684976269) (lf 7084369465202851627036) (lf 8560235120479169036368) (lf 12684976269)) (node (lf 114912858300559) (lf 7896161336625625464904) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 747674506507681800) (lf 7449927759) (lf 7449927759)) (node (lf 3350935) (lf 9002812839971183280166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1946263557) (lf 3482023) (lf 7748542335944778924082) (lf 1946263557)) (node (lf 67623924949019) (lf 9150449847353957941294) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510330785941) (lf 1004396184787566604) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528440295481) (lf 108858899480584) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416376981) (lf 116561319460916) (lf 9003002001051137835064) (lf 12416376981)) (node (lf 46734412161093) (lf 116553870311476) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 1099000915765919782) (lf 8389369941) (lf 8389369941)) (node (lf 1056887) (lf 9002839847275296391180) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 119859854393420) (lf 945863681135755332) (lf 1826971)) (node (lf 127556839325892) (lf 8855401027962940342330) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040911015) (lf 1098986074036666436) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 8117369114535909539860) (lf 3293461) (lf 3293461))) (node (node (lf 925761) (lf 7896071240443822080028) (lf 8560280157574954451026) (lf 925761)) (node (lf 663631) (lf 1117005965339246668) (lf 663631) (lf 663631)) (node (lf 70926084186217) (lf 945837291111350280) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293511) (lf 882796793678037030) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3293523) (lf 828755795830571050) (lf 286739)) (node (lf 64324987412501) (lf 9298113862040845713436) (lf 64324987412501) (lf 64324987412501)) (node (lf 63228026216531) (lf 9298276019115222040654) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 1044928579017981960) (lf 16443662515) (lf 16443662515))) (node (node (lf 663565) (lf 3359103) (lf 9003056040948131495986) (lf 663565)) (node (lf 68723570860061) (lf 8043735274921919152174) (lf 68723570860061) (lf 68723570860061)) (node (lf 135804116164807) (lf 860278798225293332) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186360) (lf 134148203937800) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698111123) (lf 1135014320695902262) (lf 8117477222917199183932) (lf 14698111123)) (node (lf 118211393167559) (lf 7379562420672666271798) (lf 118211393167559) (lf 118211393167559)) (node (lf 6241853521) (lf 882810542271004722) (lf 6241853521) (lf 6241853521)) (node (lf 1827007) (lf 7453376395475658784780) (lf 1827007) (lf 1827007))) (node (node (lf 10847144912192639614982) (lf 1117012567442522202) (lf 945864779305205830) (lf 10847144912192639614982)) (node (lf 51132458688581) (lf 1135012667535753280) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712081641) (lf 990906280049344592) (lf 16712081641) (lf 16712081641)) (node (lf 3326251) (lf 9002893894868871446548) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 990885382684606506) (lf 2617319431)) (node (lf 135802102669491) (lf 981880382318608430) (lf 135802102669491) (lf 135802102669491)) (node (lf 8043744303020015894674) (lf 122604942254092) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434528969722038816768052) (lf 101160975794184) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013756563) (lf 1080971123422527516) (lf 882806687940509752) (lf 12013756563)) (node (lf 1564735) (lf 100060658843700) (lf 1564735) (lf 1564735)) (node (lf 67626206978123) (lf 1044940126843371540) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 666609717912698892) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186389) (lf 954868679756480547) (lf 8560280145480326545468) (lf 103914386186389)) (node (lf 57729259987013) (lf 1135007169977614390) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 122607895248952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 8560226075896518934540) (lf 17249018097) (lf 17249018097))) (node (node (lf 10994736881380117200906) (lf 9150368772665060474908) (lf 945866979670638666) (lf 10994736881380117200906)) (node (lf 100344827939109294114947140) (lf 8855419045659984740416) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662989) (lf 134153237332056) (lf 62129722662989) (lf 62129722662989)) (node (lf 3522871) (lf 81371108933652) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9597722763) (lf 3228009) (lf 7674728338052042227762) (lf 9597722763)) (node (lf 12953526455) (lf 7896044228741662457902) (lf 12953526455) (lf 12953526455)) (node (lf 64327403610181) (lf 122610311200776) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 936856480001851400) (lf 7986667575) (lf 7986667575))) (node (node (lf 3691175955) (lf 1080959575597277230) (lf 8560226100085774745656) (lf 3691175955)) (node (lf 1153027620231151776) (lf 954868679756480564) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9224371956933029609626) (lf 909832139229970470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 8560090967907697573900) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414157133615890572) (lf 954873085252239432) (lf 8560199085085080240196) (lf 8117414157133615890572)) (node (lf 57729796874249) (lf 9150449853951027707962) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1099000917242314812) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 9003056020057410568204) (lf 3260681) (lf 3260681))) (node (node (lf 3154468903) (lf 9297978754052024352796) (lf 114356457766992) (lf 3154468903)) (node (lf 8781650092566125297862) (lf 8043744296414825070664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 891789696731021320) (lf 16175194343) (lf 16175194343)) (node (lf 3506497) (lf 9002839861568947552294) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10470137994) (lf 3342709) (lf 9002920932959310135346) (lf 10470137994)) (node (lf 94905178124558541550665754) (lf 7896107279136445759534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 134705007206597) (lf 1004406080392364044) (lf 134705007206597) (lf 134705007206597)) (node (lf 66527500640313) (lf 990902974870536200) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101165808402580) (lf 131954482479156) (lf 7453367414664683094076) (lf 101165808402580)) (node (lf 97926090784102505085681668) (lf 136347495530548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389369885) (lf 1004406082405629994) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 7674692288364302270476) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 954876383787122766) (lf 107759388000324) (lf 1564815)) (node (lf 50033081294923) (lf 9298239979323086733370) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870068535266164902) (lf 122608834773062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 7231970434992514236436) (lf 3490077) (lf 3490077))) (node (node (lf 63225878470707) (lf 9298023790048298139676) (lf 1098993765584830546) (lf 63225878470707)) (node (lf 7583965261) (lf 1117009263874179148) (lf 7583965261) (lf 7583965261)) (node (lf 7584161873) (lf 846767993437601800) (lf 7584161873) (lf 7584161873)) (node (lf 3162443) (lf 8560199068592405823526) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 7674692304856976687146) (lf 1597575)) (node (lf 64325524299797) (lf 9298140883638609985564) (lf 64325524299797) (lf 64325524299797)) (node (lf 102158438002440724053245970) (lf 8855419056655101018196) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 909824986230177800) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 3506559) (lf 7453331383668640809016) (lf 1543675923)) (node (lf 68723570810909) (lf 8043744282121173909550) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108007568553853078) (lf 1004400583371014164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615723) (lf 127550597431304) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618171440365453450) (lf 900827140340645946) (lf 936852082492309564) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 7896071254737473241142) (lf 118210990497927) (lf 118210990497927)) (node (lf 193522637176920) (lf 105015306551346) (lf 193522637176920) (lf 193522637176920)) (node (lf 8658067569) (lf 8560181039900245147660) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282290311) (lf 1135039060579942512) (lf 108858899628102) (lf 12282290311)) (node (lf 51132458688525) (lf 8855365002464456196160) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925227) (lf 122609640079442) (lf 1925227) (lf 1925227)) (node (lf 3162419) (lf 909808494495481876) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 6936804531906789441586) (lf 11208351879)) (node (lf 9076653869361651925142) (lf 6863008546213539004462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 122604941836296) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 882808885621522440) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 95662008336430) (lf 9002893914660080746552) (lf 1220629)) (node (lf 516143) (lf 1080963973643681844) (lf 516143) (lf 516143)) (node (lf 12765696388745191374922) (lf 1098983322371915796) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 68727732084845) (lf 7674593209172499939340) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914654638229) (lf 963875879145463872) (lf 9003056046445689634876) (lf 103914654638229)) (node (lf 44535120453641) (lf 9150548930943806783542) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990891) (lf 882810542942093372) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 8117513225325939146764) (lf 3162371) (lf 3162371))) (node (node (lf 12550758539) (lf 864776894657495068) (lf 1098989367538155594) (lf 12550758539)) (node (lf 44535523139655) (lf 9298239982621621616704) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429734148749317144652) (lf 1098999268176199772) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3309881) (lf 9003001981259928535060) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11476787339) (lf 3178861) (lf 7453376416366379712562) (lf 11476787339)) (node (lf 16711622839) (lf 9297996778346138517550) (lf 16711622839) (lf 16711622839)) (node (lf 51132995510293) (lf 14966161416) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 1044942872669356040) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237127) (lf 107214597963828) (lf 8117513249515194957880) (lf 1237127)) (node (lf 581699) (lf 1116998268757737524) (lf 581699) (lf 581699)) (node (lf 6241869901) (lf 122606687289382) (lf 6241869901) (lf 6241869901)) (node (lf 139104664395965) (lf 7305739392490930634764) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319067) (lf 1117002671837872200) (lf 936856480538820676) (lf 1319067)) (node (lf 99135754527527676485861384) (lf 8855337977568157040698) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986798631) (lf 107758045659199) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 9002758786880050085908) (lf 3195149) (lf 3195149))) (node (node (lf 855780147877691534) (lf 7822257242551085383708) (lf 9003002014245277368400) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 8855419050058031251528) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 76971719622664) (lf 16040943791) (lf 16040943791)) (node (lf 3195205) (lf 7674692302657953431590) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5301985295) (lf 3424633) (lf 8560226096787239862322) (lf 5301985295)) (node (lf 103916399648923) (lf 9298059828740921819182) (lf 103916399648923) (lf 103916399648923)) (node (lf 1098999269653364932) (lf 909832137485139980) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 113643491687329514818043960) (lf 114355115524104) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 138546787147828) (lf 8117450201319434911804) (lf 1269787)) (node (lf 116561655931074) (lf 1080980466318344244) (lf 116561655931074) (lf 116561655931074)) (node (lf 121510733455517) (lf 1004413778987139114) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105583) (lf 8560136003903971360780) (lf 2105583) (lf 2105583))) (node (node (lf 12953329821) (lf 963886881576763476) (lf 9003002007648207601732) (lf 12953329821)) (node (lf 129207314800843) (lf 7822320312737077985344) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751488355205487820872) (lf 1099000917913403462) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 7748479269057321205780) (lf 3490079) (lf 3490079))) (node (node (lf 133603213631667) (lf 9298059818845317169180) (lf 127550597431384) (lf 133603213631667)) (node (lf 663625) (lf 1135024762163740748) (lf 663625) (lf 663625)) (node (lf 140753663541480) (lf 91265370996744) (lf 140753663541480) (lf 140753663541480)) (node (lf 3375437) (lf 8560226090190170095654) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 91266713583654) (lf 155653)) (node (lf 133053122240658) (lf 1116978477548535836) (lf 1098999263142969436) (lf 133053122240658)) (node (lf 131955422773448) (lf 1135039055815114828) (lf 131955422773448) (lf 131955422773448)) (node (lf 1990771) (lf 846770192460890120) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 3219847) (lf 8560235103986494619698) (lf 13892968591)) (node (lf 9224227823600260169882) (lf 1080959575597350958) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 48934106587207) (lf 1004423672578670604) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283625) (lf 115454627168264) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107127827) (lf 878307492667850806) (lf 7674737350748855124028) (lf 6107127827)) (node (lf 43435608825863) (lf 1117012562409111604) (lf 43435608825863) (lf 43435608825863)) (node (lf 1135028616763703452) (lf 1004423674591936554) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056415) (lf 7674728317161321299980) (lf 2056415) (lf 2056415))) (node (node (lf 1368103) (lf 1117009268907638868) (lf 8560199086184591867974) (lf 1368103)) (node (lf 981897982089117834) (lf 9298059838636526469184) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13282196226605860028488) (lf 1004423676739420234) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3260711) (lf 9002857866071852417044) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3211609) (lf 882798992701292586) (lf 872488965)) (node (lf 1499191) (lf 837765192095268910) (lf 1499191) (lf 1499191)) (node (lf 133605361361107) (lf 9298276022413756923988) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 1044932977064558600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 878307490923020316) (lf 8560136028093227171896) (lf 5570453523)) (node (lf 16980091067) (lf 9150566940944269787182) (lf 16980091067) (lf 16980091067)) (node (lf 66526426882121) (lf 1004411578487455764) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255135803) (lf 7305577262904345001996) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 981891933633462330) (lf 8117513251714218213436) (lf 51131384569869)) (node (lf 7896134315035445444742) (lf 900819986133090358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 876647) (lf 1044957721042681906) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 8117477196528920117260) (lf 8658034753) (lf 8658034753))) (node (node (lf 1908903) (lf 6862972507520915324956) (lf 936859779073704010) (lf 1908903)) (node (lf 59929625501773) (lf 8855392024062220468288) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 8560226080294565445652) (lf 3424565) (lf 3424565)))) (node (node (node (lf 891803995751956615) (lf 3228003) (lf 7231970451485188653106) (lf 891803995751956615)) (node (lf 66524279136309) (lf 8855256906177794457646) (lf 66524279136309) (lf 66524279136309)) (node (lf 51132995625029) (lf 105015977410568) (lf 51132995625029) (lf 51132995625029)) (node (lf 138554908754132) (lf 103359999082504) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 10182981059645083369476) (lf 864786790463569966) (lf 909828285704781880) (lf 10182981059645083369476)) (node (lf 1581121) (lf 954865381221548084) (lf 1581121) (lf 1581121)) (node (lf 121510733439131) (lf 860288695038050342) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 6789167508031340363788) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730837) (lf 1116998268757762112) (lf 8560181070686570725444) (lf 121508719730837)) (node (lf 57729796874309) (lf 7379562422871689527354) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 990896933999181884) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 1044912086343942156) (lf 3285391) (lf 3285391))) (node (node (lf 1053944579064422538) (lf 1080949679992504348) (lf 1098989367538319434) (lf 1053944579064422538)) (node (lf 12322920481182758518798) (lf 1135017065582264392) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211047) (lf 1099005867393450088) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 6936777503711955402790) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7453250302387237781643) (lf 3342701) (lf 8560181060790966075442) (lf 7453250302387237781643)) (node (lf 1531963) (lf 7896071250339426730030) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400518164) (lf 860278797688422412) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577650871) (lf 108857557303304) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 109964249595956) (lf 1098979471933505592) (lf 12282159239)) (node (lf 1663171) (lf 1080973869248479284) (lf 1663171) (lf 1663171)) (node (lf 68725718605901) (lf 105014501408806) (lf 68725718605901) (lf 68725718605901)) (node (lf 1139548161054572732) (lf 8117396131735627300876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269911) (lf 117653516156963) (lf 945863679793578052) (lf 1269911)) (node (lf 1044949476249747652) (lf 1135009369000869946) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257863) (lf 1044957722250641476) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 7674647256766074994708) (lf 3457297) (lf 3457297))) (node (node (lf 532527) (lf 864776895462899740) (lf 1044950569250914386) (lf 532527)) (node (lf 62127843434569) (lf 954876376337989708) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 846758097832804360) (lf 1974385) (lf 1974385)) (node (lf 3162439) (lf 7674728331454972461094) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3195219) (lf 9002812842170206535722) (lf 155655)) (node (lf 64325255864371) (lf 8043735265026314502172) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 9150548944137946316878) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 945849385739436040) (lf 16577896691) (lf 16577896691))) (node (node (lf 663567) (lf 3441021) (lf 1098976173398622258) (lf 663567)) (node (lf 68723839311931) (lf 9150512897748741242926) (lf 68723839311931) (lf 68723839311931)) (node (lf 47834326425623) (lf 122604942622732) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360888) (lf 120952453791752) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550643867) (lf 963877534855512118) (lf 7674755365147364638780) (lf 12550643867)) (node (lf 98530627489893313900199942) (lf 1135043453861691444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1827035) (lf 122606955888682) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 8560172032700990390284) (lf 2023615) (lf 2023615))) (node (node (lf 10846928735012479320070) (lf 1117010363385823267) (lf 8117504250012521594950) (lf 10846928735012479320070)) (node (lf 44535388921925) (lf 981890277923455040) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712016103) (lf 1099000918181838922) (lf 16712016103) (lf 16712016103)) (node (lf 3195179) (lf 882786896731209748) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 936842188229836842) (lf 4630618117)) (node (lf 93696104730989123407855638) (lf 927837185984856110) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 133605092909203) (lf 9298239996915272777818) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329169461) (lf 891813885987192840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 954870333855924252) (lf 7453367412465659838520) (lf 14161191059)) (node (lf 139101174472861) (lf 9298276001523035996206) (lf 139101174472861) (lf 139101174472861)) (node (lf 12691900403601495457864) (lf 105013293285396) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16980598971) (lf 666609716570521612) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164998020038606860) (lf 900827140743299136) (lf 1044938474623008828) (lf 10478164998020038606860)) (node (lf 1646665) (lf 963870381587398710) (lf 1646665) (lf 1646665)) (node (lf 876611) (lf 860290895269298232) (lf 876611) (lf 876611)) (node (lf 17249050873) (lf 7748569336651822268428) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400875) (lf 7822203199355556839452) (lf 9002947967751213940810) (lf 1400875)) (node (lf 51132458639373) (lf 8855401031261475225664) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 127558314950744) (lf 15772246187) (lf 15772246187)) (node (lf 3408183) (lf 8560235087493820203028) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2885787659) (lf 3457383) (lf 8117414167024857743410) (lf 2885787659)) (node (lf 1405189058262908980) (lf 7379535394676855488558) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 64327135158293) (lf 122609103093768) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 1098981670956531720) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295474325) (lf 954870335063883822) (lf 7748569360841078079544) (lf 14295474325)) (node (lf 869299194305118368) (lf 900825483422728244) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9224371956933029675210) (lf 1004410480183771174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 6789203536828359393292) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939732) (lf 1135014321366990912) (lf 7748542345840383574084) (lf 8117414157133615939732)) (node (lf 57729259970569) (lf 7896071256936496496698) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 105015977803836) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 990868891083964428) (lf 3350935) (lf 3350935))) (node (node (lf 1548429) (lf 819740899189112860) (lf 9002956978249003581520) (lf 1548429)) (node (lf 131405666967751) (lf 8855392028460266979400) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 828739301008310280) (lf 7449927727) (lf 7449927727)) (node (lf 3375425) (lf 6936804525309719674918) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5167620109) (lf 3178869) (lf 909824987169898546) (lf 5167620109)) (node (lf 67623924883483) (lf 9298023799943902789678) (lf 67623924883483) (lf 67623924883483)) (node (lf 134704470319301) (lf 1004400582834143244) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077785) (lf 936859778536783880) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416458901) (lf 117660831105076) (lf 1044936275868319800) (lf 12416458901)) (node (lf 42336097181701) (lf 117653516156980) (lf 42336097181701) (lf 42336097181701)) (node (lf 6241820701) (lf 860285396771553322) (lf 6241820701) (lf 6241820701)) (node (lf 1056879) (lf 7231970430594467725324) (lf 1056879) (lf 1056879))) (node (node (lf 1237135) (lf 131954482479180) (lf 9002956971651933814852) (lf 1237135)) (node (lf 127557309112518) (lf 9150566947541339553850) (lf 127557309112518) (lf 127557309112518)) (node (lf 16577781959) (lf 1099000917779185732) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 8560090972305744085012) (lf 3326229) (lf 3326229))) (node (node (lf 167133284139054) (lf 8043645193033766928412) (lf 9003002015344788996178) (lf 167133284139054)) (node (lf 7583965263) (lf 1135020364117164108) (lf 7583965263) (lf 7583965263)) (node (lf 62129722695761) (lf 990873288056143880) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342663) (lf 7674737338654227218470) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342675) (lf 8117396148228301717546) (lf 77978150488493595035746308)) (node (lf 33538930286613) (lf 8043744272225569259548) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033618214931) (lf 8043744303011894837332) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 846774590507466760) (lf 16577880275) (lf 16577880275))) (node (node (lf 663561) (lf 3383707) (lf 1098976173398786098) (lf 663561)) (node (lf 35738221977629) (lf 8855392014166615818286) (lf 35738221977629) (lf 35738221977629)) (node (lf 1108007568553951430) (lf 1004393986301149204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410180968632) (lf 1044956066809085960) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12550627467) (lf 864793387331960867) (lf 8560199080687033729084) (lf 12550627467)) (node (lf 127007486189767) (lf 864791189114060854) (lf 127007486189767) (lf 127007486189767)) (node (lf 8657805401) (lf 1004410480989077554) (lf 8657805401) (lf 8657805401)) (node (lf 9445859000902036996286) (lf 7674737324360576057356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282355879) (lf 1135026965952036954) (lf 8560235114981610897478) (lf 12282355879)) (node (lf 59928551710789) (lf 7822347334334842257472) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145161) (lf 1004423677142073424) (lf 16175145161) (lf 16175145161)) (node (lf 3359023) (lf 8560181044298291658772) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 93465736839210) (lf 4764803079)) (node (lf 135801968418983) (lf 1080959575597154350) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929188018558074372242) (lf 122608700391487) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676543674628493180980) (lf 990893079265738760) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 8117450199120411656248) (lf 14161240211)) (node (lf 532543) (lf 954863182198259764) (lf 532543) (lf 532543)) (node (lf 51133398212635) (lf 1044957719029415956) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 9002677717688710758412) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 954868679756505152) (lf 990895279363031100) (lf 121506572230805)) (node (lf 40136939708425) (lf 8855392018564662329398) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 105015709368376) (lf 1925351) (lf 1925351)) (node (lf 17249018049) (lf 936825695555420172) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550791339) (lf 9297942725255005323292) (lf 990902974870650954) (lf 12550791339)) (node (lf 100344237589254090412032012) (lf 9150566950839874437184) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 134155384815704) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178809) (lf 1098959680724205588) (lf 3178809) (lf 3178809)))) (node (node (node (lf 10403029131) (lf 3260777) (lf 882803389405626418) (lf 10403029131)) (node (lf 136902151184567) (lf 8043618181331607306286) (lf 136902151184567) (lf 136902151184567)) (node (lf 48933972254741) (lf 127556167467016) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130803) (lf 945863679390810120) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691175943) (lf 1080971124630487086) (lf 936849884811231288) (lf 3691175943)) (node (lf 1153027620231119008) (lf 963875879145439284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224371956382669815962) (lf 1004413778718703654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 9002812825677532119052) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221207) (lf 963880284506996808) (lf 909834884116725828) (lf 221207)) (node (lf 57730333745161) (lf 9298023806540972556346) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 1004411581708681284) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 1098955282677858316) (lf 3293449) (lf 3293449))) (node (node (lf 7449468967) (lf 7084387479601361141788) (lf 1098992666073038928) (lf 7449468967)) (node (lf 8191291231262545068174) (lf 8855401035659521736776) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 909804095508938760) (lf 16175194319) (lf 16175194319)) (node (lf 3522881) (lf 7231970444888118886438) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1171471) (lf 3252619) (lf 7748569357542543196210) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 8043681231726390607918) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510330671253) (lf 882810539720867852) (lf 121510330671253) (lf 121510330671253)) (node (lf 113643749955258445950943320) (lf 1044946171204288520) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12349259924) (lf 136347495333923) (lf 7674728343549600366652) (lf 12349259924)) (node (lf 97926681079912863791333380) (lf 138546787221556) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68725718556701) (lf 882810541734133802) (lf 68725718556701) (lf 68725718556701)) (node (lf 14093889000144529899582) (lf 7748479264659274694668) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1826959) (lf 963883583041880142) (lf 1098986069003272260) (lf 1826959)) (node (lf 50032947060747) (lf 9298276008120105762874) (lf 50032947060747) (lf 50032947060747)) (node (lf 1908841) (lf 1004423676470984774) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 7305757411287486660628) (lf 3522845) (lf 3522845))) (node (node (lf 92487031301390908245950482) (lf 7896107269240841109532) (lf 1044956066809086040) (lf 92487031301390908245950482)) (node (lf 663629) (lf 1135023662652096588) (lf 663629) (lf 663629)) (node (lf 111225898279995991999184976) (lf 891803990382395400) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3244363) (lf 7748569350945473429542) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 8117414162626811232298) (lf 1204363)) (node (lf 11363464596172608782356) (lf 9150666010240467468316) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 102158438020455122562727954) (lf 9150566961834990714964) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 936846584397053960) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 3539327) (lf 7674692312553558081592) (lf 1812111379)) (node (lf 11658900736126696767540) (lf 8855401021365870575662) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9076798001593970114710) (lf 860288693830090772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 1099005860212703240) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 107214866579514) (lf 8117504244514963456060) (lf 1286173)) (node (lf 127007083520135) (lf 8043645207327418089526) (lf 127007083520135) (lf 127007083520135)) (node (lf 193522637176912) (lf 122607492595762) (lf 193522637176912) (lf 193522637176912)) (node (lf 1056893) (lf 891789699281633292) (lf 1056893) (lf 1056893))) (node (node (lf 15503646887) (lf 1135043453861691459) (lf 1098987168514900038) (lf 15503646887)) (node (lf 59928551710733) (lf 9150512907644345892928) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 1004423677276291154) (lf 7315742795) (lf 7315742795)) (node (lf 3195187) (lf 8560199058696801173524) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 7305739413381651562546) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 7084369475098456277038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133264076883) (lf 122605478772744) (lf 51133264076883) (lf 51133264076883)) (node (lf 139104933028053) (lf 891816085010481160) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004465171) (lf 107214061076526) (lf 7674737348549831868472) (lf 29139004465171)) (node (lf 1581247) (lf 1135007169977434164) (lf 1581247) (lf 1581247)) (node (lf 12765696388745191374874) (lf 1099000914557960212) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68727329366109) (lf 747674509863337996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682645) (lf 963877535526600768) (lf 1098981670956924988) (lf 121506840682645)) (node (lf 57730333745223) (lf 9150566945342316298294) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 1004413780195098684) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8560235083095773691916) (lf 3187075) (lf 3187075))) (node (node (lf 15772115115) (lf 900805692213329948) (lf 8560280153176907939914) (lf 15772115115)) (node (lf 61028197556295) (lf 9298276011418640646208) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788193594314408012) (lf 1099000919389798492) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3326265) (lf 1044916484659019796) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13624270987) (lf 3195245) (lf 7674737345251296985138) (lf 13624270987)) (node (lf 1581241) (lf 7379562416274619760686) (lf 1581241) (lf 1581241)) (node (lf 64327672045589) (lf 134153237331976) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 107759387836424) (lf 16577880279) (lf 16577880279))) (node (node (lf 1499287) (lf 107214866432052) (lf 9002956965054864048184) (lf 1499287)) (node (lf 614467) (lf 1135012667535654964) (lf 614467) (lf 614467)) (node (lf 8389369947) (lf 990896932522786854) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975708) (lf 7453313345080875483148) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319063) (lf 1135017070347386952) (lf 8117504248913009967172) (lf 1319063)) (node (lf 114912455614661) (lf 9298059835337991585850) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 122608700555332) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 6936741465019331723284) (lf 3244301) (lf 3244301))) (node (node (lf 1071961176664260774) (lf 8855274910680699322396) (lf 1044949470007853136) (lf 1071961176664260774)) (node (lf 1712209) (lf 9150566955237920948296) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 990868890009567240) (lf 16040911055) (lf 16040911055)) (node (lf 3227973) (lf 846767995316830246) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11745222795) (lf 3449251) (lf 936846586276347954) (lf 11745222795)) (node (lf 7010609527555859234970) (lf 927837185985052718) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 990909030104334484) (lf 1004413776973873164) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445145505848) (lf 990906273405468680) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378259) (lf 138551552344116) (lf 8560172059089269456956) (lf 1946378259)) (node (lf 13423386818) (lf 1117009263874179124) (lf 13423386818) (lf 13423386818)) (node (lf 139103053766813) (lf 945860936517435434) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 846753703007846412) (lf 2105567) (lf 2105567))) (node (node (lf 1581217) (lf 981901280086278228) (lf 1044942872938086468) (lf 1581217)) (node (lf 120410416439435) (lf 7896107289032050409536) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196226605860044900) (lf 1004417079669555274) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 846758099712180244) (lf 3522847) (lf 3522847))) (node (node (lf 133602945163411) (lf 954848888547278876) (lf 1099005860212703320) (lf 133602945163411)) (node (lf 7583965257) (lf 1080983764853276748) (lf 7583965257) (lf 7583965257)) (node (lf 132507124957392) (lf 1044926379994693640) (lf 132507124957392) (lf 132507124957392)) (node (lf 3391821) (lf 936839989206581286) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 286725) (lf 3457359) (lf 1044926380263669798) (lf 286725)) (node (lf 133053390676114) (lf 1134992876326453276) (lf 1099005860212736104) (lf 133053390676114)) (node (lf 16107839694) (lf 1135043453861691468) (lf 16107839694) (lf 16107839694)) (node (lf 7852679251) (lf 882798990016725000) (lf 7852679251) (lf 7852679251))) (node (node (lf 927837190347636870) (lf 3375485) (lf 9002956961756329164850) (lf 927837190347636870)) (node (lf 1548349) (lf 1116988373153185838) (lf 1548349) (lf 1548349)) (node (lf 65426915254343) (lf 1044940126306500620) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303956283577) (lf 1044950569250865160) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107389979) (lf 900827140072210486) (lf 891816086218522684) (lf 6107389979)) (node (lf 56630687948871) (lf 1135026961187029044) (lf 56630687948871) (lf 56630687948871)) (node (lf 138553297944732) (lf 1044940128319766570) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 7748515293456293724172) (lf 2056383) (lf 2056383))) (node (node (lf 56628540203047) (lf 1135023667417153620) (lf 909835983628353606) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 927847081589702720) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905372803303) (lf 1044957722653294666) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309863) (lf 7453367392674450538516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 909820589123387434) (lf 1409359877)) (node (lf 31339772796967) (lf 864786790262145070) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410819158163) (lf 9150566962934502342742) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867061) (lf 1098976173398310920) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 900827138327379996) (lf 846777892263657528) (lf 10134659219)) (node (lf 139100906021021) (lf 9298140893534214635566) (lf 139100906021021) (lf 139100906021021)) (node (lf 5973385289) (lf 1004413777510744084) (lf 5973385289) (lf 5973385289)) (node (lf 16980599027) (lf 7453151215494289850380) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478020865789331144716) (lf 1080971125435793466) (lf 8560235109484052758588) (lf 10478020865789331144716)) (node (lf 8486430125394151096454) (lf 7822320307239519846454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942183) (lf 105015306715186) (lf 942183) (lf 942183)) (node (lf 1056881) (lf 8560199054298754662412) (lf 1056881) (lf 1056881))) (node (node (lf 15637880999) (lf 7084333436405832597532) (lf 8117504252211544850506) (lf 15637880999)) (node (lf 51132727140365) (lf 9150539929242110165056) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943787) (lf 120959097602136) (lf 16040943787) (lf 16040943787)) (node (lf 3506485) (lf 936830093601931284) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4899020805) (lf 3260771) (lf 7674692309255023198258) (lf 4899020805)) (node (lf 66524816023607) (lf 9150404811357684154414) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327672045651) (lf 107756703440904) (lf 64327672045651) (lf 64327672045651)) (node (lf 138555110105300) (lf 990895278289027080) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 83418980840616371454885892) (lf 878307492130979886) (lf 8117477220718175928376) (lf 83418980840616371454885892)) (node (lf 4362575929) (lf 1080966172666970164) (lf 4362575929) (lf 4362575929)) (node (lf 121510733373595) (lf 860290894061338662) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 7674611223571009454092) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730829) (lf 1116999922857476160) (lf 891820485607211076) (lf 121508719730829)) (node (lf 44535120437257) (lf 864793388137316410) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 1004423675799896124) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 76973062422540) (lf 3293443) (lf 3293443))) (node (node (lf 1548459) (lf 1116978477548339228) (lf 945870276863344720) (lf 1548459)) (node (lf 114912858300615) (lf 8855365006862502707272) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 134153237332076) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 7305712385186817523750) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155085) (lf 3285391) (lf 9002902918560800620594) (lf 1155085)) (node (lf 33539064487979) (lf 8043645202929371578414) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510330785989) (lf 1004393985764278284) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150697582724241866934) (lf 990900775847247880) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 13086851124) (lf 8560280143281303289912) (lf 14429642887)) (node (lf 1728707) (lf 1117002666804314164) (lf 1728707) (lf 1728707)) (node (lf 68725718605853) (lf 122606687453222) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609204125884) (lf 8560117989505461846028) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1269903) (lf 117653516156995) (lf 8117513256112264724548) (lf 1269903)) (node (lf 114362699792580) (lf 8855392020763685584954) (lf 114362699792580) (lf 114362699792580)) (node (lf 15638257831) (lf 107764958199876) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 7748434233061047418900) (lf 3178773) (lf 3178773))) (node (node (lf 7583834159) (lf 7600923335263932383260) (lf 115455969394770) (lf 7583834159)) (node (lf 5436465225) (lf 963883575726948428) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 882786895388639240) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211591) (lf 882796792335859750) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 286727) (lf 3227987) (lf 6936804527508742930474) (lf 286727)) (node (lf 33538661834773) (lf 8855392004271011168284) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033618231379) (lf 9150666037728258162766) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846332147) (lf 93464394285064) (lf 16846332147) (lf 16846332147))) (node (node (lf 106505) (lf 3506557) (lf 8560280139982768406578) (lf 106505)) (node (lf 33539064504349) (lf 9298086850338686091310) (lf 33539064504349) (lf 33539064504349)) (node (lf 12618104419557713788950) (lf 1098983321835044876) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153058410315284664) (lf 127550328864776) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698127515) (lf 1080971125167358006) (lf 7748542341442337062972) (lf 14698127515)) (node (lf 98531217785703672605851654) (lf 7084387493895012302902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1827031) (lf 1098983323848310826) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 882782500026875916) (lf 1958111) (lf 1958111))) (node (node (lf 10847144912193109418018) (lf 1117010368419266646) (lf 8560226107782356140102) (lf 10847144912193109418018)) (node (lf 59928820162635) (lf 1080969471202000960) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257865) (lf 114362027802704) (lf 15638257865) (lf 15638257865)) (node (lf 3244331) (lf 8560172037099036901396) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 9002947950159027896362) (lf 4630683653)) (node (lf 93696104730989123407757334) (lf 954858784151732270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 133605361344659) (lf 9298276025712291807322) (lf 133605361344659) (lf 133605361344659)) (node (lf 112434676557187077582389332) (lf 909828284765110280) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 7674728341350577111096) (lf 12013723795)) (node (lf 16980091037) (lf 864791188308672564) (lf 16980091037) (lf 16980091037)) (node (lf 1794139) (lf 122605479329812) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 8117234002149041668108) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164998020038557708) (lf 107215269232704) (lf 103361341489212) (lf 10478164998020038557708)) (node (lf 44535120453701) (lf 1080963973643862070) (lf 44535120453701) (lf 44535120453701)) (node (lf 942147) (lf 882810542673657912) (lf 942147) (lf 942147)) (node (lf 17249050865) (lf 936825694213242892) (lf 17249050865) (lf 17249050865))) (node (node (lf 10994736881380318601250) (lf 7895990175650529263644) (lf 945866978328461386) (lf 10994736881380318601250)) (node (lf 59928551661581) (lf 9150548936441364922432) (lf 59928551661581) (lf 59928551661581)) (node (lf 1126030764498567338) (lf 12818677848) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3424567) (lf 9002956945263654748180) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 8560136024794692288562) (lf 5033271307)) (node (lf 1405189058732695606) (lf 837765193303277614) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 51133264076869) (lf 12818513928) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798679) (lf 891820483057057800) (lf 7986798679) (lf 7986798679))) (node (node (lf 116558702747794) (lf 963877534318641198) (lf 936849883469054008) (lf 116558702747794)) (node (lf 1153027620231151800) (lf 105558217064500) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8191345281055680184474) (lf 891817740720455718) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 7674647252368028483596) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615939724) (lf 109964249628744) (lf 909834882774548548) (lf 8117414157133615939724)) (node (lf 57730333810761) (lf 8043645209526441345082) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 122608163848252) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 9003001976861882023948) (lf 3178761) (lf 3178761))) (node (node (lf 12617859212) (lf 8855256896282189807644) (lf 990906273405534288) (lf 12617859212)) (node (lf 114912858267791) (lf 9150539933640156676168) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 846753699786227720) (lf 7449731119) (lf 7449731119)) (node (lf 3408193) (lf 7674674288259443916838) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9887797112474035109892) (lf 3277173) (lf 8117477217419641045042) (lf 9887797112474035109892)) (node (lf 94902964506261946789871642) (lf 900815588086579246) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 117112149942421) (lf 860288693293219852) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528306077753) (lf 945866977925742600) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101165808402580) (lf 131948911951907) (lf 1098979471933669432) (lf 101165808402580)) (node (lf 55530236715013) (lf 119852807847988) (lf 55530236715013) (lf 55530236715013)) (node (lf 8389369933) (lf 1004403883382341674) (lf 8389369933) (lf 8389369933)) (node (lf 1007735) (lf 7305757406889440149516) (lf 1007735) (lf 1007735))) (node (node (lf 1564823) (lf 136352529055820) (lf 990899676335767620) (lf 1564823)) (node (lf 127557309112516) (lf 9298140900131284402234) (lf 127557309112516) (lf 127557309112516)) (node (lf 16577781927) (lf 1004413780866187334) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 9002812830075578630164) (lf 3375389) (lf 3375389))) (node (node (lf 1466419) (lf 8855301932278463594524) (lf 1044950569519480914) (lf 1466419)) (node (lf 5436448841) (lf 963886874261880908) (lf 5436448841) (lf 5436448841)) (node (lf 7584194665) (lf 1044916484389896200) (lf 7584194665) (lf 7584194665)) (node (lf 3424585) (lf 891803991590617126) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 9002839863767970807850) (lf 1138823)) (node (lf 64325524332597) (lf 9150548916650155622428) (lf 64325524332597) (lf 64325524332597)) (node (lf 102158438020456222141603906) (lf 8855401042256591503444) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 882803388063301640) (lf 16577880243) (lf 16577880243))) (node (node (lf 1225023080049508360) (lf 3408255) (lf 7231970454783723536440) (lf 1225023080049508360)) (node (lf 68723839311925) (lf 9150539919346505515054) (lf 68723839311925) (lf 68723839311925)) (node (lf 999917328870719638) (lf 860280997248581652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 120953527566344) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 864793387533336634) (lf 909830486070214716) (lf 14698111115)) (node (lf 113812943986823) (lf 7600923349557583544374) (lf 113812943986823) (lf 113812943986823)) (node (lf 1585337443753328720) (lf 1004413779524010034) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 2105473) (lf 891789697939456012) (lf 2105473) (lf 2105473))) (node (node (lf 11745419399) (lf 1117024657037197347) (lf 990900775847395398) (lf 11745419399)) (node (lf 42336231399437) (lf 7896134310629814681664) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016073) (lf 1044957723055947856) (lf 16712016073) (lf 16712016073)) (node (lf 3178801) (lf 9002902902068126203924) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764917767) (lf 3440993) (lf 8560280135584721895466) (lf 4764917767)) (node (lf 7010591510958326464662) (lf 1116988373152989230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929206032956583854226) (lf 127558314950719) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 101162317971464) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 8560172056890246201400) (lf 14161436819)) (node (lf 516155) (lf 963870381587218484) (lf 516155) (lf 516155)) (node (lf 67626072694859) (lf 105013293449236) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 6936723446222775697420) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 954870336271843392) (lf 9003002003250161090620) (lf 121506572230797)) (node (lf 48933703852103) (lf 9150539923744552026166) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 1098983324787834936) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 9002947933666353479692) (lf 17248952513) (lf 17248952513))) (node (node (lf 11745452171) (lf 819740897712701468) (lf 1044946171204403274) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 9298140903429819285568) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429645) (lf 1044957723861254236) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211577) (lf 8560280123490093989908) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11476770955) (lf 3309929) (lf 8560172053591711318066) (lf 11476770955)) (node (lf 1515703) (lf 8855274920576303972398) (lf 1515703) (lf 1515703)) (node (lf 64327403610133) (lf 127558314950664) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130791) (lf 107758045659144) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 1116999921649516590) (lf 9002947957855609290808) (lf 5838921751)) (node (lf 1597507) (lf 981890277923356724) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 936853736994242598) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 6936804511016068513804) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 188431) (lf 981894683016511560) (lf 9002920942854914785348) (lf 188431)) (node (lf 99135754527527676485877828) (lf 900822185156345914) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274535) (lf 1004413780731969604) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 6936723450620822208532) (lf 3326217) (lf 3326217))) (node (node (lf 91277957943849737030778894) (lf 7379535384781250838556) (lf 8560280156475442823248) (lf 91277957943849737030778894)) (node (lf 8781650092566125297806) (lf 9150548940839411433544) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 936825693675814920) (lf 16175194287) (lf 16175194287)) (node (lf 3547567) (lf 7305757421183091310630) (lf 3547567) (lf 3547567)))) (node (node (node (lf 385039) (lf 3375481) (lf 936846584934170674) (lf 385039)) (node (lf 94905178124557991190806554) (lf 8855337970971087274030) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705007206549) (lf 1004410478438940684) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950943288) (lf 111057922768904) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12349341846) (lf 136347495456820) (lf 7748515319844572790844) (lf 12349341846)) (node (lf 97926681115941660810297348) (lf 1080977167783411764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68725718491165) (lf 1004410480452206634) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105595) (lf 846753701665669132) (lf 2105595) (lf 2105595))) (node (node (lf 8191210140627507527822) (lf 1117005970372755534) (lf 8560280149878373056580) (lf 8191210140627507527822)) (node (lf 58829979639883) (lf 900825483691229248) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642343) (lf 1044957722384859206) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 7453331363877431509012) (lf 3359007) (lf 3359007))) (node (node (lf 92487031319405306755432466) (lf 8855337961075482624028) (lf 120953527566424) (lf 92487031319405306755432466)) (node (lf 7583965261) (lf 981902372551442508) (lf 7583965261) (lf 7583965261)) (node (lf 132507192074449) (lf 936839987327189000) (lf 132507192074449) (lf 132507192074449)) (node (lf 3260747) (lf 936839987864404006) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 7674728333653995716650) (lf 1597579)) (node (lf 11363716799950966136882) (lf 9298239962830412316700) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 120410953392339) (lf 9298140914424935563348) (lf 120410953392339) (lf 120410953392339)) (node (lf 9224480056519836713138) (lf 945853783786012680) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 7748479288848530505784) (lf 3422724115)) (node (lf 12953559227) (lf 9150548926545760272430) (lf 12953559227) (lf 12953559227)) (node (lf 5973401685) (lf 860290892853379092) (lf 5973401685) (lf 5973401685)) (node (lf 8389615675) (lf 134148204101640) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 927848738104918074) (lf 8560226102284798001212) (lf 33537050976269)) (node (lf 127008023109831) (lf 8855301946572114755638) (lf 127008023109831) (lf 127008023109831)) (node (lf 193522637144144) (lf 990896933328093234) (lf 193522637144144) (lf 193522637144144)) (node (lf 8658067521) (lf 7674755338759085572108) (lf 8658067521) (lf 8658067521))) (node (node (lf 15503515783) (lf 1135043458626453624) (lf 8560280150977884684358) (lf 15503515783)) (node (lf 51132727140421) (lf 9298086860234290741312) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742763) (lf 1044957723190165586) (lf 7315742763) (lf 7315742763)) (node (lf 3227955) (lf 909808495837659156) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 7674674294856513683506) (lf 11208417415)) (node (lf 9076653868811560468630) (lf 7379517380278345973806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972369477) (lf 105014500835336) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982863572) (lf 909830483788398600) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 29139004465157) (lf 878301994572759086) (lf 891813887195267128) (lf 29139004465157)) (node (lf 1564859) (lf 864793387331960884) (lf 1564859) (lf 1564859)) (node (lf 12765696388745191309338) (lf 860280998456541222) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 68727329366077) (lf 8117315066942334484492) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682637) (lf 981891934036115520) (lf 7453376426261984362564) (lf 121506840682637)) (node (lf 48933166964745) (lf 9150666024534118629430) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990851) (lf 1004417078730031164) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 945832894810177548) (lf 3195139) (lf 3195139))) (node (node (lf 15771984011) (lf 85767007666204) (lf 990902975944425546) (lf 15771984011)) (node (lf 43435743043599) (lf 927851479636213832) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788191944845590604) (lf 127556167499880) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359035) (lf 9003056024455457079316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476885643) (lf 3244397) (lf 7748524321546269409330) (lf 11476885643)) (node (lf 16711688377) (lf 864786791067549742) (lf 16711688377) (lf 16711688377)) (node (lf 64327135043605) (lf 134155384815624) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 1098986069003108360) (lf 16577880247) (lf 16577880247))) (node (node (lf 1761431) (lf 105557411659811) (lf 990893079266000952) (lf 1761431)) (node (lf 680003) (lf 109956263641140) (lf 680003) (lf 680003)) (node (lf 6241869853) (lf 1004423674323501094) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975676) (lf 7674674273965792755724) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319055) (lf 113262784528460) (lf 8560226106682844512324) (lf 1319055)) (node (lf 128106595147973) (lf 963872580610654266) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214782563847118569510) (lf 1004423676336767044) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260685) (lf 8560054943508725055508) (lf 3260685) (lf 3260685))) (node (node (lf 1071961176664260750) (lf 9150422815860589019164) (lf 9003056057440805912656) (lf 1071961176664260750)) (node (lf 5436465229) (lf 9150666034429723279432) (lf 5436465229) (lf 5436465229)) (node (lf 16040911023) (lf 1044912086343319560) (lf 16040911023) (lf 16040911023)) (node (lf 3260741) (lf 8117414160427787976742) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13892706443) (lf 3506553) (lf 9002947954557074407474) (lf 13892706443)) (node (lf 9224227824150620029098) (lf 954858784151928878) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1098995421161226388) (lf 1004418175020449804) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643749955257345633878072) (lf 1044949469739221000) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1946378251) (lf 878304194132918326) (lf 882808888305942588) (lf 1946378251)) (node (lf 14228693186) (lf 1135023662652096564) (lf 14228693186) (lf 14228693186)) (node (lf 139103053717661) (lf 1004418177033715754) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105535) (lf 9002857861673805905932) (lf 2105535) (lf 2105535))) (node (node (lf 319523) (lf 1080980466318344227) (lf 9003056050843736145988) (lf 319523)) (node (lf 129206509461643) (lf 8043681241621995257920) (lf 129206509461643) (lf 129206509461643)) (node (lf 13282160193960349040712) (lf 1004418179181199434) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162407) (lf 8117414150532183326740) (lf 3162407) (lf 3162407))) (node (node (lf 133603213598867) (lf 963856087936237596) (lf 134148204101720) (lf 133603213598867)) (node (lf 925777) (lf 1117012562409111628) (lf 925777) (lf 925777)) (node (lf 140753663541456) (lf 91266713174024) (lf 140753663541456) (lf 140753663541456)) (node (lf 3457357) (lf 9002947947960004640806) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 548869) (lf 3490127) (lf 7305712387385840779306) (lf 548869)) (node (lf 1089973376620322962) (lf 7896134290838605381660) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 131955422773448) (lf 7896161339924160348238) (lf 131955422773448) (lf 131955422773448)) (node (lf 7852679219) (lf 891806189405683720) (lf 7852679219) (lf 7852679219))) (node (node (lf 122893) (lf 3391869) (lf 990889780731117618) (lf 122893)) (node (lf 35738222026805) (lf 1135002771931103278) (lf 35738222026805) (lf 35738222026805)) (node (lf 48934106488855) (lf 1044957718492545036) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238713) (lf 115455969345544) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361555) (lf 107214598144054) (lf 8117459208518689669180) (lf 10537361555)) (node (lf 47834057990151) (lf 1117024657037197364) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135028616763703452) (lf 1044957720505810986) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 882782498684698636) (lf 2023663) (lf 2023663))) (node (node (lf 56628003266567) (lf 981902379597906006) (lf 7748569368537659473990) (lf 56628003266567)) (node (lf 1053962173196812426) (lf 954868679756578880) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789404873) (lf 111063493083210) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326247) (lf 7674728321559367811092) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3293529) (lf 8560199070791429079082) (lf 4630585349)) (node (lf 31339772796951) (lf 900815587817979950) (lf 31339772796951) (lf 31339772796951)) (node (lf 133605361377491) (lf 9150666042126304673878) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306044981) (lf 846777889042399240) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10403094675) (lf 107212853313564) (lf 9002857885863061717048) (lf 10403094675)) (node (lf 12953559197) (lf 9150666020136072118318) (lf 12953559197) (lf 12953559197)) (node (lf 8120901717) (lf 1004417076045676564) (lf 8120901717) (lf 8120901717)) (node (lf 16980599019) (lf 7674512144379207122956) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164980977407000588) (lf 1116999922454822970) (lf 9002956967253887303740) (lf 10478164980977407000588)) (node (lf 8486466154191170060422) (lf 8855337975369133785142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 843811) (lf 122607492759602) (lf 843811) (lf 843811)) (node (lf 8657969217) (lf 909804097791148044) (lf 8657969217) (lf 8657969217))) (node (node (lf 1908921) (lf 7379481341585722294300) (lf 8560226109981379395658) (lf 1908921)) (node (lf 59928820162573) (lf 9298113881832055013440) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250187) (lf 122610311200856) (lf 16846250187) (lf 16846250187)) (node (lf 3522869) (lf 9002947938064399990804) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1188989884648439812) (lf 3309923) (lf 7748479285549995622450) (lf 1188989884648439812)) (node (lf 66524816023605) (lf 9297978763947629002798) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327135158341) (lf 107764957872136) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 1044938474622779400) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 900827139535339566) (lf 909828287046959160) (lf 10537312403)) (node (lf 8657575997) (lf 1116994970222805044) (lf 8657575997) (lf 8657575997)) (node (lf 138003407855819) (lf 1004406082137194534) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 765688908372852748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6936696433977169445004) (lf 1135012667535654947) (lf 9002902928456405270596) (lf 6936696433977169445004)) (node (lf 57730333745221) (lf 7600923351756606799930) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852630117) (lf 1044940129527726140) (lf 7852630117) (lf 7852630117)) (node (lf 3318163) (lf 1098955282677694476) (lf 3318163) (lf 3318163))) (node (node (lf 1400973) (lf 1134992876326256668) (lf 8117513262709334491216) (lf 1400973)) (node (lf 131405666967755) (lf 9150512912042392404040) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 134155384815724) (lf 7584210991) (lf 7584210991)) (node (lf 3178813) (lf 7674647266661679644710) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1946263563) (lf 3457393) (lf 7674755359649806499890) (lf 1946263563)) (node (lf 67624059232283) (lf 8855301942174068244526) (lf 67624059232283) (lf 67624059232283)) (node (lf 134705007206611) (lf 860280996711710732) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 1044943972181000200) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 113262784528436) (lf 990893080339775544) (lf 14429905047)) (node (lf 1613893) (lf 1135017065582231604) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 1098983323579875366) (lf 6241820749) (lf 6241820749)) (node (lf 1056891) (lf 828739304498331660) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 117660831105100) (lf 8560235113882099269700) (lf 1564827)) (node (lf 1044949476249747652) (lf 9298113878533520130106) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 122608700719172) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 801722103438393364) (lf 3277077) (lf 3277077))) (node (node (lf 925743) (lf 7822284264148849655836) (lf 1098993765584666706) (lf 925743)) (node (lf 7583965263) (lf 1080977167783411788) (lf 7583965263) (lf 7583965263)) (node (lf 7584211053) (lf 891794094777597960) (lf 7584211053) (lf 7584211053)) (node (lf 3260743) (lf 8560172046994641551398) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 7674674290458467172394) (lf 155659)) (node (lf 64325524299827) (lf 9150539909450900865052) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026200147) (lf 9298239990318203011150) (lf 63228026200147) (lf 63228026200147)) (node (lf 16443662547) (lf 990885382684229640) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435924489) (lf 3539325) (lf 9003001997752602951730) (lf 5435924489)) (node (lf 68723570860085) (lf 7896161322331974303790) (lf 68723570860085) (lf 68723570860085)) (node (lf 12618104419557713690646) (lf 1099000914021089292) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1121531563521933496) (lf 7248478216) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627475) (lf 1116999922186387510) (lf 909830484728037436) (lf 12550627475)) (node (lf 98531217821732469624815622) (lf 8855274924974350483510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1827023) (lf 1099000916034355242) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 9002893890470824935436) (lf 1958079) (lf 1958079))) (node (node (lf 10847144907794593103878) (lf 1135024766928781398) (lf 9002947965552190685254) (lf 10847144907794593103878)) (node (lf 44535388921869) (lf 1116998268757835840) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803273) (lf 122609505861712) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309867) (lf 882786898073387028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1105927) (lf 3318163) (lf 8560235099588448108586) (lf 1105927)) (node (lf 93696104730988573316399126) (lf 963865983540690990) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8929206034056162730178) (lf 9298276037806919712880) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389300) (lf 936849882931986440) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161207443) (lf 981891931620196380) (lf 7748515317645549535288) (lf 14161207443)) (node (lf 1135012671898730652) (lf 900819985864507444) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51133398278219) (lf 1004423673115541524) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 8559955859918876213260) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 927848738507571264) (lf 1098981670956761148) (lf 86322065875085)) (node (lf 48933166964805) (lf 1116992771199696950) (lf 48933166964805) (lf 48933166964805)) (node (lf 942115) (lf 105015709204536) (lf 942115) (lf 942115)) (node (lf 17249050817) (lf 8117504218126684389388) (lf 17249050817) (lf 17249050817))) (node (node (lf 10994736874783047434250) (lf 8855220867485170778140) (lf 8560235117180634153034) (lf 10994736874783047434250)) (node (lf 59929625468941) (lf 9298122889031309770816) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930667) (lf 14966161496) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 1044916484390453268) (lf 3506487) (lf 3506487)))) (node (node (node (lf 5033517067) (lf 3211625) (lf 9002857882564526833714) (lf 5033517067)) (node (lf 1405189058732695604) (lf 7822257252446690033710) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 64327672078421) (lf 14965997576) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986798647) (lf 909834881834975240) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 1080959575597105187) (lf 8117504242315940200504) (lf 1237015)) (node (lf 9445602264933595545760) (lf 927847081589604404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9224371956933029675162) (lf 1004411579695415334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 801717705391882252) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414155484147122316) (lf 927851487487967304) (lf 8117477227315245695044) (lf 8117414155484147122316)) (node (lf 48933703852041) (lf 8855301948771138011194) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 1098983325056270396) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 1044912086612508684) (lf 3211529) (lf 3211529))) (node (node (lf 1433647) (lf 9150404801462079504412) (lf 1044949469739286608) (lf 1433647)) (node (lf 131405532684431) (lf 9298113886230101524552) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 882782497342062600) (lf 16175194347) (lf 16175194347)) (node (lf 3440961) (lf 828753596807315494) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10537246859) (lf 3309941) (lf 8560199075189475590194) (lf 10537246859)) (node (lf 94905178124558541550665770) (lf 7822320302841473335342) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134704470319253) (lf 1004403881369075724) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528305946681) (lf 111056580591624) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10738647188) (lf 131948912074804) (lf 7305793462074738245692) (lf 10738647188)) (node (lf 97926681115943860034904130) (lf 131948912148532) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241755165) (lf 860290894329774122) (lf 6241755165) (lf 6241755165)) (node (lf 1007727) (lf 7453331359479384997900) (lf 1007727) (lf 1007727))) (node (node (lf 1826967) (lf 138551552344140) (lf 1044942872669519940) (lf 1826967)) (node (lf 1663051) (lf 9150666026733141884986) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 108864469663814) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 7674674278363839266836) (lf 3391773) (lf 3391773))) (node (node (lf 32439284441139) (lf 9150449837458353291292) (lf 9003056058540317540434) (lf 32439284441139)) (node (lf 5436448841) (lf 981901273039798348) (lf 5436448841) (lf 5436448841)) (node (lf 7584194641) (lf 1098959680723648520) (lf 7584194641) (lf 7584194641)) (node (lf 3457353) (lf 7674755353052736733222) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 7231970447087142141994) (lf 1204359)) (node (lf 64325255864341) (lf 9150566931048665137180) (lf 64325255864341) (lf 64325255864341)) (node (lf 102157552558725185994768402) (lf 9150548947436481200212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 891810587452260360) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 3441023) (lf 7305757431078695960632) (lf 1204243)) (node (lf 68723839311901) (lf 9298113871936450363438) (lf 68723839311901) (lf 68723839311901)) (node (lf 1108007568553951382) (lf 1004396185324437524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615731) (lf 1098999263142838280) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698373275) (lf 878307492936286266) (lf 9002920938456868274236) (lf 14698373275)) (node (lf 127008023060679) (lf 7822284278442500816950) (lf 127008023060679) (lf 127008023060679)) (node (lf 193520221225040) (lf 1004418177570586674) (lf 193520221225040) (lf 193520221225040)) (node (lf 8658067577) (lf 8117459182130410602508) (lf 8658067577) (lf 8658067577))) (node (node (lf 15503581351) (lf 1117024662070427760) (lf 1044943972181147718) (lf 15503581351)) (node (lf 59929625469003) (lf 8043708263219759530048) (lf 59929625469003) (lf 59929625469003)) (node (lf 1117024664621465800) (lf 115461539430482) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3244337) (lf 7674755343157132083220) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 1044928579286925354) (lf 4765048839)) (node (lf 9076653869361651925158) (lf 1135002771930906670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929206034056095482002) (lf 105012755791880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 1098979471933243400) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7748434236364146507923) (lf 95661001654307) (lf 882806689282687032) (lf 7748434236364146507923)) (node (lf 516151) (lf 981884780365135924) (lf 516151) (lf 516151)) (node (lf 50033349713947) (lf 122605479493652) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 7305658327697637818380) (lf 2072701) (lf 2072701))) (node (node (lf 88521223348365) (lf 963875879145439267) (lf 1044938474891575356) (lf 88521223348365)) (node (lf 57729796874311) (lf 8855401025763917086774) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 1099000916973879352) (lf 1892547) (lf 1892547)) (node (lf 1157563659344281792) (lf 945832893468000268) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 15772016811) (lf 837755296490618908) (lf 111057922883658) (lf 15772016811)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 122610311331932) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277113) (lf 990873289130475540) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13624254603) (lf 3342697) (lf 9002893911361545863218) (lf 13624254603)) (node (lf 16711622839) (lf 9150422825756193669166) (lf 16711622839) (lf 16711622839)) (node (lf 64327672045637) (lf 12818677768) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 990899676335603720) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237139) (lf 1135014320159031342) (lf 945857082723811384) (lf 1237139)) (node (lf 565315) (lf 1080969471201902644) (lf 565315) (lf 565315)) (node (lf 6241869909) (lf 105014501244966) (lf 6241869909) (lf 6241869909)) (node (lf 141304224522429) (lf 7231952416195958210572) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1288063580033433614) (lf 1080973874818842696) (lf 7748569367438147846212) (lf 1288063580033433614)) (node (lf 99135754527527676485877768) (lf 7822320309438543102010) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 1004418178778546244) (lf 7449927719) (lf 7449927719)) (node (lf 3178765) (lf 8560036929110215540756) (lf 3178765) (lf 3178765))) (node (node (lf 131403384971431) (lf 837755297698627612) (lf 990906274479308880) (lf 131403384971431)) (node (lf 8781650092566125265038) (lf 9298122893429356281928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 945832893064773640) (lf 16040943823) (lf 16040943823)) (node (lf 3178821) (lf 7453331373773036159014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 647183) (lf 3408249) (lf 8117504239017405317170) (lf 647183)) (node (lf 103916399648939) (lf 9150485876150976970798) (lf 103916399648939) (lf 103916399648939)) (node (lf 134704470204565) (lf 1004411577950584844) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950812216) (lf 945870276460675080) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12349341844) (lf 136352529055796) (lf 882808886963765308) (lf 12349341844)) (node (lf 97926681115943859833552900) (lf 963886874261880884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139103053766869) (lf 1004411579963850794) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105591) (lf 8117414146134136815628) (lf 2105591) (lf 2105591))) (node (node (lf 1319069) (lf 1135020368882270286) (lf 990899677409542212) (lf 1319069)) (node (lf 99740291233316286277107722) (lf 7600959383852160712768) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642313) (lf 122608834936902) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440927) (lf 7674692292762348781588) (lf 3440927) (lf 3440927))) (node (node (lf 102816619585683) (lf 9150485866255372320796) (lf 1098999263142838360) (lf 102816619585683)) (node (lf 7583965257) (lf 1117010363385823308) (lf 7583965257) (lf 7583965257)) (node (lf 141303419314385) (lf 945847186716147720) (lf 141303419314385) (lf 141303419314385)) (node (lf 3293515) (lf 8117504232420335550502) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 882798991359115306) (lf 1597587)) (node (lf 11363716799950764785684) (lf 9298275991627431346204) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 133605092925651) (lf 9150666041026793046100) (lf 133605092925651) (lf 133605092925651)) (node (lf 2007157) (lf 97862440861704) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 107212853116956) (lf 846777890921480248) (lf 5570207763)) (node (lf 139101174472891) (lf 9298122879135705120814) (lf 139101174472891) (lf 139101174472891)) (node (lf 5973401673) (lf 1004406080929234964) (lf 5973401673) (lf 5973401673)) (node (lf 8255332411) (lf 6936642381429482881036) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237020685) (lf 954870335869190202) (lf 936852083834486844) (lf 51129237020685)) (node (lf 127007486173319) (lf 9150449851752004452406) (lf 127007486173319) (lf 127007486173319)) (node (lf 843877) (lf 1004423675128807474) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 7748542315054057996300) (lf 8658034801) (lf 8658034801))) (node (node (lf 1035927981531652230) (lf 783712100559470620) (lf 1044943972449714246) (lf 1035927981531652230)) (node (lf 59928820162629) (lf 7896161332227578953792) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255266891) (lf 122609640243282) (lf 8255266891) (lf 8255266891)) (node (lf 3309875) (lf 9002920916466635718676) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 828760193877082162) (lf 13355901063)) (node (lf 1515577) (lf 7822239238048180518958) (lf 1515577) (lf 1515577)) (node (lf 64327403610195) (lf 105014769303560) (lf 64327403610195) (lf 64327403610195)) (node (lf 138555110105330) (lf 936852081955274760) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 46732801187861) (lf 878304193596047406) (lf 8560181064089500958776) (lf 46732801187861)) (node (lf 1564855) (lf 900822184887795764) (lf 1564855) (lf 1564855)) (node (lf 121510733439179) (lf 1004396186532397094) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 8560036924712169029644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914386137229) (lf 1080971125838446656) (lf 7674737355146901635140) (lf 103914386137229)) (node (lf 57729259986953) (lf 9298239977124063477814) (lf 57729259986953) (lf 57729259986953)) (node (lf 133056612319426) (lf 945860937725395004) (lf 133056612319426) (lf 133056612319426)) (node (lf 3219847) (lf 9002956940865608237068) (lf 3219847) (lf 3219847))) (node (node (lf 102816082649227) (lf 954848888547082268) (lf 1044946171472969802) (lf 102816082649227)) (node (lf 12322785372643846045710) (lf 1080973869248512072) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 13429788193594314358860) (lf 127558314983528) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3391803) (lf 1098959680724369428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624369291) (lf 3260781) (lf 891810588660383794) (lf 13624369291)) (node (lf 16711688377) (lf 7600923345159537033262) (lf 16711688377) (lf 16711688377)) (node (lf 102762974726248130400632900) (lf 860268902083624972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 909835981346619400) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 105557613084724) (lf 1044936275599753272) (lf 12282159251)) (node (lf 1614019) (lf 954873077803057204) (lf 1614019) (lf 1614019)) (node (lf 51133398294605) (lf 1044940128051331110) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445872513900345000124) (lf 7748461250260765179916) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564833) (lf 116553870311459) (lf 936856481880997956) (lf 1564833)) (node (lf 128107132035271) (lf 1080966172667117626) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1044942872669356095) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 9002776801278559600660) (lf 3293453) (lf 3293453))) (node (node (lf 1071961176664227982) (lf 9297996768450533867548) (lf 1098992666073202768) (lf 1071961176664227982)) (node (lf 5436465229) (lf 9298239987019668127816) (lf 5436465229) (lf 5436465229)) (node (lf 16040714415) (lf 76973061799944) (lf 16040714415) (lf 16040714415)) (node (lf 3293509) (lf 846767996659007526) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11745222791) (lf 3539321) (lf 945853784188928050) (lf 11745222791)) (node (lf 9224227824150620029082) (lf 963865983540887598) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1098999269653250196) (lf 105012756414476) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775554793) (lf 114356457701384) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 864791188308672547) (lf 9002893916859104002108) (lf 3959660571)) (node (lf 1630279) (lf 1080981565829988404) (lf 1630279) (lf 1630279)) (node (lf 138553297944788) (lf 105014769680426) (lf 138553297944788) (lf 138553297944788)) (node (lf 2056439) (lf 7305793435686459179020) (lf 2056439) (lf 2056439))) (node (node (lf 352291) (lf 1080980466318344259) (lf 1098986069003436100) (lf 352291)) (node (lf 129207314768011) (lf 8855337980866691924032) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282196222757368004680) (lf 111063492919370) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211559) (lf 8560136008302017871892) (lf 3211559) (lf 3211559))) (node (node (lf 102266796662930) (lf 981870486714155036) (lf 1044956067077619804) (lf 102266796662930)) (node (lf 132505178595529) (lf 1135026961187029068) (lf 132505178595529) (lf 132505178595529)) (node (lf 1153054011731804368) (lf 1098969576328445960) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3359055) (lf 990883183661350950) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p35706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e267c5843f08aa11447c44f8b9f52112c2238f8a9f533ea422e9162a69303749a4536f81fe04a29b6c45d0896459a9b5c721094e13ac9ab9369907a04a43b9c7d50ee54d9e20684baa6cb1aac13e53638ba2173c29f5361857e036c11a535f89d64d7639092e126b719cc9acc83510f321ec43c535789d614629aacba3175610345d84f2987260eb479453539f2245cc220916aa6a31bdc37f86daa5cf0b5c01680c325ce0bd29a7c2e505be11f29a6c10900de051a9a5c72d0db94d26286865f062e12629a3c72d252e15b429f534586d20db41e2832884ff0af413f534382b24d060b180eca67f16740258531035e21243c8c7c90f214cf693e933b82ee058c0a55339815610d2217c50b0a1a10ba2b6c56d0ad21c4a99bc1b304f907ce0c081f2a66b079c534443385ca02ac21953338d5609fa94bc72d252d4cc639782cea65f0b94219532d8aa600cc995c57f2653011c42a8753905e1d4a993c0db04754c968a3915507724582140c2bd05014c8e15e86ab05014c86085814ca63f1c5c31286c683bf0b040ef531d857605e4165531b8a8a15fa98cc1db262f17742ec853ea62b120c25542f185ae0bc2989c17f009606c2988c36d06d20f2c194530ba61645bc19f9140a6170d2c1999196a6134c249858f0907263d2a985d30926160e44786530f8696151417a530d834208e40cf530b872e4c267938f2307523c02983ca7703c62e02982c0910126372a981c6ff0dea1a42980cbfb09b6300a97fc7190d8d4bf606e8496a5f70af4306861105054be61cc839522ed4bde01592eca5eb05640b180eea5e70af4306861104f94bc60bf804f03614bbe322860f08f54bb62a482f68f130eb42a4859d05ae05fc025802b03621e2417b47df905e1f7a975c15902c603d2974c82f0ed14b9e3f0876b8f921daa972c3a90756377a971c0bf02514b862538518a5bf1cbc37052dd85561cbc16852db8e3a0b2296cc72507fa146a96bc06f0dca00e401052d58a8e1af42de52d38d4a1cac38952d185c2143c2868328a59f115406152cd809e06ba3ccc1b5036e0e1a07bc8810f3103ce079815b01ed4b2e05a843684570adc11552c98e9e1f62963c02700463c0a962c02705e54b0e170803b01060ca20fdc02101be07ec11c52c1a2b20eb479652bf80ae0e0a95ec10d02120e0a3c9c8930f254aee28d8127257320cc95bc8890edd4ad60bd92b381ba03d2352c6a70d4a14fa955c5a30bc10b4e02b838484a70aec399825305a53c7678e915f2556452278ecf1d072a0e4c7994f1da3520eb478e4e6b9ca239fc1c98e6aa5630aec16952af8d5213ec37052ad820212f2955c39b07263c0a1eac50f01060f52954c057070d4a9e3568423099d4a96952915f07563cca952c3a9075e3c0a951cf2f23ae0eb48ad52a18fa220e641d8838a53f0aa436e529d81b605ec12880f4a5371a8c0828270a5330af435992978b9e1c4a94ac61b016a080a0a8c60b0a7e1954320414f829e05640a852838a624a0c2de52938ab600dc1875291821e00823a7c8830e9d4a3e2ea85fc8d270054038468f8d261bdc347528d8e5a1b6a945c14100e149c69388ee0a5131aec1d785bca50f1cec3eb52858b7214c4941c859110220fa940c59b0b7149fe2ce85b8a4fb05dc078527b85e649e62de92778fb62176439885ca4e71af43194789a4e61e2293ac66301ce08e23f8c7f124e722043eb5271811a38c2937c09f018549b630c86b5040949ae33180e7092d49a60ab85190eea224c418476790ca1d9a933c67f0d061c4a932c5d503bd497e35484ce8b7f0b8c92f45bb8b7e14842dd526381d6180607481748bf717ec37c8600a4c3166c1cb85bca4bf16ac0308384a4bb1acc13e5255800a000c92e40a5814e02940ba477da4aa1df2927d24f1e610f562ef83d483bb0b040ee520b8a1e177c1ec46e5825e04dc0378175014a482a371c6e30dea1b92905c071004204bc09b920aa4bb181c0f9525b8a1e0f523c3d23b02e91d2e3a58786a4b31e143f4c82f0fd1492e92587888fc722043f8473b8e761f8a92bc7e324ab220442647fd90d21ff2923c2df248d494e4408788a4a30014000859d035d203e06e81748f771d2c3dd47438e86203a427c57f0e7f1cfc427524f86c20d6c78c47e58e7e1f923fbc2df0fed49363a3878ea497220442c477f91061dfa924c2df06c20bea923c47705f9076616081d88fef0d6c17d47478e8e1fda922c77f11061e2a921c8810ef91e763ce878d90e61e32920c5550afd48fe41b876390d21d8a91ec0e101ca008206fc0e301be008291dc0d901ae0082168c2bb05a148e6354810d099d48de0548202a46b1bf437c81b503b948ce919843b089a42ba919d0b10886435a918c5f10bde43aa917c0a9245b1844101522b82ee48a606d80f4a44f489c86383ad2155489e1cd8395216d48961d690f0a4471bf437d8133027605d2910d221244640f410790d4a4470854104907ca443411484d820b2241487e00c8537033d48760ae81650299486e90d8efb075644ca90dc3ad07523bda90cc33106960d1c73152178dfa1bd40dc8280a42b1bf437a810b04fd484e469893f2423079c46248d383d2078c46948c9919224b2907c3fd07e60fe45df48c9919207944b5520d8072482e01e8174a413095406d80f2a40f481c7a283ab23e9481e1d683a91e81) (ReplayFast.packedGroup 6 0x2b64394828509aa050c28d883d0fa64e7c16453ed847e17542c985f9246a4fae91d80eca7d3050c07953e7854e193a9f2c81b091d4f8e583864f03d20a9c56c53e1819603ca9efc41d25f94e7e11f80f2a7171a8c1b884bc8c9f4be432782a3158e0aa456c89c5273e4e2a9eec1b70b594e2e39489c501fe0a1428d8833256e4e2a9edc0df04754f6603c83c2a7174e2c09553d78e6a4f029eac6b509a517fe2c985fea78305ec9e040fb81f604a29e5c4d309a21074284464fa7962c1c4e28b0b09e21c6c142864f15b20abc57883f300d6146c0f18833107a28d495b87d30baa04b443493c7017208fc9e9c15d02d603b29e8d3c509354f3e24f8301261f194406a848e8c9f13c438d828511ea23cc14e8ac7261e172e34e80ff056a13c438d883110661ef495b886d04e609c4094812b0d921b1c967804b0b3a181c04e806b0b72216492980f7107e06bc0f9864f0b9621129e5c9c516164f2c57853cd81b608e29e5c4f10e360a141f885b30a3620cc43686c90d3a2b1c14e93c2a74317149d053c98d5e043c0fe8282a78f06cc0ee53c5a52a0a0a9e1c1e915b14f0612d92b0a77f1b249dec773111d4eee08284bca77348ec07753b782ba05ac0775391a722146a9dac10d09a14ece2b78326a76305dc0658148a75f045c35a84d0a75b0c441eb870709314eae96c93a9a57204aa9d3c0b901dd4e96950851aa747036c07853a180ee0f029cfc4ef15e14e7609592b90a354e6e2e2830107854e6639c87d6a6cf040434d9366a72f17540ee53958bbe07729c9c0cb01dd4e46364938f90da20ca9c0c7df0ef11e463c8877aa6bf2114418535d8e9220c29a9c7450ef14d160ab8848a67f0c4424c53378d364ab2996c0c726e14c9e38d84f10a314c6603d81d8a61f146c97cc3f315e14bde2ea81daa5db1f1441e52e1816a186c10252db802e0332967c6c70a8e1b22966c2e326894b160bf933e83f70afc0fd527b85ae49ea952c4a726b94a8e15f9326a52f0b0498c5289867e4cb244dc4a726bd22667c49352912f009496748958e424b82449c5472511224695292a291130af49c0488787364be2441c3ad25ed2206013930e90f71a9c94b487385824cda434c2b325b520ee16b92ec905f0b5c962482d8b424b323eac7350bf91e661718798835b05fc0d641b182fe06c20d7c17f035d0c2616c8308861f0b64187422d856e08b20c8c17d032106360be818c831f05f40c7418b82fa062a117c2b7045d08a615b822884df0ad413741d5857207520fac18103e90b2615982c885e70b5c17942ef85ae0bba17bc2d705ed106616e841886170b64185430d85b20c3220ac2dd0829105e16e84168eef1f543bb47d38faa1f4a3e2c7d50f891ec63ea87b08f4f1f543d341579076055a3b8c83b0ee1201e41d88068f9320ec41640138f92004a3b0c7c90ec11d563e487548e8b20bc3a24827905e209a3afc82f0ebd204641788108abb21a42ae486790d2219a402c86910091fbe43487ee902f21ec40b47a390f61e8a40dc87b10351fb643d87ec90db2224443482b911220aa40ac88910291fee44487fa8f7f22243df4845912621123a4c8930e9120a644988289033224c40c47ff91261ffa3dec8930f791ea644987a890cb2194436482590ca20923dbc8650f6d1fce43987f28f2f21cc3cb475b90e61d6a411c88310451ed644187b4907f220441f473991021ce2404c88110111bce44d86f290972254379484991321bca423c8970de5211644886f28abb212c2ae4531908a14c2421c8430a6121064208530907f20fc298477b909214c23bcc8470a61055e3bc81568eef1dec0ab47758eee055a3a4c77502ad004e3a480128e8b1d1400947418e82004a39ec73d00251ce639c80128edf146c41988890ede03fc09488870d3a1b1c41888930f7a0844138538d88e60bf213ac2b504e909b615a826c84e30ad41384273856a09ca1bbc2db06ed106e16e841aa6cb0af49b2525f8a16497a998c2bb26614bf628692fca6670af4999533985ca4ce2978c5a125e14af617192bca57f0b8c95f52cb8c364b2a954c2e325514a6e15a929a85a70b8c169529385b24a4a953c50b254d49961609264a4bb0af492e523989f648e20edc2c103b5078616081e087b3143c1ec42fb85be0bea265c50b09950bf616f82fc85f30b7c17c438985c60e221c1c2e307050e06171838087a7143c1e943d18a1e0f421ebc50f07ad08de15f823684770afc11d423d857e08f2141c2bd050509f615e827c84f70af413d443785ca10da218c2e508610c9e17083268937143424d44998a1a126224bc50d092d08d615f823484730afc11c523580f648d2194c2e106510c96170832486430b84190432385c20c8a1c2c2e307090e1e1718386886b0b9421a44938a1a124a24ac50d09290b3615d82cc859f0aec16742cb85760b2a269c50b09a5133e28584ce899b142c26644d18a1613429b9c2e126e5485e12c9216885f0b9421752dd82f24b72935c50d24d549d615f9274a71701ac5785389815603323b4c82f0ed2030a9c3c5350c7d4e1606e80ee8f5b21ec3d653838baa17e29c0c1b304f54dfe0bb80eea6fb042c0a3537b8fbe21ba9bcc17b05a14dde974886ea6eb01041b45373808215bc194537180fe01ec01042f585ae0bd290bc2bf0cb2036c11c4fa98e5214627c5c113242d)) (q (ReplayFast.packedGroup 6 0x52762128504a93746dc7a2839522e1526627684ef09b22862a4bc41d0925481e903916ca92b13b427784e71421524e98485b3110e46f2a48c2bd021605d2a47c10b0501523637a85fc981b0ff4606548b8bbe020c1eb544781aa511aa44c7bf0f99509e1529426a90f1a8c9dd548587e60fe45e04c0d98020f74606548382164ccaa40c6110c8150ce08594328f33177c948808303be1e640ca8197064e0f62a3fc0d50ca2055ca3ec7af045551ee0648020a8f3107424b546da8da04440ff547780620642a24c5df289151b694a946d040151d6065814aa8e70fc4a015471a88204a2a37c69b176551b630c84cea8d71bfc9368238a5ff13a497f54698782519e4028836a8cb0a849904235846a1974102546383de4a6aa30c1ef04e1517e0468e4aa8bb1e9c41e545381aa514aa2dc0a903fd51660738498a5ff4bfc9c792d8a8af1464a2ad38f0d8d514e15a865103de08ac3d886f2a8a301dc03a8a8aa7231c6c9c8544fa71e146aa26d37103bd512e17282e30999512604181dea88f194411553e58c5602fc7dc4803a7ca200a5b5c69d0d362daaa22c6f70df25062a21d3bd025551063b887c2a77f03fc34e93bf02551dbe278876ea87f06d40ee533f81ba4cfaa1dc2b50f7a1d2413880cf286b07b411c47c98f921f0aa11c73f10814fb60c981db03b21c1c9f6540f87860f042a9940f06ed50660c981df27db05ac11d53ab883a49aa9cac29d28754be60d9929181064e52947c7610fc103ee05d80fa8e830ddc3f987409a7b1cfc3ec4b0b820e031c0a54b078d6606ec1404b03857a506257dd12f1ef6117487b464fa5f2193a578c11704fd2b96089929095b348ec07a4ac78a72190251ac1b9286923de415883291e704ac3b887d08dcb4bcc320464fa7562b64372864f11e607a40f18b07146a4a3c585942315ca2b1c14588f695cb17549fe85fc91ef2b64372928f16161c745788b030a3620f43e9864f223621a409e8141026a193c3728d3d15e201bc16088f7223e4fb457282fb21e60e4c174923b22162bec0ba84f901060e0aa11c6e503d22c1c0f18a35251e2c2c32788f728462b1c14594259de2023471f49c582ee051a479d3ab15b21b944e281e903c62c1c51a928f16165094032940309e223caa12c6e5251e5094585528f8e5a4a3aa12c64f052e2bc40358ef0a7574eac3279424a7574eac3279379160d4eae9d589c4a8731c049e353ab83ce28d4327943b158e03fc578806b09de50e49d5543ba7fa50eca1ec15d05a150e63278291287150ee9fe81b3059a06840ec5439a7fe2c2aa1bc8310a3950d60fb8020a86706cc99153ef81fe4fbaa18c10702120082a17c0dd09314fbe14893eea85b08149e6542b90562002a13c10b26454cb606580f091eb1bdc37f86e0911301b42de87878ec2218a372c8f50c9e23dca13941515b2078c51a82c10baa1b94585872d0bf216242c986a508024d2c370850f09fa501c38946e58c9e23d4a13941515b21ca40f18a3515e22c0c28d883d0fa620c43de88f7265a1e1c3728ac727f2057444446e591ea509c327941515b2078c51a872915e22c0c28d883d0fa620c43de932d0f0e175416088f70d3a0a2c6a2942b010649940ee86e5035605dc0a580f904e550ae32788f5284e505456c872903c628d45788b030a3620f43e9828b059208fc41887bd265a1e1c03788f70802164c0d481950042031c99e478780de193ca0a8ad911ee050409a813d0f0e2b1c9fc93fd010650a6200859327051e1e160872905160b249f684010a1e020c3c3532d8c9e505456c88f728462b1c99685930802068c0419264a8474fe40ae9422a65b0b04394869d05160b240e69383035606d437d827301f205dc91d932d02e9509e47a864f160e07a456c942584b64c72a10c6ab0dc12226085888927f250840a55423821622249fc8147284302a49b84b038c9e13b426c8b0b16061cb4957541f8cb61c4aa0ec371283717341e054198d5e09fca0bc6150e2550560bc94138e6a0b42a08c7d1107214729fcc10b27f1503e3a38778a81b00ac036540b8d660a02a04c17701e9501e3058640a80b06cc9e3816526454fd607f828902554de639a9378a787500c2e5c2910b9523d657889c509de01ac32788f72786178c9eb8ad90e52146c0f18a35058217544798b0b0e5a4e0c2c985890d4a10049a5850f01061c4c0ee860b036e14fa479c833256e193c47a88f3052e172c0958ac701f204040d98b030d6a0a029e1caf1138a2c1c20293c327ea2c2c32793fea7eb13bc96c88310f7a079c51a80830bbe4f1c563829127e9500e27894018e36146a9ffc72f26f14ff60d986f50df20a040b293c6a7f7497c94a9332a7f306cc9fbd3c70e020a029fac4f101fe4eac032864f039a06ac0f38a3503662b1c07f93ef8d3a09ca407c50d101d193e97c864ea7d721b43e653e78f9212ea9f1c5732705193e327817727de4fd49f147ef8fde20da9f1c64f27ce2b641568b0b27c6078c51a8729050a23dc57884ed0a3620f43e982c9047e4a3c91a93f7027e4faa9fbc5fb0b260bec44853f5a7de193c9f38ad9055a2c2c1508ac70d3a4f8c0f18a350e520a1447b8af109da146c418883d0f7a1f4c16485d5050a4cb493281dd032a06ac0da81c904e603e40a493f3818e0082996c08308024cb49f653f1a68605229f7c64f27ce) (q (ReplayFast.packedGroup 6 0x14e40d3952f18ae36f46848031110215540e887d72486063aaabc1d12aab0b145125553aaa6152c2a38d64aaa70af415f8d690a921d746e25551803601c2aa7c2f72a9b49dc2dc554b8c060802939c44b0c0a49ca6b4c1ed1ad1552615e82bf28b5551e0e881eaaa5f0af4160952eaa8b00c4023526fa4de365aaa1c59d112555062578376a4c301b42729260aa7f54fc013802318e554fe623802b186d54f62a9857caa77079c2dc55398c1e4cba964d2c905e91d663ac81a129e51e463f487788b4316843c892f0aa6f07a40f38a60aa6b19b432755338a7218faa98c033008d35a615e82bf1ad21d74688552f80aa070aa96c85d2a1d5496a9282f2aa570af416095298b5601840e155278bda15f2a92c7e10eaa011aa11d4230afd548e2ce883e818b4ba4062552183d2079c52e551f94fa078c5c3551da6ee225aa7ac2bd057e1d72944c7430fcd338e2a1857f10a62194276862c99bf150c335928899a301e40ab4cc58ade01040cf4cc38b1e1a22660c3c50b7d32f625f92a89923013c2d0837698c711c417e4207857a0afc05a861b040d30f6122878781864ddc31847598eb230f4631875900020af415f81c70396338c65e8cc50b3a1e1c648945b19820824a7a8265198633440d881a724a6337c42c95118a82543e2f685b898c705b40af8c632a0f069c07a4c638e1e1bf41608cdf2a1e338c2fc85ed2a0d30f663180231879543e38786fd05820aec51281e70bf22b5a3acc75929dd339ea838ad68f0f0af415f8219041a339c660875d8c2208023accce30f0e1d6467382bf057a516c66087050dfa0aec3ae8cc50dba083c35e8adb138e336e1448ac88ebb072c3ae8c628f0f1e1c6714ccd83c6288a3c3c2bf057a516c6608759199a32f408d8ce70b3a53d40e5814318c6336c02583af11261e1c03654f599ce1c1415e86fd198a1b7410786bd04ca2b22666cce70e0a1c3c37e82c10576071467186dd198a083c35e8adb146e0b140f28cc3161227460d385f88eb30afc15e945b19820b043ac8ce319a22744666811b2a2253d465e81c718c601b4024804d2a1d53d6662811b19c61c1415e86fd04ca3324631814119b61b843608b629993012c03649d199c633443ac843908ee33242a4883b0fae1f843ed925301ee1eec42e89d1039607146318cbd00961674a7a4ccd82da057c666826101e9333667182bd019a006c16086410a72070c65e859d0a6a191435b801719a2491c664854924f60cac666551b84c21a423aec08d18791d6667187590ec2218c3ae87b70eae03dc92989d119a3491c66483ad07520e4c6318cdb19a254360a08cd580ae01c24e8ccc5057e0af4a2d8cc10576274463181c7197a09942ce81ad0362003c0248cd52a1a336c3608b5303ca16eaa86c2bf057a516c66084750c86180ca864cd5857a0aec35b85bb03ca2d124e8ccc5057e0af4a2d8cc113a2336ca8b8cbd2a3a11d466a951aaa3b0af416085990b36070c0308cd0aa370afc15e945b19821914333826119860824127c2c5049d335635b8cd4aa331adc321551784ca54562ce9312aa1b0af416086450c86098429c8cc30386082465e826503e927460328705057a1bf40af8167057e135409186c1029a1b844e889df03de271a3acc76110c60af415d81cb038a318c6718cbd0b3a1d6415786b70db2336ca868cd58b7a16ec2a085490bde337c6648cd508ee335e1b082f88eb3338c0e58c630ec21f840a182ad19b654343ac8645087211dc41d8cc88eb31d6439f866729e6338c0d38c3d19be335c1a995138a8217b42c15511857a0b0408d8143027e336c631950d00da0124025804d197a543e66885ab038554361d592471991542e3078640aa130504066550783c628caa82c147023a540e4dc89b70516271aa80c5230af553fe19f855300660c3a98dc3310aa64c6aa7ec563064d53ee337864ea9f318240518418999b335c0b6870502ce1c2c1a0832f19aa33341938325092e0f1430780ab2672190c06684fb09a153de37e870b0d1953d615e82bb0b7a01b435b811b055d53ce0b6815f01e953c63079338a9df05b40af80eea9db1bf43858688a9d70a5443454e9856a1a7442254e7a9ce2b2c1458abea9cf0a3c14a8b42a9cb0a2c06a865103de090411588690f521f2aa71c535064a5386215849aa9bf1cc42c885f8a82f1864a0b54dd87f22c42a6dc64b03de090c11454d98d3a1b22a1fc02126e250faa6bc06b0255535631c9316a9a707740ef81b7032e14faa68c649094619caa0dc079283514c63a18530a99f10141b654cd8dee1c1c2fc54cb8e424aea40ec4db0d361c6ca01829928a9206603b94690a39201603b881d1032201441883c30dd652d2a64c17b0595531e1a3931aa98b00c4013804725920bc2a61c1170d6a133aa60c72b0c761a32a2bc71b28ad52fe07f869d04e152f61519322a9771c6c26d851aa97313641b883dd234952de15382d0a96b0fe428e54af8ca20354116425d84ba52baa59c4f102551f063d687c0a77f13d49df54b18f7e212a9c7d38f0d9552be39992b0a77f0a449df54ad906a20dc43c88670cf61bc42f954ab8f6220f2a54c10109ba4ea428c54a788ce134aa52d4a521d619bc90254a58cd619c487654a38c464a92a50c0e70935527e34d9390a37b192433b514fa612221c8a783ad237902be05980af02e9) (ReplayFast.packedGroup 6 0x36749bb8dc31b7e224c6c280a10e061bec384850b1b561a24ac384731b6a1b6c25786bb094230b2a8dc16f02c22864077537782de058492380ee9aeb26f426e8aec99c30e5417b4c5b8a1e143405084831aea4dcc670817d1126361416d87390062315250cc46d2add224e4498d9d14271434285850f07060e0400d8539086d224e285850f11264afc6434a118d6e18fa449d58501421c340b986fb02c205a4384850b00ca122c6598dbf142636d49bb88931422053415381dd0bf2286435d8dc32a36191250cca19081a2ed46158aa583ca2a9250ccba71842079454b4a11ab0a122c6598dbf142636d49bb889301421c0c37d81690a1628446a480cd01520a0cac54a118d82048c508840d1431224e68387030df605840b4850b0196224c6a482810d82048c62d89c704ca0a1c69189f128b6094416748938196167437d95891b86224c42c92532a2a098cac5d3c1055d562606584390df611dc6b193c10f12098c1575377891632cc6df8a131b6a0ebcac28d070b3a1c0c37d86b70dc21b6c156937708ee358c6d5802b0a924e6493d53778df61c24285850f019a006c1c485392a361902509c48b1966142c9bb81432b12140435b843908e6284c6b155898a1614129bbd58500ca0732444c6b71b7e046c9bb8888ab0b142c28780610b560e22ac1c6d90a05532e3088204891702e4ac34489891612241de83bb26894e661a48c54a6ef36fc9bb82fd1ac54ddeac283931b093656375851a986b21943164c098a1a142c2878321064614cc00a8388980f0eac17b4be581864ddc3194a138a16143c95f83810706321c2cc8533002a36fc9688d7505b21524ac292791105281e286850b17ea136c5fc49658e061bec0a192470db9258e0b7816101e90bc662a83491b5502860b78161014203bc286850f17ca142c60484d91b6a560c6d582f12ade301c6ce843f087a56246e142f18172142c287850d1812136437d8709019611d45038689020201aca658c0a8143143cac18d9508020cac61a86fb0a1a1c242858077142625945fa896318aa561c05c958b17da032c4fe84dd020236d423a847308d21a246b183691b3a2fdc9b9872119c2146c95d883100ce1d24050806905e200c49cc558b9b561bec28687090872129cab78bf71b3a1a2421e9589a48e358aac3c16f02c203ba509c16f02c203bcac38db509b2284aac3d38d1ac656146c283931b7d5616285850f257e321c1d68dbeab07143428783e907e62f92ac0d3590a29284e286850b09ce13bc60980cb142555fe22e84491b8610bc6ce557d855a1b82a58c6a32962518aabdc7290d36136c14a94eb27d61b1aabcc4a9065636ac627834b05f6356aabbc1d1031d55d6286850b0c06181463e9573815610daab7c50d0a1655ba217c60f085d55c60a38500aadf02ac218556d85ca4b2a62fcc5f0af955ae2a2850d0a1e4c6c63b937318ca15542bf9569869630e2ab3c71b0d95559635a81170501558e2cd954f8a92553aab0c17b04be4ac29d9c0412765557e26a84db099e27aa44ac4e90c462254aaed3590ced556e3988690aab3095411d55579a7a15f2aaac037031d550602683992a81554e1319514aa5f098c10255018ac60c92408c8090ec91e7e408879ea9eb1064005830ea8ef102c26a9476a9431aa42655477899612bc1cc8bee9b8b18b42d985789b8316ac1c34dbdaa0216da6d0c10d09a535a62a9833f00660c326a3c6ab0db934fe2aa94769a6b1dfc39e4d3380d60302695c0dd092934361d682f299f7017c030828099df198ca504cb586da0c82658c1b9022609ea3cbc7970f01327625f933899370e4c6444c958146182420d4c8d801e07d20d6c1d10359317e0f3818e90ff1f4c43f4c5b96da13744ef4c438582074451141858eb205f438286fd057e0b0430f86bd0dba28dc9418185157530f6432885e91f30d7c2cb40c5aaa6081c3ac817d057a0afc160954929ea32d40ff82010036180c29c81c3018a35a465c8c8d1b42343416b81cb089216746a781d111f234d40d38c5b1a66370247cc2c10576084caaa40c5857a0afc0ff82010a720b0400d81c30c06025c65a94f52a92554c3ac8c4318be03140e58c73187a319a062d54929ea32d415f82bd040214e416081ff0036070c6218c5f0c06025caa982070e0a1bf436e88f919e633ec0628cee91f3085c3ac859d11f21af469c8c3d83a211740168217057e0b0415d8a21187a289247cc75902fa0afc16082bb146e2b6c55d88f9030a091441f886b0c5d317e3ac87050dfa0b0462f8c9503961b7464e821518d9310e15e82bf03fe080429c82c10036070c65a94f52a921d64382870f0dfa310c62f8c9b192a072c0d386dd193a32c42fc86bd03a217b45544c43857a0afc0ff82010a720b0400d81c30c06025c65a94f52aa6081c3ac87050dfa310c6398cf303961b746958d3898db1af40e88a3698871d6438286fd0582117463681cb0dba310c69f8cfb1a57074410c86bd146d31b616b875902fa31b463381a70b3a30dc6998c849887117416b875902fa1c1437e86dd018a34ac67781a70b3a310c6a38d33910215549c040c588ba00b415e82bb04321af49398ac915b621bc14480c4996b53d46e295491aca32d4644845d1b7a34cc10b8759057a0afc16082bb040214e4a9781cb1a12555c6a54dbd85ae1d6415e82bf0402)))) (q (q (ReplayFast.packedGroup 6 0x35b21dcc5290a4653d21bac50d0a1e15542a98ccb26e6354a047c7470826023c6aa80a11ad6356c3358c330e121bec344850d0a16143c624802306a60dd466593731aa60da45e38bdb17aa0ef41dd8513096612c4243848526890dd66ad83531ad619ac2a185551125023e38484130df61a243a380a10a1e15140158a0f180e1f5c3ec873b0e7e20ec1ba866b07721554627895f011e10046c7495f81421514195895f06d90ee6050850d0a1e33649b9836917da36046278d690772363c287840086eb00ac2a28a0f180e1f6439f8a0906e92fb6286850f19b24dcc6b8483b81422fb42aa855310752fb60508db3068e00ac2a28a0f180e1f5c6c587d90e7e1cec38486fb0d120dd43388d3717da259429a8c0b182606846744c1389424a4a605d243014220ec6bc92d1005e317a5f6cdb30a1a142c23c8da317c712bc2508c12941f115c2268db2941300ac2a2850b0a4a15542a9883b1412115c23c8c0718361f7426d8c34941300ac286850f2ade10e460387dd10ca18b435d888999ca4dcc6bb483b8a1a143c67493731af10dd61d5802b0a8a0b5c286850b1076362c6d9844d180e1f5c3f18889141e0b94965956f1a52060441f8bfd0a1e0dd426e80cb1411283e28584791b4612bc60d49658a1a142cab948898a1a142c29486032a8255cc6d1483b8056151438186fb0a16115c60387dd10ca20ec23c8c1b09b613743168c23141e180c30386050dbe0a9462d8d169077115c2a2850d0a1602ac21b86030c5a1aeca638dae8e8f104c0508d831b76150c3a18747087220ec4448d5d072a0bdc3ec873f1b4e19aca63495f8a1e15f42f18404911302846dd85430df61c2450c8d9b0d12369c335888906a63142444c7430a1a143c44484831ae64dcc66e8c51112700c499548898a1a142c2878c2518160dc45fb483b804631423a3cd832ade366c6db839b1b76028437d87090d12369c21f866b17e11d0e286850f0aaa154c66e93731ae5104e05087430e8e491c41d88891aba0e5401580a10a8a10bc6cd804d05b61434285850f11262fb45f78be312be0bdc208841306ea1f5c39c883f005e0c1c6834893885e366c21e8da6911320ec38188890a8a2594449842f089a3662449c42f1126367a4b2c44328ed22261cc842f00ca1c0c0b081690a16355c257947709d213ac5ff89ff055a053241dc42f1afa360c6aa844307561c0c37d850b17de136c26e8bf32afa27ea3a3c42f00ca05840b4850b195e32940a48ca9095e1d1c505843b19591d1e6528caf085e32a438184eb28ed1d0e3a18caf194a1d1c65b47f58e7e15e23a3c04d073210e405085410b361d1c654846b194200ac17b87d70fc21f6c3f1876110ba22223a3c59b07320284aa087e310b2166ca88474388720194050817302d211dc237896500c6307441d859d0e86321c13193130f121e3c6ab8d551aba1d1caa047438b3a1504025817f08de11dc21c8d49075e1d0c6be8d551a2a182401582f70fae1f844048ce08e87224c6ab84af2a821fd43a18c951a25224e1d7802b05ee1f5c3f087db0fc61d8442e88929a93360c6ae88870056348e2f695629a0f15349688d7299c311bc6be82dd1b0210e405184190026120c0178d6d05c251ea659c26525e1321e3088c5b8152081262ac2632625307667a8cf91a061514015839519c21f5c3f087db0fc61d8442e88931a152596237847708721bec28687090a1620ec4b28d5b1aae35546ae84af110e166c5fa954109421fd45fe87430d22096464a922f1a252596050854105ae0eb444187db10ba25946c1859b2a1d259616b88830fb621743f087610fae1f8c1d6802b0142150444980a10e1a1c0c37d81c50dc234ec2fc86c10bda300a449c04d0b3622261bb804d24c120ee05086fb0a1a1c242858d891b6e36bc6cf8d67072a12bc2a2802b17ea0bdc25087d717fa20243488259192a48bc693480d8a16143c95f47f390f2211a3f8c73b1012106420b852506e20c22245c0370ab60c32178d3590cf502864498d851b7e166c4b28d63072602846da82f11b3a12bc22187f30916370c302841b001e000c1bb87f11075122e1788d9d014236d44498d85095e25946b184431b7e1fcc64a8d23091632cc444922e8fe70e4c2cd880d0e861fcc3ee8377000220ea444c16f02c2095407a448b92ca358c0508db505e2367422188931b0a12bc6df83930b3600b404f883b0fae1f843f1876b2a820ddc0608c87009e048468381c91a910bc60508db51b7e224c6c289651ac60e4c286850b05ca4b2c69182f1196600b422c809d10761f843b580c1023e048464381cb1a910bc60508db51b7e25946b18549112636141c9859b2ade11bc21c8dc31b561aec9cc927905dd02864498d850142013464380491112122c65980cb00e102860b7816101de224c6c28dbf0b3625946b1839305e21f5c3f18377111202842348d9d1b56104c62d802718a90bc644484391b7e25946b18549112636141c982f105dd22266df88931b0a25946b1839301421c0c37d850b09fe140408d8889190e05040a28cb30dba00b4abf842f10762fbc6ce87e108261dac06048898a16140427f8dbf12ca358c2a488931b0a166c026802b111125962859589183a13fc28089652b0d3076ac4951b1b3a4ddc6e18dbf1126361438186fb0a1636d436d8445095e1aec60e5589aa36) (ReplayFast.packedGroup 6 0x15fc6cc95850c0a14b46d9471191261c0c0b48d570c0a18246b58d1312be0a04643457f9ab6561468082d711261504ac2817f0b3a36642968db3088e220c3eb883f0aaa154c5f6452d80ca218a243c59d00960eb401587f4800b023c0509585111200146808cf50056340c1d785410a1a143c1a382f30fb21cfc388931b0aaa33dc9b98cbe88231aec31640059112023c05085412b0a05fc208852d0a4a180c4b28a11090e1d0c6ad8d57000a21342bf832b067630246a947438c062594292854100560eb43888d990c12346c6438da70886098c3c44711868e531c69e82f2890f36cc2438dba8823222404780a10a821c0c37d870908221b6c3448711108628243a1484385ae16740bf875b107e36ec6d387d708a2220a388c59d02fe15041ba8d5d1ad60ebc35d899b250510462ce817f0a821c444b284111aae0dd442782dd000a3024426832b0afd10462ce854100560eb450985550aa62fb41a3841105e51c462ce817f0a825614388870d02e605bc384850b0a1e14d429c860f0c220e2400a92d1109e284c2aa85531085284e16b859d02fe1504420875b0e7e531c6d3484f9aae0dd46ad8d5305ba210419d884e9087333c0ee930c8eb70eb401582d70b3a05fc421883f25061d6c3eb8cc909e6220a508c59d02fe150450882d7132a1d0c6cd84470c0a4e044414a118b3a05fc2a08d5706ea28446ae4889811e2222508c2dd075e1aec3029282940f16741d6802b0a8249ec17987e10ec213c46644889ab0a0284444866b1a02356c6d3899585ae115caa1927711052226ac280a1111234046ad8db300560eb44ca832b066230246b849958b3a199c2a0927b0aea1adc301863e9113199c05085412b0a26546818d5d1b76167401583ad068e49ec4448a10932b028433885412b0a0ebc2439579132a33d4676844d05de06843ec8cbf0e7e1554a934995aaf20ebc05086670a8205fc2ce888912ca190431f84390d6e16f442c88610fbe0bbc6ab837505ba0012444c1732b0a1c340ee871102de1c24285850f0a6a180c29c86110712005498692d1111200ac1a38574911315046a9837519960b640e892c48aeb16740bf854105ae0bcc3eb87db107e21742ba85b8890f0ebc2a08d6b1a1e00ac1a382f30b3a1046a9687da811f491c047808d18b9023e38492470df60bf4344870308e61b6cac280a1011e340c68083af0d7619ac602408fa48e0bf42398a1901421044335808f1b31104638492470df61a2438184730db6028438685f90a1e10142878c0d1b261aec2f68c2e811f181416e859d02fe150433584871b4e06841d786bb19b2155494140078002028465b8a131b3e001c2a284111acd001e0508001196e284c6cf95851a16001c1de80650a16143c1c085990822359c015808f0fae0bcc17a83ab088e36dc6e3886392be0732047c17f011d1046285850f070600541c0853325a235dc0508007077a1c0c37d82fd248e4e3421c8dc70db636dc6d786050cd6120c6718a06881f006c06643bd8a1a143c2aa85531111023e16e9253107e4c4c304860504c6349c6438dc6800f0cac6048d77067636ba002c59d24a620fca8a86090c0a098c6898c871ad500060479587077a028438686fb0bf200ac449886300024e346ab4001a71a15040158007000200142868d5506ea166c1cd85ed2a1e21643f1883f06ee1814208840f1ad611d460a4863a71a359a295cb4f03ce2922036c50b09fe141421c811b05ee4a3c03643bd877a023462c43bdab0e023c05083bd0a5610e423984751b162f8c6b5452b90c6023462543bd8e1a1bec2fc80a10a82023cac388930a5626546be83bd05ba18142f682fd1aaa0eb422382f712fa1f5c3ed883f10ba16742dd8cf90d7a071469d49958142218e2a0859b073626543b088632a1d26561cd804d0a1601b408d85008feb142c3f087db0ec22f1a295c0a1011e561c21c8473132a1504291852b0b3635546c085ed110619ac1a387f50fb12656047958708e610e40508541112626546be8d5505ba17b41d6954d11052656384861f0df6023cac3868908e610e438685f90142224c16d839b17c615046ab83751ab61814335950f0bda21644ca883e97c70e6c6914bc790ba01b42de811b0d6e140a507c5550062063a4afc1430a1611d4ac1489388d255ba3a3d28f05e506060c0883f0c12181c6548467197512ce2898471197632b4302866b2845104e1a58c3a811f01940b081690826023c6578ca5029212ca289c50d0a1e15542a98c9326e6328a259c3991976028437d8709195a1a24335883b0a2512c61a98c3a890b13744fb408f88261d1c047848509620e6450c86fb0e12142c34484b31126257c257843b1835257e6d1844f17e1224e28980cb1077137450145138a162ff2259c3990a1636642578bfc89631d1c209808f090a0e6450c80a1096212cc3358d99095e142c38186fb019627fc27886db17fd12ce6d98da3095e143428584a117e912c6286850b096236cc6d1843b17c512c605087030cd636642229476890f121c336866b1a61121e6d986711a6d12160508d8b090e12143358d80890f1bec3848688890b362c50c8d7d088a02846c08a191afa121424384b106a6312a258c50b17b62f3426e80cb13ed121e286850b06b635b42418c2509b22fda242cd810a2235ea1dec50d0a1e15542a98cd326e6)) (q (ReplayFast.packedGroup 6 0x14b62bf852d1ca20cdc72c457f8bca15d42bf85308bcb14b4726457f8aea0d4489f45318a6245722bac3450ae915e62aa818e8aeb0d2c199918c8a630d4419c91428a5b14b473e83311cc114b61a1832d1ccd14a6a0b82048a27137428c43b989420ee2288c51107520e4c8884511a1f20e5c878450f8b56018427d8386896f175c29f44b380ee0fac2e283c289631be438086da89131cac34444878e665582217c4d925b1104e080812a877b0fa4a5d43b98e4246f21bac60703e50b1e308863e831b1c84a5441738a6210620b7c1b32979058605480cc800305bc0b093a7000105a605c80008143490c3a6406d82fe074441640058eaa1faa000c06d014200140008173196e318c650870d0e061bec0b081690a16143c95f8ca50726072c0e38c9f05a217e414085ed171a2d7c1438aee82e701b428780010a1632ec95f8ca501421bec3848cad0d1219ac0e58cb719761c0c37d850b0a1e327c36e86bd182230b41b88c0480db001400081410a161404002806d0001023e0e586dc80db11d437d81410e06142c0e586dd0a090006002800101421bec3848c61191615040c68c7700da323caba81730d12320433585ed011d05ce0368c8f0142063463b889318fa1bec28687090d1232043358483087e305a036c18d18ee01b4645889318fa30c4050870d02e61bec28681610a16143c23a895f034231c416885f903be07342f693552b0a0b1c0f18c7b15122a6c55084b7096a12220c6cc8b112631f4050870d02e61bec28681610a16143c9b98c6507720634647895f05a217e40ef85ed26aa078c54d8a93081a2a820c6c50f0a1a4dcc63283b90a82224c63e82dd2aea0dd40c6886b077a18b43358c80877b142c35b86bd0a06050c63843b98aaa15044498c7d05ba10e4239847518ea320464795690cd655d40c687d7109a21ac6e282ee831b15540be8541077901b60508c8b0a82224c63e82dd02de1bec3848c6f00da08ec632817d0aaa06343458c8f0cda55d41dc847318ea55ac42683bd907e001c2cd8c692b0a31ea1dcc18d191e224c63e8375166a089463580a9019a193c0a1821518e10dd621f8c80831b224c63e850d0a1611d44af922f18e231ac1048225156e2ad42068ab283031cec949408f8aa6224c63e82dd0a1a10e42398c75190255a424185791316213439d8809077220fa036c50f0a1a4dcc63b8c8b0142154c2a0889318fa30e4019833f2a4e213439d830f09063202003c17f0a82548a002c00101421c0c37d850d02d2143c00280070d6e1b6c37081c5039652f46348c8b190e16742a085ed18d616dc42c885b24861cfc0368c6f011e31949b98c771872154c19f9526811f15540e88225031901b62a081cb0342319461c8c810aaa0d4ca934007800a0004050870d0e0605cc37d81690a16001c4b183750396071c2fc81dd050201b40478c87034206046db8ce51a9a342c69381d104ca136c529418182d21c0c14081730e1a07740c08d1f1a8a340c66e85ed04ca074452a418182e61c340ee850b0d82331c0c08cf086eb028438681730df6142c6418c8b0d8231c40e281a103ba31a42fc8c65030307442f684db1541023e6e38dbb0d823542036c06d0d761afc64581cb1a9901b66418db70d7a072c6a24007800a0004050870d0e061bec0b081690bf201b40038c831b6e072c0e385ed05a235141408bb916e20a1c584406d8e1a05cc37d81610a1630ac2f68c8b0396071c16881dd154a2ed2003c50d0a1601b42f68c8b077a072c0e3880d1a9a342c6c4800702fe0b6c17292cb143225946938d670c0609942a285a080db142c26c9300800f36242578d9e800b32bc65b800118c2028438687030df6142c28792bf194a0e5c0e586e10bf217b49804001800a32b400280070002028438186fb0e1201b465d86890cd6023c65786db075e1aec602408f9976561464b859d02fe144c2a082e3011e060423284b119520b742594181887214342858ca108fa0b5c44192cb0fae060464c408fab0a325c2a082fd194200ac209848708a20bd2036c0012b0a001464b80a1000e15040478375195201b417e8ca10056104c21e848705e901b6ac28c970b3a012c2a08471194200ac1d6841300d90dd6233842e811f001400380012b0a325c0508caf011e32a4217846b1942104c503408f800e001465783af00ca05840b481490816023c23d83750a22329a1bac50d0a160bec1ad8ca309062fd426e89fc811f001c1d780050002561464b859d0142144c2a082fd194200ac209875b24f6180ca8c40058142001c2a080012b0a142c287808f000a224c2bf85290a5a33d41ba8d5702fe167416e88410fca0e0c1c080150a664b446a9833b09060c3c0198c488a5b02840008007011e0014294857f112656142ba852d087a33f2296d5850a5a179468745af8b5e15e22f2c54100560eb41a382f30fba2194ac2850b0cd618b435e86b719e2050c28245758142001c2a0802b075a000404780050afe0d1c17987db10ba1f843b087d724a60b5c29484d52b0a1bec384850b02fe167429685752a2a49ec66485b9107e1a2415a826316d603fc14885e50bd2154409487730de514a62bf88930a82561429486030e2200ac1d6834705e61f5c92987430c0a18242968d291a1e02a4a9795148e87150401583ad2b0a33f4025806da4f61adc036457f9126) (q (ReplayFast.packedGroup 6 0xd8aa58c6f90e0e330aa4fc3e106021474a3393d8a91b1c1c33e930b26c551de03c9368a8e70a4c164547190f219e2a2cc3e90a3934ee1238d3aa86714d429c85e0a7332dac3519398a857109c50854238b2617ea6dfc61f096113ce2798dbea83b1c5c9d25411833e06a29fcc16324bd4f9607f828d25c54ef631c86daa76b4d6433c53a585324e929d4d2e124d54e9627886252737463428c44e189c21a6c9ccc82b10954e4e552829101fe51c29c7c55f0b2d12de2ed84b6a717187c23e532b8df21c1c99553818e52091425093778a3a4a3c41a536b8e2e188c33b536987ca200a61dd115187643f29b3cfb10bda3eba3a1c4230e854d5687090b1075a3b82947c879251e187c8de5345832a010a6adc2411ab54cae13086370d194b4613092d0a6374c2c29f5313892e124c0728324a6170b941708492a6030b9430d853ea5a31be438385950d214b2e1228c5ea51f194406a87010e0e206c3d6928ea5431a8c08284baa51f1234a23840b03da187233ec41f25f919e633e86e90cf149ee36c8644a4f30bfc3fa527384c2556a930c4a3100548fe28b85c10e0e20d441888170ffe4f645f182ff06022ecc5d684f709f6037424d8ba513de102c17480bf08c148e65c48ced81ba33b2918c08502e9470e3128721238536ae390862909ce36aa913c0dd0e2135b61498d6ca38714548c6c835106621e443686770dda4c7a888d3a90a2d403e20584d29f770ebc7834fa9980a18a45794f5396d63bbea158be29b8f01e4401c0d51005370e34d81011b7f1b1c9de81289b770dc48854db78c56193a6dac3dd0fe936ce34e826e90070c0432888029b5f19b48e74dabaaba14526d3c64b18c9368e27d93b490ef21dc33b42738dce09ca6cfc64b29d136761f483f314f5366e205849a9b3307441374d93853233a26c7c7210c4a36126c5c4ef00d63cba6c4c0d509193616278940305324e3a6c1c2b7296136069b4851a9afb3754798834b1e0535561fb8d549af71fa468a4d798e3613a428c480390060f0a6bbc4f1052e31ea6b9c4fd0dbd35b62778d6c9ae31ca46b6d3a5143121de43688769ad71c9428e4d678e4a14526b1c6a328a535765568b13162e2c6431484e72b0246f26aac5771aa9356e1498c769aaf05541e14cafa61632ba6aac4a90e4a314428e4d539d1a17b47474d51862217826a6d2271dce3b5c1c98eda9a931b0435e90e89a8b07448074d3d9d3239cc1cd8ddc9a770a4c63d4d37a3120ccc8ac4d2983a23454922882c9a4f21349218d149a47039c11d4d1f86663c6a68dc4a90a3a345e91f80949a2b156caaa4d13900e0f0a687c33d2319342e8df8f4f072a45ea656c0b1195921a614b88689a0f47e47a183ad22dd340e6808e8f1cd20cbc72d4d019a02451419e91709a030ccc1a4919899fb20a45b54cf999da0f0a67bc62528064d6433a4cf581fe33c605f936a99db0bfc24c4ce989e2500c95c812c99cb2ee456b89ed169e338e38d876e99c311a4a844cdd87d22bd266cd23121a617b48684cd38e423192668cb8d07ba2e62667c1170505015603d805499971554507877d8efa15f2663c2c910fe19ea65dc625197532fe3148cbbaaba147265bc64b10b532be74692191ca91e9e3d386f2995b09e41024ca38bda457a650cca3194132a60f7884e994f473c2f691d0994b3e342988fbc994717c42f78fba99433e942f68fa2993f1be4383869099331c5c3128676992f0e4c609482f872620ba649d245031d1fa63c287e92525323e23392fc8fdf1fbc28e4c8b9ea2023474d4c838e1e1c34101820104f202b40ba405580aa0762640cf511d5e08447684c7d868e3a4263dcfa92542286263bc7292822286263ace35011a3b9a638c5df080931be33691fc98d71a8c9af4c698df21c1c3444c6589520bc6178851c98c3064c55b4c5f8c9619ea62ec11709a531669ac851c98a320dc43385f2989f18946004c4b97722edc3128ad698933bbc1c98eea98770e5477d4c39a2fe470c1ca8f52986b0f1c1694c338162080a618d55705e530b60158c0a985700c43eb87d924861cfc62f4c23820e02da2d0c2db0b41307698b94d298371c04a4641fb8a7a07ea609c54924f5257e32d895e8823151c2084c11843249ca42dc71710b5302e1c9956298131504a934c0789b6527a402c3e5100920661f4881897eb13cc9f2476f851e1dba4cdc4511335104e26e841297db0ae46684be380f250725e3c2a127f12dae082938a87c70f8c9cd44e189c24d9a2bfc7352561038e071857e956f036caac4ab58cb65382552c291297d294e151943291070b5c441488185ae2202416c17f1059286639482c8942711bca784a118a1648e2504c04b0b3a06ba503c34908a60bd24cdc54b06920bd24c5c4bf070d25960a180cc92bf14f491e80210632126244ac0a50199224e33194589113157c2b0871290c705e4a5b485b894e22523b9c4f90ee5213e325822a90870a840d99564901b015402881dc8feb146ca3383c28ee710743a147618e4a16cc9c794728eb7006c09e80708e870434267471182ee4e4a384c5370b2d0cb6196834506724502196ce63065a3952381c01701c2538a37dc5a3071117a62b383248bcb00ec0ba457f833208ea1dfc07707d20efa2bac575012602446ec45759cf20234796453188ae11747da452d8afe14b42ba833f0a61) (ReplayFast.packedGroup 6 0x3344f784eb017e145c418883705fa1ffc3b18f871ede0f0a992cba50c9e01945dd86450e3618ac27494591032580c41b836f05fa0bfc3b193251edf0ccc04a4a7783c626861208a44841b174c53b820d2bfe174c2e0942b291a51c2106c7010df2078c39195fd2c1e534c14282930dba1b844d081412b9636743088f6f041a40f2b07c1e30e4657f4b079611052a31daafeca21144e28ac1f48da694ef174c2e787010df21704383864f2bf6200c9b19485291a1c0c8698a7717022e6c53495fd2c260ab41698b8f0dc243041cb923eac272e9432780cd13de02fc7b755fd974a193c3229613177529de53b95fcac2b091c1219605ac0a2c72b09c62b21a9583eb0795ffabfe5372b07c1e31b3926864d0960f134d58465238a792c1f192c1228c64ac1b27b4b05c1e7134958265dc81e714d5331e3258245198d581e1fe83f3171958160f38a3aac071c6c3fa560185524b7aa38c7212bfe147458b8aad106a18a4a38542b8e4257fc5888b151476527c58c4a778ba6078c6ce85c10c9e29dc54288d515161ca440c8c7726c60dc414a8aa328562aaaaffc64b0e42319462f8b7710fa20e4a2c4c658e420fe463255fd83c6193ca4289b11ab62912afdc94503c623529b4c01d00e1200ea288a7703c6200c5cd83e5170129dea288a4514ee2a2c9b48a9cabf3231c0f1892aabef078c5214ce799ce07a4afac1e7144957ce38086f9253d57ae90984a12bd62eaaaf8c3f32bdf0ff4af6ca8303c62e32af5c1770e0e50bc9c2831927e557860a080ee94eb578453a55e994ba16cc5354bababd2079c0f18baa9a2713745324a8983d2286454487d100ee0fa468955e994c607a454d55e7abca579cac5c4a9094e562c0f19557291a2de2ac5c4a70952562ca468a6eabcf5794a8ad307094a127ca8a81e3174a52345d655e5a66a57942548a74abcb07a40f384a914b54cd699a8bb703c62a9a99ac1e9266956ae390851d106a21e433d8c5f0c9256ac0f48b18abc70a4c66355e183d2079c52d55df815611e2aeec315008556e638381fb047256e49b153538b3a4d4aaedd5db011a38340e88df8abb73aec0e88ec6abb3390c0468ef4abaf38c4aeac09321995606236861c94eb29d40f18b7ea77b1c0437c93bc929f183c31f43edab02253c1f6895c86630cc4a9e55d381fe4442ae8c1ef2725573e85e90df066242c2ae6c28d1685572e38086f9055a1b8436e84fd0c81572615081cc9aab06e40314d3795b6355456647ef80ba34da1abc7ef06ad35562d98d54ab8f1c8c16455c58e0e4c2c24b93630856257aae1c4dd17155706ae08a050516275aae0cd7705122d8aadfcabd15aa26e415a8512ab7b3bd488795bb872a43daadcc01f040956de2b38328ab6b0e547c7558f8e021be436e958f0c81301e2d98c06ab5f56bc26955b38b664e42acdca352b3634daad8d56b15ae2d3c14689ec998f1c8c66355af89a2109428455ada1c217b486f4e798aa6302219cc03d2a4d0cde73c833906a20cdc73143399d1a0ce48cb4e799cf2462419f91ce994f329c2f885ef23f156ae324864b166d46568b68e8b06664652680cd011d1d56a6284850508ca134a818d03103a23ffaad3d5a7068e0d4c71c55a7a1f60d2472355a585322eeaad1cbb9053227b2ad0d12b21ee0d2c7214d378b4a070a196c32d1a6e39e2acfce7922b20d2c8e7559d9cf245648e791d12346009c2f68c0aab37006c10255998ace0c827d2c0150332037c0214f979f2e3e941c98f86ab2f1c0437c86390db907ee07181faab2b23844a286251295277e1438293052a277aac9c5551fd9564656793d91449563e38086f909ee1b824acc9592b1b12a425089529653091c59447278e461c9c5ee5311a622159c1b4558b895212845384a15893e28524acc98d093e2562ac4c1cd04fe070aaabc4a909422dea668ccd107ce0fc45c25377a6ee555aac2cad5031a26e2ac1ccb7136956061f083dd1299534e63d8a1909aa1f3c258887929a54dde9bb941d164155fe1498295143d23ce14988f328e555f639085d30e021be42e0870726961b8430f86410c1e135424d851505fe20d441888790ffe19dc3258a3b27b22c52abccba716422e443258daaaaeb0a4c14389dcaa9b55344a555738512288aab7c293050e268aab5d56913860a24562556985260a1c4ed5561aac20794ab1480397022eb45cd8803163d558e14982951365558614982951439549e38787010e1a1be4a93555d85060abaaacc5a30709555e5d789e9283a2b4aaaac92b114a0a4c471554d914650744704d579622355c58a554180a601440ba552f80760c926abc6490602355c247552d83de511a9bbc72126ed549e2b6819eaa4748ec3884dbf8e421ebc3d4883910ea36fa2b4c55f0ad206a2a8dc427093536ae2538daaaa33174c2005515953a523454a5477959e2b2ca3b8ad2aa2312a4a0e550f85ca0b7c23c54f5925a0f7449754f186963762a71c9b90c52279a97dd2fb0c7d26fe3128623137d317617282e3127a317448b54e18cda47da45fc8bf26c5227644e9362a9a7187c33c4c6b85fe126a3e0c7c104d9144e63585128f431e8410e54c78d3a52fe9af851c95db13b426d8aeca7371894390939aa4d313740809268917b1c8445f8d9f117952ee27b8a64a96f13bc95d4dbf8a2a19dc26a8dbe8e8713e43a14cb5996a))))) (q (q (q (ReplayFast.packedGroup 6 0x17045448ce50396071c2fd948f080236143128c99237a192c4818b19247657126c2caad1b3e2af2672ca6b15b6344cabc810d09f21342544c70118ee339414281c7291d104e2e985d10b9e178c54484a1094e104c11f87210e021c1c16981cb038e01c400e80530a7e0a0445c923f1b0a189492e89e70cfa27a292ec76f103a2d2c9e58b4c9b0b26e46c29402a47f2e9c33e8baea43f26945358a250ede292245cc1e31aee22dca7587d11072146ca0184ed135122de4cf88b9116e4f0c5114d77953e19f454b4a898826095411f85d30ba2173c2f18d732a9a2a240e581c70bf614fc61a87210a3a20c43ff883510f21c040388053050235dc6c293a51932192c4e44d859372237c46e85cb157935de38089f115b6344c9e593769ae7078c63b9563133e35dc51b4d1397222e745f18bb499df1ffcac88adb157a0bfca748cef0c922b4a672c1e318ee3394a75828714b13396511828b146d312e5898a3b162a2f8c58d4a898e42269453593a514491cf60e581c7291e06a439e801f0a7a50b490f40fd841a06a40c685fb1a26487c07e49ed87b617ea2b4c0dd2b89104e2fd936901f9063610686f92782484c544873d0df24f04af8856915121be49e080bb0e421704383851d031a20c43c98ce70826091c12189ed14ce250403a8ab70306075468981ab0396582467295a3189613c4a2b869b2aca2ec2209c6f927822a242b480bb19ce35cc20989411a271c1c9e687010396071c91f456995121be49e080bb041a1c3c38087072bca12845d5856903524baca1780dd25fa072c0e3828106324b84986418d8df24f040f4960d151202ec39080650e021c1c67385690396071c6898243031a250433685ed279a3614b04923f811e184491f473d80de48ec387870d0e7948fe90492eb0502316a689c20d2b5a2a2637c93c101761c84383823f04aa339c4a0864b1ae6579425084a717564d24a1780dd267e4bf417f85e1252a16940e5925d151201bcaf54a8995120ff46894a8999ce170438395b115122e8c5a794791b062ec2544c1e31511344e2e0870703d2079cb068a5f14c201dc3fa94791a2535ce32586f92782484c3908701247e01bcaf8851d106a21e464c86770c3e18a4a3b8d731746582427e82ad0dbd35ce38086f903c631dc5498aa9050a35caa3bc1e903ce548c530523f8df24f04af8923ea77313ac69d523f8c961be49e087210a3a20d443c86770c3e023c209c4130e9d023e38086f9011d250e1478b4e928358140f495f68e9f1c84b0693a52c11104eab08c7681770834387870d0df24f04afd80bb00de104c91d873da47e49f40d4801725ad104e05d817700de1be49e095fb0e02104c15686e102824ee2209c23f01761be49e093350b9e174c037838502ee57ec327870117d2157c6a2923b0e3613b428d8831107a1ffc3e994eb14d22e6c5f18bb3021a578426840fd8b9e30d438086f901f902ee37c93c1266a173c10680bb0bf630d4afd870101fb072c9a586e100e24d8c029947681771be49e093350c9e174c0328701017608fc5f48d170abe364c38d80b90ede4d0c0e581c705022d440f18a5681771be49e093350c9e174c03287010b8251445f48d170abe364ca01871b053213c405f80bb017a20c4419883d17321ffc95b87d3082652cca758bb301f203f44a08a6912862e6c5d293d9283600cc1b7873d09a61d3c20e953106022eb2a3bd5970c1e134c2804be987e60fa45f454718e5235b26a2cb8f150b078c5424d1793de078c4d84c978572078c4228b1f0ca22eb25cccd170a35157e55581e31775083637c93c1034e157c2b98707041a164c99a8ce71732090c123960501c62adc0c18ce7266a091c90987070486581406d923f2c1a4f3403285c10e420634533960700ea325c5d586490942147441a8831106621e43c992b70ce6075410b8215189606ac09280f901fe52f45a7418d99ce1c1c12182472c0a4f341fe8c97031a2eaa64bcce70e0e4bf407992eb26024b8405c85a51b2652f4b04418d87fa079c39082470e021be432484a10a3a20d443c86730c3e189431482152c1229840c694bb0db52e661068593266a069c2c99213173201bc0bb8ad89733164c032870708be2e62178c7210c9212841784b998ae6339ca38855f0e0e325c5339477285e4cfc1af83190bc22e640cf85a507d235147e65477975651dc25083db2bad325eb0687210656157c2b9870703ce0ff451d864b19ee51dca17933f06ba0d7c2f092ab21a638bc85690c10b32009c64b547797561284ad554718e421c1c0f481e3135e0a4ca3987d10ee2104c55093251aee534c55453258942129c5d593df152548fe03793f324f91c0e05a8434841b1c1c106845f83462ada106d5e7034e157c2b980650b821c1c2cb85f50ba608343818f6f247e090c5888b1529ba240c51d936300ee1c84a2c8d1b293e20d44188b19102e1ffca4680dd07862c5c17f83330c52126c205842708be135c58d523f8ba6019438086f90b821c1c5678a2511c22ab403b872107d24d8c325947728b2523406e883510622b4443c87ff0ce60f0c30f862305fe2b6c24d934b0db6109c14281452b093dbe0f18803848e091451047038ba61c0437c85c10e0e193ca2895fb10064d8ca42948d0e0629dc5c08b9b14d22e949928f6f055a2e3c37084e7247d3dbe5d2864f00ca) (ReplayFast.packedGroup 6 0x36c06785d30b9e1be49e0864f0e42299428d84d529860e02532c835107a1eb43e9884f14322ab245bc0db01ae058c0e6827f03721f16101853d24751d3e1998f068df73ba40468e368bc3058c0b5806324750f1e2d183c70701144e209956105325832045c6f927824cd405d87010e42339c2f086fb011605dc15686dd0dc20734af8861f09aa1fbc28d80dd01b620d45d5894110f2090c1dc408b81761be49e093350bc21bec673872124261704383874f2c1a14ac07f828d056a33c4572808b04aa2adc9e6819b25c2503c3e2867d175657c4250864924c2144c5c547c584aa1c1c9e68c5b2411022e37c93c101764cd42f086fb0e9e14ac673960d051a03fc6788ae5056a2504325824303de1f1406780dd109e2eac250947f011636fa3e2c5c10e4214ac3258d8324261c1c3e284b703de090c15a8a6503ce01d445b8bb094cb297c5328077116f51fca3c8baa8f8b170438390d10cfa2ec445b8baa8e9f1be49e08ce724261c1c0f181e9048e55a452a89af143203fc3e787cb19e21eb43de8a930e9e250412a8ab7279a066c0f692e12536503c550474f83de511c42794631756033ca3c8aa08df71be49e08ce70e42170438384130df61d3c295828f0d3a4c143e287b11282036c93e80cb15cb54dc5d147ef8e1e1c342d281c30fde01640ba47b1856a192c12187b08f8b0ad411f82551282192c3d8c1ef0de61ec43e28773909e054e0a982708e9f1894380870703c607a414a82472af62954550869d264a4c143b98a928df7104c67382af284e07342958d9f03564c222f0c6f92782339c909933501761c3c380870d0e0e1d3c2f082a30dba1b840e685a503722b946478cd90a7e1bec2b68243156e250266cc7010df21b74387870d2b2e184413f815902ca22549a146fb839a169437c87010dc21b74387870d0a7e12dc320958f11121bec2388d4d080a33645c64c8f81761be49e092130e9e178415181cd037248ec2d287010dba09540d081a7191e09fc0b2810f0042010c2b3921e991f1be438086e10dba484c99a87070c22520494a84b72b1e10e423884970df657c42028bab09425672572c4d503c607a44d78d3b0942129c5d58c8f15251d3e380870d0e0e05dc08582a1291e051c13f81b9018e4fcc91d939d2921178637c93c1242602ec3838ae50bc22adc9e681f901c6066c0fb874f039a09e401084b72556018c0ae92288e9f07e4acd45e18e0e1be49e0933519ce104ca1387011282090c3a784a12bca2eac9a492fd267e4bac94a85e10b4a0a0a572c7070df24f0499a8ce70826509c9098701047e09543a784a12bca2eaca17934925fa4cfc18c92950bc216945728282a84f18940f181e9048e55ec4d7941d264a2a82209c41303d25822a07c70109ee434426585a30a7d4e9627b86daa73b00e40408ab72866080a9bbc7010df20a8c36e94830c22572a986c5690a354c26b0684f10a564fbc07f87c310721dc4a01809102554c1631191b9894e13a4a2b514f9e8e0e6c8dc4887a612453c44383af0756454a934c28f1689498603584ef273949762e885cf0e020a8c9a5921f95e214fa868c4f72779426605d870126960734ac787ef0c1e134a6c7c1e32ae631da578c6f90e021b84acb861115e2140268dc1e3144133de45d81e311c121fe43f86788ef34c1434ccedd011a38ba310c06b1a89167e54581e317350c0e3838496801b0b642788299280620cc436931f0d321a5c3768d8f0c4a20d443c871b283a0ee467b84a90aa61504a9e884d0e7620fc006830e81a31c84a2c88310ffe0f0c41a88791032192c62f88450cee154c2cf86210c4e20fc3bc884d2a7a0c0c19f8d1b00d201ac0338745281e03449344beb87e60fa45f54daf8b36154c2a0877b0b421d2c0ea8d73806e0642590c4d12b520da2523cb2103c6291a3b9c1e30e7a2a843b98baa92870a544a147a78c4a1c5c15b864b1ae607bc34e828f0f4d35ce6b98b4a8f4f1e9c10e4d73949201d46b94d9f851a0a3c4f84d73968649845a34d6383c6193c2af8a4514ae539454e4ce5a12a42941c9909894630a541478b509173569cad048b7848607a438f81e714ca358c524473d8c4a1c5c12394eb10fe46f2106d537041a2e8a209d60903c62aa2106c1e315250636868866b21a903f68668daf23a502ee37c93c1031a174c1068569082602ec38087070e7902ee106818d0ba615a420985d10b9e178c05d87210e021c1c45b84a1094e0b4c349955103524bac07980fd0396071c0cf8281019a4f34102867d117248fc56989e90c4a497245cc72103c622e41238a2e916f08340c685d30ad2104c2e885cf0bc602ec03281a901fa072c0e385fb116e28c264ccadb04862c82518cc350e42147441887ff0e021704383869300e2067c02993cd05020b1c980921f19de134c15c85051a2618945188a890cd247ea544c84529d21a6c5a64a318c4a1c849d2955f21d122de39081e31ae6091c162899f146e52a445b9565146115a61f983e914f6078c5c24413831a02ec106841300de2a2425084a72b1615a464c81e3173e24eca914c99951e2334a914a898b9e174c20982d304aa08fc39087010a3a20d441888790ffe2a241568da32696187c33b81c70c96509c62581e318ee28841438a3895131c8428e883d0fa620c43ff883510f2173c2e9841305a601bc12a823f0e02)) (q (ReplayFast.packedGroup 6 0x22f497e9363084e19f454846978e0e296446b828726c631dc2538d76878f3dbc0f1870719ee288451b9363196e19f451643bd8df24f0404585d30e0e57ec5f4855f0b3e51443278a3126c61c6c532867d16a22e9434e84e90c56513c36343398df24f04133800d0116174c2e885cf0b820ef439087a706720f1c34b85690c921284312872115ca1474121883129d22c3234bcb4b0fe62c621e3c5cf0ba2174c19c8f6f0d2e4d8c2b48dbe877b211c6b18bad01aa2c7a006c08b0ba61be49e0870704c6003412a93cd078e0b94afd8cf724d61c042e087210d2e24ec4978c5d12962314324869b077a0ae49af469783c6235c466830389421cf2006c30304ce022c2e986f9278202ec34b856914f61c842e986f9278217043838947129200341218a3b162a01d44808c8f1391003637c93c10ba6252439085e30b821c1c5468077120200344e48cb713ce51e424c89eb05fe136cb01400d8e4213c40064a8d8ba61be49e08707125e2c5465b8b930cfa4d8a4a4c7210b821c1c56780771202323c4dc494794f6120439085d30bc61be49e085c10e0e291c64c8adb1296251c4a48a6b173a0adc03a890113e20344253923f26c529ee2e981e31ede367439085d30b821c1c5468bf529d61f4441c88070932146c17f84ed14f601dc1e14bf58e4217043838a2b00ee24044cf849909e249e2546c7210ba628dc5468077120226cca388a8692031c042e0870702ee0a84990810b04fe135494a8c6b0fe91a5e18182670116174c05d86f927821e9c5fa848d0ad21c842e985e30df24f042e086971632298c5ca824300ea32dc5cf8711171227a4276800c91ff1c8465d46978c4a1c8413185d30b9e1be49e087010b8212843248ae50a3a08fc1218835106220cc51d8b1511fe240440d88790f261ffc43682b900ea20646ab8673078621141b785930d2e06a46258b131b5e549c08b84d309da559c00a9295050a5622246c7210ba61c042e08ad3155a2b3c69d84a10c92035415b807706de5164566883510620dc440d874915aa123407c900e97eb022c2e986f9278215a41818f6f03c6022c13387a70e421be49e08bf50c4a53ac57287d1107229fc276851a97eb174c67b884b26c51e9e2e985e30df24f042e08a4717d60adc3d38c9915b62ebc4a3894914d62e74250807501a255e438889f08f4f174c5f581e31b32235c9b1430384ce022c2e986f9278217043838be90abe167ca28864f0e361e9c5328303252a2fd41508d17191f13c467687f497eb1be49e082670116157c181864f2bf617442e7870f0e021c34383827f0a7e05640b2810b022e19f43078d17112a140c5fa8ba494cb17043838a77052a28643e8880719f11e9e327808b0ba6514437c93c10abe2fa41338701191e29a45d68b1f0572035471b8a65252a1e9a532c6f92782157c133808b0ba62fa43278c8f175a331c11f945114d20ae458f80d51c6e29940bb826701e9299637c93c114d2157c38d85d317d21c042e08d1714ca500c1b7883109a651bc64b4cc78df24f0404585d317d2514453482b9163e035471b859f0e02331c3d3c7a704fd38de07c810b0eee345c41e9402998f2c7c38d81ed252a511c3d78839077a146c5d984d52985323e0f18a77052a2a7450c8c770fa2127441c8a9528061c4468b4c8382ee1fba43ac4a10c92531a3f9c28f1905003600687f48f4f071414143c783f24d8a133c08b0ba617442e786f92782170406780dd01b60f1c423833904ce091c1218c99161a2c5458c8717056a1a741f484a10c9252fa133c6f9278202ec04585cf0ba2174c06e80db078e170406788470672035c0ff816304ce0a1415787a70bf60f6c3f98875148e2c643128ae490eb1c8443a862515ca320c5a54ae58e42128462c83b890eb2d4c5d781ef0942387c0468ece8fe7078c39195c70fa220e428e851b0942129c26a93b1151d1e9e2e986f9278217042b985932bce50ac0f196110e7a331c520433999ee323c29f426781b6035c0ff80dd02c6174c2e885cf0df24f0438081cd2b1254a400e853f191e2b942fd83db0df24f0406e80db1b7e2b942e0872104ce189419c8b0d16320ad434e86490fe60ee219cc6250e42036c19c80dd01b2056c0b185d30df24f0438085c1056e192c3d3931103520bf407481472b524a9c544883110ea500c1dc89e884cf1c845a98a4714d62ebc15a81ef28a601d4250947f04ce57626dfc1e31b321894a7582950f9e31dc3d184a1043a29440f78a409b33078c5239381153d2b960d38ae4991f1704390884b15b636145678ad310620fa4250851c9097078c5178a2b14420fa49c048478abe193c5188d630e362d445348bad163e0ad434e81ef0ca2211c42587ad0f7e36641174c838d3a1ec21e3c0db01ba05ac0ad81630116174c05d86f927821c042e088b7054207141418c830a7a17841b78a65078e3dbc64c87171a76090c58a8c8f163134ee5678ad3191f128440c43c7811602ec06d8339078e06a4572c5f50ef129965f48ae4878f022c2e980db02d6056c0b180bb0df24f0438085c1047e069c2fd83db116e0a1415081c5050607b494a8c830a7a17841b78a6515ca323c26a94c3078d323e0b1828303da323c52387210c4a146ca2e821c991f058c14181ed019e213c3d788390e424c32572cd170abe167ca2894692805299604585fb07b6) (q (ReplayFast.packedGroup 6 0xf0e17082df06c90ee605a847c867306cc08582a105010c1e34d810109ca12ea182c0ab0c3909aea0192ed27dd09a6a3c850484cf0444ad741d583aa0a2c14b89dc83ab287c1448b7281a32b2c0f18a26817b02440498de08177108c284408b8ace354201ac281186609f2006c08b01760034068826904d61be438082550e0e4f3406d95b90036532c36d84d526960a1410285d3156e4b84935826703da060c9e0872106720ee49868835106220cc3d192b70ad21ffc3de87930e42180c02485c1017a4a6c0ea80350942129c5d490d1173d00d603b85c10fea1ef494d80490e021c1c40c836f006a1a5c4f5403585b21ef494d82b501f6574c07f806b00d250ec3a4826d0d4200d40bf874083ab27945cb93e521a22e4a05ec9d31696244c5248915168e03ec03a81d528364f649788307060a1e3c2d087450c4e02f410f43b98e424b842e987010b822b4c69d84a10c920dbcadc86972b7d0ce62e981e31b3a0ee4123833918ee12844d6947114fd0ee63908a23133e03fc1449261145109ae38380d1156e022c2e980db04aa4f3413492e124d64dcc05d800d04ce1be49e0870f0e021c34afd8be91a2e4d1c308934b0db60a141358b5107860ee4a8a859306d24e3490443b989aa1884888426b83c61ca452b80ff24c23512134c0d104aa1c1c9e6800d01161c0437c82a303f24d2c370864108ea4822133c177055a0f1a068c08b0ba61be49e085690176022c13383b9001a157c24687210ba617442e786f92782170438380d1047e090c4818a3b162a2c349b18269163203744238b17094e147441887ff10524f6417f849b0816109c58d84d7254109a605d808b0abe1be49e08a3b00ea0ae44819363161a174c58a87210e0217042508649293e147440c8b1110620dbc2c987930ffe21140d48c4b030643446d1909903aa2c5c4e4828504d633c2068c0bb0116099c1dc800d0abe123439085d30ba2173c37c93c10b821c1c13480dd108e0344253930b092e12645308b9326c6109c17f8075170e2e8426c87f481a3174c2f185c12afa0a14156859f057201d40688b0d162e33d44e440d18e42147441a88790c9619dc31494e3126224cc0688b928b3f23044618a5f149228ec4d28077056a0342134c7210ba6170413484a1094e2c6449d8b4b172a2e7c15b864b26c64ef48688b8909aa4e645d442698e42174c28e883510621ffc33482b900ea09a44819363189643446ae42698e42147441a88791062174c2f187010b82192c33b861f26960ab42cf80d504d21d222cfc939126e2e5406889e884d31eb42e0864b109e211413489170b3e2d2a334c8c514c628ec2cfd28f26c5123639085d30ba2173c37c93c10b821c1c67b8abd155a2b3c512848d26c60ad432583e901ba211c56884a70a3a20c43ff884527b21a8c17f951b15a9157e2e986f92782078c7b7855f1b3a17442e787070b3e03744238339143231dc3e584a70f7a4c2c24b8a3f149e518c9b1842715210ce614283392add167e39085c10b3e12842538a511482233454782870c964d8c8688d831531167e3908c770a3a0a1c41a8a5114724a3c45f455f9ede078c2e9870719ee28ac9b183e9109619f406e8a2d094e363c63b899f050a0ce21e3c7ef03990ee6133800d0116174c37c93c117d2167ca28864f07722d445348b1f056a07bc1e183c7175a194406a947f17da1ddc11f87af103e08bc9e781831702164c0d443c78df24f0458f8a6916a2193c04585d30b3e57ec2e885cf0e021c1c06e9363108e2e941e3876d0abe4f944f78497055a183c9a5455f8e021be426a84eb0dc20ab44f743c78e02170438387bd0ffe4f6417f849b084e183c5d9934b050a518a1e1c0ff020a27bc5d983bd855a4aba1dcc5c10e0e078c53b8a57148a07bc1438a190f9e1f443d68807288e0f0c6768a9c8673320c0e642678176022c00682a30df24f049bb826706721c049a588b70ba61c8437084d5261a20c43ff83bd078e20d443c85d10b9e1c1c1dc884715e219021e3c23f0486240c66c936287731c04151934b0c3e1be49e083b9127649721dec5d30b821c1c67b8acf144a12349b183e927b2183c63543398e421be438082a30dc213549a585d32782078c7b785690a3620f43e9833928e62bc444e43398df24f0467b925c84cf1be4006808b26ee4f04afd925c801b022c05d86f927821c1c133800d0672095455b93cd2b72068c97082c70bf649ac1ed83bd0ba61c042e08721078e157c39e862519161bec33886690a3a20c43ff94e914922d1c15c941b15120dbc34b473d8e42174c38085c1175e29ac5ce84a10a3a2064418836f0ffe344c34bc11509a5157e3908ad319de1284a1b43c78566078c1e382470abe189437d455f848e296454f8287094231da1e3c721145e28dc43a8a22877b157c327871b077a078c5a8876f245627ba1dec71b0c9e295c3b7922b1a2d0ce637c93c104ce003404585d10b9e1704383833909020ef41e386970e7a189442387a704861fca423c67d26351e9e31287a70fe72c3458b828f0d3a46e23d3c721196e1fcc5a4473d8e42174c37c93c10e0e291c5f58c991296192c9b1923f094e32fa34bc7210ba61be49e085c10e0e33dc56d8d8526c620c433e930d09d22b421e3c4810ba61be49e085c10e0e078c7b78569078e1a5c312829529d655ec63b87cb094e) (ReplayFast.packedGroup 6 0x616081845d1956115c6d284471b2e02ac21c89651a821af41038d190a920eb40c28d7f2a5633fc2de924b2a2d0616081845d1956115c6d284471b2e02ac21c89651a820eb41038d19030e181c16b859b0309061e10787de8207152416b82bd0582061c67f95291afe166c1c981c718fe00ac441804d0fae1f843ee87e30ed621941bb81031956062410c81c51a8106262cd875903123464103926e831303dc0be8607013a20fc39c818906e9040e3ac817d0562552468c8607107e15542ac85571b52313401880130146040c17b86310c661c5c35c86bb27ce212217bc16d02e2057c0b3820b034e2f220c3d4ef05ee365c0c383ad07260ea463f8d7f2a1a369217bc0ab05ee0eb41c983a918fe35fc6d284bf08d232f429c843485ef1e2417b8c7e8f1302ac1038d19132a1e246d2826508d21f7e4b28d4085ef15243ac901910b2218492987df03a2494417b41879f52346430385490eb2028c0c382f7110631fc0e8925124a6216480c41878b3a152416b875902fa1f5c3ed9253107e217480c8c7f009628240c3802b0e7140662ce92d5201f072c6a04fa98b3a152417382d70eb205f4aa48207018a32ac6cb802b0096220c04f86050fae1ce4929883f030e28227b7c2a905a13c9e286941e897b0dc435181050979369e07f826c9b3b05e46ce47878c0a027c3c34c078e4a0fdc6d3481587e2301a28cc51908c6205441948f789b20dc425ec51b11ee12f278ec6ed04e13c0635a8d23022e4f12767c735059938de1f494029bcb0fcc9304cc78552331a6b2c5350c853586147877295d32ba46088fa89a7324b401043a5874a0e8c78641f3814607ca69ac58b0a7d0e761cf839c9a5b15242a2854b2409344621e84511e7d1fbe96083a7073e3c1a1c7c38f0fde468c1cd8f2c871f47447a2838f236d33ce6f2914098e7164439882570d21311e9b185f8947334d40c74a338eb20af415f82c11d9e33cc71b8c4718e603146888a33039634e41328a39044a069c6964a33988e03146888ecf1c6e359415e870f0dfa0afc1608d610bf217b452a8a4303de28ca767c1c718e6311e0468c469d1315542be4e378eb20744679439d85ce22441d0839d1e95371e2e68dc68b7b16742de4bf393f613c45f94de9890653fa6f2d19b088e46426e0c09f0896324e302841a8f43324c0d74773848607bc34e86250ee61e826dfc7350bf11dce3d487bd0ee536de27894568927195c2494daf8c6e14fa69dc1151a75368e1ed83649b3b0a9ca094d9981ba4dfa6c7c10d02ee05226c2d4430d8d360e36393eb2b8d35de68b853f06f213426b1c1170d6a09fa6aec25f0599355e42c927e9aa32fb4307860b02da125a69dc111004134c633e853e9a5f1aa42694d23822e4f5268bc6ad0d6214fa185d2890615344e2b0865b0a7d33e639685fc99ef0cac17d4cef88d24ce264ec469193920864048820904b20943f34ced8cae4bf20f9c60903e5336633883530b05331e39782cc997f069c0794cbb8d7a151c2db4c978c6a12da647c2bf0cb21c4a645c0611b8131ae0208c6a990748340cf4c6b8ade0c9262ec65f0931314607f93ef2882535a625ce1f1c2e0cbc70a4c35986a26144ce862911f530d660889830c4a23a2619c1a524c930463118db697fb16fc5fa83848c2f185c309871297e3196c389861709352ba65f98ae90c4a2fc25fac07b03b92fbea8085632a5e01049324bed8c1a182c3894beba5521acc2d5828084df52241374be98e3613a4315869d28aa14525e4cd311a5e05d25d7c6550ca614fa5d4c5d529bd2e8686b90e3088e42c25cbc23b26c2197462d4b9584b24a8a5c9c58f2ab52dce32c8c6096971c945a54b5b86f60f625a5c3fd0a392c6e31a84889633195c24c442d885a134a190c3212b322c362b58712951b539c5464af1a5ea052255ad3b303be177cacc4a9f818e0b049b8817502124fca54cc25524552a46147829516912a365c1828716b5212e425917c951314d4a9747c581ae036c3e241538f9e1f2c3d687bd02a608aa53dc4fd0dc5299615493fe94bf1c0437a85f894a3161c3524a47a75249d2520c6f50dfe1a2251fc5850d4928ae2c486a4943f13ac26b89ea940f009450349dd8a8e30424cdc02713351d0e356874292931aa46d1467d8cb619f24a3c6631a4524e62d18c34926f038455a42a5854a520a0c2c547030924ce04f876891830f1c98848bf917e230424e8bd492630f2c2f448b79e3a22dc1cf83a7071a3c0248ac91512620e7c1d38ed692633b741d690ac922b434c85b83a11dcd244e3908518920349dc17748d7871a42aa41dc83b17f9230625388bf979a12845e448bd8b460e0245bc8b7071e0e848a948b79e1a0e2c793489d91323e24229843d1f59046602f84c9023121d62258f04909747bc2248fbc903f119417e47f38e4a314428d47ef874e0e3479047a7804e302a3c9c09f08924b9a3b7c31506c91d06735838b073e39d239ec73d1bca37a42238dee8e7b1cf422e84491d111cf672e844b1ca51c3643287038c0a18ca37dd55717011a5e21e84511d1119a6334917122fe10fc8b446698cd210f422891f08cd347f422391e48c4300cc0188eb68b43186c381459fa8ce506a2b4c4dd17dd157e5ee8245164d12ee383856726265662246c64b0451109e80b8e03068a4062092c77102490f1e17082df06d1)))) (q (q (ReplayFast.packedGroup 6 0x772655c3932181328e2df81da99271a443958642991b183c21a4c7f8c6a14fa637c2a7263917c663785f1194531be8ae85ef22f531b663791f8989b0ff46714a9f81223612078c177153e03c257dcafb189a3dc42288f82989b114c22a90fe98870a645a94c07855e07325e4c70103b52e56857843f2171274e6888f37088e3d1a2bcc56b0cae0ca2004c1d10b3a15e400481ae932b3afc0e88ec892670e7c499498b83a23d72499c38d22a1218625f85049093142428284bf08f92106a4e8508907f099c28245af8a7216ba409c2e1062e34c23f5c4a7170d1f9e2508b888fc705740ef47dfa19a0e7c87047dd9f9e0744808442b85c20c5c0708497085614fa3c4c5d500191dae22089328ebf099464681b087c701dc24f83e328ce2d2a3aec4dd0a351d5e39693828d9715dc60345af836e4a5a009c441002514be23386ca8a4b0f14635430f99164a441c1430b80b60f241c143098a6a165a0b9c3ad02e6023470a417385f605cc1d383af06120d84195830b02e60ebc1878f6b1ed23d9c2a085251eca002c6318f6c8a4b05cc1d7881f1ed10c3e1b0832b06160ebc923938d211e4234843854700164204008c46d05f9002e241855305b219ac21f86050a5e0044005830f0fce1cec3f28865109a21042d7862c861705cc1d782fb06160d6c7b0938d20c10c2e1d383af02e60c2683b938d1ec505ce1d3830902e60bec185907906ba416a185c36106b6418a0b9c3af07360e9c17e817306120c2c04f82dd009210e4014854105f614941ad8e170eae416482f866b00c21e1c803821702fe40ec0d08fc50aaa00c40e88a388a4b0e9c0468e1a86170bec18584650f1241da185d05d06b641ca184c17305fa10e401483a707360c24232830b05f614943ae808d1c391d762a9832b0a8e0b64024809f0c0a14bc83580611c3e4024019817f26a514be30285530a8e120c33584191016202439f886b1b891496292875d0026388c1b08e1a8a4b41cc924908286170bf4184846508e210e4845908500263892184c2fd074e0ebc83b830b211e11ac17d8e21210e0c24840430b875e38841d783a720ee00a417d83610616421a009c09f05ba00a4019833d00250c2604f82dd087200a4195835b0eae00cc009c483061214bc292830f0fd61dac009806701811d5e830847120c90c2604f802909061f7420c4173811a0e9c70d82fd075e0c24710846508e2166421c839b1c3a38647128e1f05ba027c2d585470c0a0bec3fb8e0106c2385c0bf8e230906154c0b9430985fa0ebc18487571c42119470e4757875e0e6c1d383090ebe0bf4014875708e2119483f9069210a0e141e2905d05f60d8466f90828eaf0ebc1cd83a706121d7c17e906d21020e1423587df078a421c830802905f60d84185ccdf21190c2617e8439074e0e6c1d7809f061241b483b8387070a12b41db83c51c4241848438033067a120c1854309813e0bf421c83a7073611c417d832b0eae386c1b0835b1c4a387c70c8e231c2e18141c2855309060edc18484188eaf0bf4238809f087200a41d3839b0eae419c409907c8eaf0bec19582fd08e2027c21c83a707360ebc41f80330fc618143ab906b0eba0e1c1c28553095a0edc186928919251d5e04f84830eae106494494fe907f0bec1ad82fd087211c404f8029073641648328813870e12b464987dd8fba204a3f1c03320e2422c1c3838509060cf425683b706170c2c20b43098612202a3efd0711316423a3eec76b1a651e261ad90608ebf41dc833898b20e51d7683a836121111d5e195836106b64234837906313160e141c3803321060edc256809f09060c2c20d43098fca0c22365c60f097e10d22dec6591729155e12d94c886ef0a6431286ca825703fc148812a840f1ccc6ae41adab4e32ba0c4c391072e45c20c3d2ef0c7d040e6d681871a82040c51987590396071463f8cff03a228243c5877f1a2a35bc0c483a705f60d6c6c64189830e35040e58c7f1b5a071467f875903a228243c7875f031233240118c4c831336b40c481871a82046c6d2816d02be072c0e28c7f19fe0ebc10385412a0e36a20c4c2bb030e350415e811b055e1adc3ac86d91b5a36c42a381ad18fe0ddc2ab85b710b2494c0e2818919fd155e15e82c10b3a166c67f95291afd0dde6d683770bde36321bbc1031466178c6d685ed1b520d8420441ada01e061e0c382850e0a1bf437081031466318c0d64187835a040c5198c63030e32ac14282bd02be059c15d8da50296048417bd50313be367c4e942b185222af20d6cdb1050a1c1437e86dd030e32ac10c8759058206b40e38dad18da33fa0d6c18719560a1415e815f02ce0aeca828c7e830f040c519938d057a0afca2d8d19030e36c410782850e0a1bf40af81670576369436f86bf15922b6c132828919fe271c0e3814c830f040c9238a32820736b415e82bf020636c40c3875d1a31061e3ac816d02e2057c0b3818719fe0ac40d6878b0efe072c6a082f704122f240d38da9189a0dd60e88a0e85ef072c6a082650eb20af462141ad8562061c67f900f0b3a1d6413281ac856331fc01583ad030e33fc2a482b102360734103c759057a0aec15786b70b7a081c42c42b18eb233243ab8207a4a606260e88a08830f071c63f808d1899061636c86428207040c2238d9708ba32ac05584571b4a10e40c2950918fd) (ReplayFast.packedGroup 6 0x1bcc3b9890f1222236447e87170c4a1a741488d8500d6241a3b9c17b04a2036c6a082388de7007c17182e501f2040407f892311fa134c12880db28d507c661a939505c60b9415b81f101f2040407f89231252247426984870d2a1bd446d892705321c5c325931f04861894445888510f2211433a85c50ae64e0c49241f1a72a30d467e883d090e07c406780d50de6362c2438291111e1dcc71b88e6911f38dc4ba46f385c20b9424a892083e314f431f82b70e92055c3b687af0f8607c449488db05324b8c094891f01724d3a0f8c1f111f626741218ca883e3223c15b8c35039e0b5434e829102564fbc55281ef03e2239c32787170c963da496786f30b924b1267ec2b7272a1ddc06780d51b16121c67e88eb124235844c64d8b9c3a263a67ec2e105ca12525ccc11b0a092dae532836690c71ccc43143bb86ce25741dd496b8e421c944cb42ab82f20aac998495d854e155a48dc39323490eee1b3801d00e20eea453c99911e2338c49247e38dea0b423eac2e305ca5282375c06b05be0b8417182e509de37947918f391e123c5c88887210e360dc4241843d133a264c4c789850cae525a1ddc3bb186a0b7c171888712d6175439a94290fa90efea018ce30b950eee16f82e30776221c4b78cc70e5e58040d08f6f0e021f8a1ddcc3505be0b8c9ca88871236257445383eb19c623921d8cf4d011a3a5a1b3c3b10baa0d9a1d8cc35125e24b41ef853d05be0b8417182e51b1613545b5893d1a46245c1d883bf12961c6c34e851b10664adc43686eb07762e644a28c33114613e449a863d0c461b0c1c99146986701ac0954b9986ce164448183668dd7362c26a8c35125e24b41ef83bf12961c6c28d883105ca0b8c5b5893d1a46245c1b380772c0653a428589450dd624ec180892b0b1e240e39893828ffb0a3c47046eb8c8e4c2a285c2e11ec50efe17282e316d624f46918917056a142c6c584d5186a24bc49683df06ce01dc160872d14221aa427b88a30e26134c49a806b01fe05640b183bf128a1c849d392ba877f323c32b89031276127406a935d0a2d0ec65b5893d1b16135461a892f125a0f7c03b801d05c60b943fc83b107660efc375871b0782252c3ff8a1109ee20c403889350a2e10f478f43bf986a24bc49683df1b16135403b87f907620ecc5b5893d06ce007417182e50a362e6441888330ffe4adc1df83c106661bc449587fd1296284427b8071126a3c7c21e8f208ffb0b941718d23122e135409588a309f2368449a86f5270615cc2c794a312890ec661a892f00ee24b41ef8d8b09aa1fe45b5893d05be0b8c172806b1146252427c8da1129624d434a871b0a3620cc43683b1075a023472743b185c60b941d886c3088e46c23fcc7f90ffa1ffc41b8d9507812dae61a892f125a362c26a83df06ce01dc16f82e3186622dc2008cfd0a362dac4184cfd8e2a1c849c1858f12892dae61a892f06e21ffc41483c116d61bbc48b92ad036657244514c339b1630d4497892d07be0d9c00e8071028204f467e938301de03cc0b58c329b1730d4497892d07be0d9c00e82e31b1610047e2807107a624f426c837119fa4e0c2c789452366128470e893a99fb136461a892f0e2a1bd428d8339106233f448b4fc585be0b8c4434d8b925a0f7c00e82e3297224f41e988a300e2362a7d4c3d3127913ce17284a9093e2514676893a897b02fc31584f286cf24fc61a892f0b8a0fac03b82df05c20b8c49684050e4a3ea425e894b0b6613b4b0188b722be1fcc032857317320ccc1b3892a897b30d449782e51422294c49e891709b212f27d4c92d003a0b7c1718071116d3dae2ca83c69ed30a44a6c4f658c76543a7b1c6470c9250bc49d4c358bbe30d27aec9170d36348c49e480586024f3c24f8804986b0b84171808307b122ae0a988ab12e312944b88c351eba3d8616f82e51c413d7629e86429e6f195c9854e2385c20b8c2e983d89c4347848b6844723ed387617082e51a5530d639686e30dc21c0429e94df0c8125c61e984e709ae25a247bc5d307a122ae0a988ab09ce229a455c4a505be45b417488a687a70434a2541539156054c086897b0216247c0b280f907a624d439486a3186a25c41f488f712c130d617082e307b2177c2e988cb03ce26021e9d41502a60594086897b05c20b8c61a83d312e252e44b04c359302054c0b282e105c610140f38c349c33020c905415382a623a261ad20b1195054e29e81530c862614a25897b1c320a5449a817912c2504c2718981040e16cc61a92029c33054c4c2944b12f60b7c17184db226614444b041538a7a054c32086e282a7512c4bd853d003e38644848203054a247c35181ef05ca081c676893512f20904143865102a6286270cc72b0a7a007c90b94210409385e29a8585188d385612c93a29b6720c43de8db299b70a5c17b49df85ee277c66d4e0187e62dd26e2c251256136d64f08b8304d62d0a6d8c4a9094a2e92137c69d04dd36b61ca91129b532b1456b8b09051635c2263c713098e3692134c2690a11369630b84349b2f12a41238c769b1b0a849be4d55822635526c3c4dd1b01282e26c84ef09ce282a6bfc3ad072a361a03cc0790b9a36d26b7d5412461357630786429a831bdc9584d338dea1872698c65929813466395869099475124aac8ca299ff078c4d74cdf816a49aa664c15d0df2)) (q (ReplayFast.packedGroup 6 0x189447243bb8c8e19249858966825b0b8416f83690b2a04b41b3846103ce2352096c3670e4a0f0c1ed8c5906ce1c9417082df06d215cc1e183db025a191c3788649261612d44bc84e71ace20dc43385f30b66263c25c823f198e0eea25cc6790c5223aa25ac12d0c8e4c2c32486ed06ce1c9417082df06d215cc1e183db05ca12d433c861f269e11e405c84d51ace20c4a5688290b66263c27b84fd130e22b408092ad07364aea25ac64b0c8e4c2c324890b096a4a7400c44b58c8e4c2c324824711d504b61b383c307b635ac17082df06d215cc1b387250ce6187c33d82e5106204b421c84e71ec23e2425c84b50a0213fc0a1814125ba006416295bb1de912d616f82e5096a19a225cc2df05c60b948a68447235904b641b886710620d9c39282e105be0da42b9867b047e19cc25c812d096a0d9c17082df06d215cc1e183db065617cc2e285c31d1e46648b88033004e152c186928705e912d611f83670e4a0b7c17182e50726179c6ac88450d2a4bac269412d85c20b7c1b4857306ce1c94339867b047e12e441b886710664adc418861f05ca137c2d9839307360e5c6ac916322da179c42284b512f6264c9a78cc709fa02e400c88af058a04b226fc2e105be0da42b983670e4a19cc30f867b047e0f0c1ed85f30b82171c1b382e105be0da42c983c305c60b940f4840508c200641ec88cb198e05749a784790a0a050c16544b986ce00741718e6f011a07a4790801908c731bc038436785c20b7c1b485930b2a15cc1e1899707b60b8417182e5080a30d44698019001a0f641b3815d02d60b2c24a823f05e22622230c1e903e1103637f86f50d190eee0f4801886cf0a9c154829d114e22c2174c55b1ae50b467d9844923cd097637f86dc824f15cc2fc40ed8a7a007c12a819327da4d840d98204803307c4909801f0032007469c836712961cb41dd825d09aa1b24168892f1c46174c3fe83ff02ca05740b5892b09e6145c41992b7081a24f4174893509fa228c0358101024e02e44e880ec881b0b8c1728d2e85d30d9c4a584f309aa1b2428b8835102e0ba4231843905c20b9449e850109be051c25c80b90dfe118424d840d1275137e2808367055a252a25cc3672696252a231c43909aa0b8c172861f0d9a1b6423184d3017255c2168c6c904ba13541dd836712961cb40f888c50a7a007c25c893d17c60dc47a988010ffe245c41588310d560a8c28d85170dba1b9c39092ad128a228c31d82a5126a080c32c82d089730d9c4a586c909aa07c400f801d0a760b7c17182e51a46284427b81c3122e228c49a806b039a0a1436c8965113a574a12ec25d07770d9c4a5872d003a01c415683bb126a13f437086ab122e1b241b3894b09fa0b8c4a4893d03e2231426c8f53125e388c0b2815d28e90eee17183671296252449e82ad023601941dd814111c207c4462807505c60d9c4a58949127a1b2425c892f1c4605ac2e994df24fa251411f850b1b5512e626f8be306e220043ff87f9105620c41d9851b0a2e10f437384b88777137c21c836712961cb40f888c511561b8449586ab0d92222c48b83ff1ea624ba1b3c3bb11461b2437983670d861dcc27c89350c5623823b9c93d0d921bcc38d81f1118a007c00c801d0a3620c43ff8773125e2f8c69c47738d921bcc0f888c506ce1adc0f3893f0ba6537caca46c38d921b0c379c3bb1146135426d8fa88d930f6c1fe83e9127e1ff449743678e360eec45186f303e223141b389350d920f4c49e81e70a3624fc41888330ffe21b4363828512e224ac4968be311160ffc49746c986ce1c6c37986b705c60b9428d883310da1b1c3b984fe86cf0d9c1dd88a30d8624b42d9893f09f224f438d86f303e2231417082e30a3620c441987ff10da2f8c363892f050a388c2e983d102ca05741ff892b09e61b240a38475229d1b261dd88a30d8613e449e892d03e2231438d851b10621ffc5f1892f06ce16cc49f85d305c60b841e883ff125613cc711816b106a21e40a094df24fa251411f850b0ced1b0e38d83bb114607c446282df05c20f4c49e81e70a3624fc41887ff125a222c5f1892f07fe24ac279919485a31274168436786ce24fc36183db0ffa53d2361c92d09da0d9c49f871b0776228c37981f1118a1b0c1e9893d1116221441888330ffe21b45f186c9125e0a141ff8e23125605940ae94751155222e17187fd297224ba3fec2e105c623da361c6b70ffa12b427f892d0776228c44280cb0d85221627694008d8713b438d86f305be0b94419886d27161b0a3fec92d09da1bcc17182e5127a348c48b87fd27211dce69187fd122d1bce17182e50d3a3d721ddc71b125a13d408d86b7003a0b7c17182e500e20fcc443851b0a0a20cc69192b71866245a1b3c1f124210b46985893a84bb0b7c1718887125907c61b383bb03e20b444ae825b27ae22c461a88a907d6227c26a825d198e22d212ec2e502f64ac412e82cb0dee22cc14282432386128497e88ac85a307c41b383bb09aa1bcc4428c6f054e05e429e801f272a0b4410287730e66367444582511219222e96c883310da094448888fd121e1a74147931e8ee71dcc46c48858a7a007c4509395040a1dca379c72f25ba22840bd8dc483e30d9c1dd8b6b272a30d40f8807712ee247424386f311ce35844ba41f1a72a13540f886f389aa14f400f8487040a) (q (ReplayFast.packedGroup 6 0x205a20dc85f08720614447820704c2006440b82930835205e16f82e105ca425481c9097213a205c051d3150906028c30488210831223e70e8185131a193c493828d0cd225b242fc85f1116387431e488b893a12844c1485f9e6e170e7b587b7093a170a3dbc979094a254a0c2c01f0f6e25940c28e1d12f212843da89828f6f0b7c17187b71e6e098442f868f0b2a164420488b712ce127c4a6485f84c220be23a80f28f6f0a1470e895907860f1c1ed81a70b2603cc4b580b9019620bc3db898c905f387426a84a1115a36043cd882b820213dc4c34817865e20061a48e3a8ff30a4c3efca6500311f162c8868e8f6f19ec4b641858a7a007c16f82e512ca061444e47b584c203ca378c29300310bae142829705d507c60f481e703e2006424388d48cf70b7c17082e50cf61ed4378839b0f8a3c1233dc2e105ca1edc33d83951e7a120c78d47c589063bfa378c2df05c20b8c17286f08f6b0eb41c987b48f6f0b7c17082e522d2120c8a247b585c20b8c1728f1109063c7a3cec4a7094a26347b589528f37263c38b82e305ca2e64691892112ce03fc6f2478d930e263cabd92170f0709044854781872a445a399cd230a09110629e873287bb0f743c082df05ca1104379c0cb08f911064c784750c3e23ac27c898702ee081c70a80190882242a1eec78107ba18f44c7820700320a54475463d92f2129c4c643dd92f21e044c7853d05be0b941ee898d0c7a188c893843d21fd0f76103801912ce25e43c0898f09aa14f400f82e305ca13fc3618d231b4225cc34a83dd2722190c10281730de51e0616f82e305ca13f44a4897912ce261c253898d040e00643c086c312e60dc4886843d21e11e0629e84a7131a081c00c8177003e0074475828712420a9410187c504b203d23b9c49d13091cce065870c8d930b7c170858f06d119ee17082e305ca46c424191848cd319a433d83950d911c3631f934e8e130a6447546f385be0b94229cd111e0a10fc7874441848255ea1f3c11b09aa0b8c1728979131a12944a9820700320f9c14489211a4614021f3c20700321ca416f82e10d8625cc2208453130e04046c383db07ce0d8c2c7898888a70b8c1728d23124203fc6c083dd12cd110616f82e50882114c87a46f1a296120c89e46c985be0b8417290f5090643ba361cc3503c6233233dc2e105ca3bb42418ef28cf30a5c39481011b02146c05c8833269e21b430f853a8cd30b8417182e52202120c88645c786e24cda2e1c49f12a114ee34d871d0d8d14de4e98f068a2f1e6c3da824a8a17196411b44f3844a07cc3cd877f05d107d6051826503ea1e7497844e78e1a217a26fc10b04f512e6416839324a6355a230c0cb08f5106e14488da87771f7c85842eb840e006216accdb13bd0626a4d8189229a0e6c7834249890e00620c4c393077503b60768189129a0b7c1718249229a03b417582e1195e14dc8b8859b0b2e178c0c482e522c6450416a81a31fca05f42ad841b22e618142a392848837092416f82e1195e062407682eb0a6e45c42cb85e303463f9420d91410a7a007c23086b70b76216492182e904460894101905288c30bac29e863e88370b7c12490b1034e0b7c0c482e101da106a175c18905be03b417082eb083732bc4a642eb85be092472a81a721620bac87b81cb05db0234783418984920b7c171914d05c20bb420d8d0107363c1c00e846103125054038446184920b7c171914d05c20bb4680839b03963c1a0c4c01905c20b7c1768caf04920b8c8a68d0107363c1c0c49195003a01c40a290f7058a069c858441b85c20b7c176832d01da1022176c2df04923954076801d012602348ac8f0700e2100461a88c72bf2079c6ce895684930924076841b05da155c47180192bf2555414a828712b6294c48c42ed88360b8c887824901da0bb4896441b84920b8c0e581c508c202347908ec71e8a166c1c98549083620ba230ce6f1bb23834747859b072600ac2a482f308371f5c3ed925310ba54ec41643bb875a3c82176c3931299092629e82df05c20b8c1728caf04920ccc013918105da178c6808c0b087233cc2c8864085db092419982e101da0b7c6578709034e42f4175910505c2072c0468f1485d70a14162801904a71ccc166424987760b8416f8caf01da0b8c7318e6f08360bb4175802b1bb2069c0d18e311bf20ba43c187810f6e1e3442e84610e12094c0e5824918960824721446185c20b7c2f192811a01106e17082df195e068c1718e6f05c2398c1dd82df1bf20ba43c0885d08c2178c6808549083511861708e631bf20ba43c0878d0f061edc3c2803702fa0b8c73782e51d060b7c65780ed05aa1c240d38e310492094c62580a304121d14721804f038a3832129c2e31cde14f400f8203040a1964131823b25e2056c70682530366484a124c53d003e23641248659046e22ec10281b327d9106e2cd83930b71092633385910492079447843bb8a7a088c00f820305c20b7c65781a3034e0b841dd833320be42f41128fec87770b7c1708c4b1c6208946fc4367801e106a096c65918e503b61b382e105be0da42c985950ae60f0c1ed8725025a25b41dd84611ad620d443c867b047e12e416192cb119203b448344b9998e0062230c367025a0b8416f83690b2a25b4392857307860f6c230851c896b096c9f0446192de0eec41a88790ce6) (ReplayFast.packedGroup 6 0x16be00c85ae9177006469a48b5803236ba459c0191aed22c600c8d16915f006468948ad8032311a455c0191a7522a600c9430914f006451548a5803228fa451c019175d228600c93da913f006464b489d803229422f0c0190bc1226600c8a34911f00647d244b7803212da446c01929a9222e00c943e90bf006460e482b80324fca410c01928f5205e00c93168ffb006456c47f980324d8a3f1c019252d1f7e00c92d68fab0064969415180320542352c0190d49037e00c80de8f6f006491d479d803248f2010c019004114fe00c853e8c131f3c3e587ad0f7a18223cdc5bf061e22f45fa45c78032499c2d48dae8b771aec2dd4411aa8630f4208453b8c5613a43634451852e14ea227c44f08a1138e27185c685ab0b0c16a478d854650121cec3db073914362868d508f071aa49d2477380fe4d12216c7290a390446088842c8ee3194c58d476d80324dc23b0c71723191d0617387408e1b091caf141fb8cba07ea384c4ed0ec11bce15b947e8de30a1c6cf46eb81025772364c59124e5142e12b850a8d87043427c93b08cf704340bb94748cf31be4a1e466981ba2c6231ec4a71af118de34e84e306e24eea29dc4e50a75182678e822a8b8709ec0ac87e304f914463908c5e866b177caac42d19f12226444e82d0865b0cb419a851106820cbc730453d87f22dd228ac29514090cd62888e4d066a3942288c33d069e0d2489f445188a210fc8b2444d889e113421d916a8a070a4456d4461959a367c5a244419de2446c08f8f7687db134c26686a90a110f9e00c863718390f862a582f487bb1cc466143d387b2101a1e3c28b1b650bae2ca81a885cb1c0436f42e182f60944397829f059d0b7e013952484bf192c121936a84b31c8428a4249a63a01c20c2cc391e5245541cd8f0e82a7144488a90fd072244ca094c5d30bf103b63c485f8803f0a541238a18803b0a449b7401981da38741e38153003e14f416f82e5093a128400c898312b222cc23c847b0172193c31f87d513221fe408082df05c21f7c3948da31b0d00661e3849f02a600647b588a480330f1c24e801d050a0bac1038019052623ec12488e8803b0f1c24f801f05be0b940c2825904be11e423d861f01720b8c4ad8185003e0b9416f825f08f2187c23d80b905c613740808129256e20cc12c8153003a0b8496c89990b1e0d8c1ed83ff00e225bc375897685c7137438d8dc284bf061412c83c7093e12744a887730d92260440a896084b3170c124c01f1ec9061612c81850e52092212cc3c7093a007c16f82e305ca11e44bd8d230faa132c48f8773081a097c12c801911d253944844185878e127400f81850faa18ec4bd4185878e127c00f853d05be0b94321847b017206141e984f1114106161e3849f12aa264c0c28ce900ca19ec4b443d38172187c17182e51a46512c2658c8701f21a5490b81290eda1dc43de888d0d8e23ec494946112210f1e0a9801f05be0b8c17288ad0f3a25e423c847b0c3e02e447583c70c76263c278871b0532370c4c38d231242321c9c9921703de242a1e3c153115a1e744bc82e5003e0b7c23d88eb017211e429e898d0c7e256439087d5130e040426e81850ff236020f8c72f1edd061616f82e11b45054e0f8818502a63dac3db4153893a007c0c2811b02a60ab40c2849f12a21b240c28961003e0f4c4bd877309b6046c0a982df05c626040e5949283e30614445863c830b007c16f82e508c1007e0f88e1d030a256400f849d093e2544243801907ba0f1c1ed87fd07d90f760968816878f135400c87290a3620f43e988e31ae253acaaa84fd12b507c670e81852b1a007c24f81f112ad06160c28e1d003e12841e38f6b132d0f1e70e801f094207c20c2c593078d007e00f93690309007e0c28145003e00641ee820707c10f76103863c803f061403284d511d61ca400f863d131a091c1f088ad07ba23cc415898e87c314f40a084fd0e19007e475818509aa14f400f83e107ce080c4858441050e0a4c49082a511590f9e3958667030a096432c8d310c121a3445686d907cd0f8647584d50a7a007c17182e5131e0a5436189730882242c90b82051a46261c30488ad0a063dac33c83e112a518260a0813d1c29110636189731ed609044a983e11ae10f7614a8625048e1c8c17182e511e6360c07c81010d2a134c4c343c3972a114421e90da83eb18240fa4185830a38741ee84a12b1a11044568669131e259c9ff80190e4223ac12383c307b635b2334c6b70e121e6a220c3dd0cce217c27e8440883705dc9a0814687bb106c3788e1d10be06141038f6b003219a447588ad09fa13e41ee80cb03da4d3c30f878c8cd3217c0c2849f11c6229427e894d12b60a5433446f18836217c29e82df05ca22cc27e863f0de5106e70e853d003e106c10186f112b20f1c94e8593003207a44cb46f18a7a007c101885f04ae16f40d180f308ea1a3a20dce1d030a106c3788207242e00647b58817093e1e0c475481791c6090448246f1883608fc70e818509aa0b8c17289590c9e223c691899102020f0c1e392eb01e60f6c2c99333017225ac4ce82991b01106e70e885f0872061420d89590c9e0f1c0d388170aae1bc220dc41b1c3a217c0c2889f1042263c24f88a19ed6256a410c18510be10e420d889f11420a6441048a191f60bac410489f8e5618ec6a3482184c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52545f9493d917e1294254893c85630a641584ea193762b2c14b8ae69cdf1424260847c97e72fcc27484eb140927c627684ef13e1346632b8d189cc7229c3894bff8b221cb461a94cd118a2ffc43d88c699fb33f43894e3781ba239a43fc625095221fc00f47c98f924a6a6b6c05f0705336e1c68e4e995b1c043704c5d9c8644ac1a8911894171bfc6b6498f931e32b49b049018a9224042dc40018eb2000226bca0b09ad25a64b48c5d0a7d197e32f8cda9c470af40ba4e1d918e1b7269fc03f01ba0ca23bec5550efa34fa70bc0a5015e11f270ac5330651371e1c68f248f0f00943c34dc59fc60e4c7f74dc3806600c47ea4db7870a22da6d9c43f12553126624839b244936be8528ed5075a42522b0c5610cc931a64638c689b5715541a38b189b4b4f4c0ec4da38cba08e22bfc17b0afd367e32e93cc9b2b020c55a8d8b8812522a6c4c72126b652d24afd3b724c905e60bc857e926f16b429f442b92be10ac49b40bb81761412654c2830d5e32a26c3c05707b127264f789b9048627226c2c1011699360e4b1861708f91d3e6ec874f1e2935de1c891b69ae71c1c37c868c9adf1abc35988ba99bf337c93a4d018ac631724a9c2bd0e26254c6804d6d8b5a22ba6b5c6af0505359e6b38e29068238ba6b3c349069e42b26aec6ff0b5a19726acc0ad12b1333e35a8cce9aaf1bfc2d64d518b9e22d4a584d4782d20ca26a0d275276534ee30b932e9a6b2e0c698cacb0c4a2e02697ca4726e5348e7a1866d1e8d347e4b1863e9a2f05a41934d1580360212689c9630c811b5e00089608da31b4436b4d1181b2010a680c6af0a7d33f6793865f0a7d33ce27889bc91ff192c12188fe99b70c5c2b8485ba60a1bb442d40a18142011a669c36906da0ffc9b94cc382d6057407a4583918e160a654c6b30a7d325e0bd889498db5294636445d8892117479f4c8f9d423acc2238ea8990717b47a146d78dae1c4a63fcee10cd63b9263dd5b51f3919867508eb107263a9232ec6610cba14fa342c8ab09a1169e2d387128d031a04342871298e74a546954c5f816e1db2625cf0d1a3e377a623cb1104862e0261ec8a70dc130e671390950692427a615cc2b187244e4337912a987319b4338912e986b1bf438785f898673d0ca788f069863327ca6f4c2ba14e428c335909e983b069c1b64c178b7e22da44ec72d113a1b725ffc58329bd2fde0d080f297eb4dcc1b44bf187da14025f6c1830eb205d406f896097c705940ae814a97af04f409a81748a7b0fcc29e4baf8aaa3f524cbc99b0cd6265c3ec41fd83fa14fa5ccd1031c7e0ccc8794b9591461f525b5c3d908092c6e0498dcc96331514618412d8b221cc4981812d161b00040cf4b03915205d257bc0a900412b862358d5c95b31edc93e4a51848a193a51fc063004128d645884ca94571bdc38385fc9423048436089c693ff1b0435f91de93f7530ca9449df83c62dea49fc93f0c9d252e45a894a92b3256410144e78a8e1aec27385ba93a74b849d7956c927f12a449f49d18226267608780208ca71a3432982029333127c56949978e7e147a4c9c08d1cdd264672183332209167e2cf9402931f0afc06d8174931b191c37b93e319a5045600d811524da134a4c4c25727d9261e06e8018837f06fc08993f6930b0f149b949278416249a4c1c543248126062aa8c2a92f711dc17c497988ea54224bbc241143125d62ca950092e701740ba49718d3a0a446db496f870a0e0c2d384ce8bcb045c140827f0b7e4c04691416982d217922b3c1690acd171e0b485c692db05a46b744c782d2131a4b5c1691b4900660b4801892d305a45f8452982d214a24b3c1692a81185e0b4861692c705a45f6432182d20c824b0c1691905256e0b48c8e912b05a444a488982d222224acc169282d02be0b480ae92af05a4581487b82d221ea3efc1690fbd1f560b487d492ab05a4933495382d24a624a8c16924c518060b48600814b05a4052471382d21c4a0bac16902e925360bb93f09297228c3464917a932245a4a2c33b0cd6150c241800b17ed24fe2508ae0927b127c60b493b8202361a49ac4a115ed001e3028006925f14d4320492d8c060812002c005124122061a58c2b110105a64b181692b0d24ae19e8922925324844129314924f08940f949258ac60ca2491c48312424a24a7c4169834e05a2490c4832525247e25484a117ad2476ae189e292332e2c26d8b90922f245c50284db13fd245e26e84f117fd15a65768af289af135c275856889af27fc26b89fa83cb0794ab749118ea62322487c70729bd2436253935692171fe42fe4909902e22f2483c6511b1124161458c7a91fb13b46b8475f8c0e151c35e859d0c6621ac92980f70ebd23ee03e808110411e1e10b878691ef1a1c16348f38e5a17e22ffc5d307fe17fa478c6570d191b2e12186ca91d705dc9d880cb268123a627a8c3291cf107424a48e59dde138a471c7b701dd179601f85e491c3444c1cb913091b7045c9fd456d870e169c37040018ada159400048d98102008233dc4f90cf5235620e947909ee4fe2469c46f2a1523362b285631197010c01047e9944a2b2c5678aad1b8e2b4a2c1c7070df21a2a0a7c2ad029d16063f482e88a3f160c28f85809193009402345678ace2c32078d2591a29006600c80f0918f006463f48c58032385a45ec0192899) (ReplayFast.packedGroup 6 0x32542ba4c2d82d205d402c802096375094522c0911635109e2138177144301bc3fe442781e615fc2c98c2d21522abc0e392f703961e242fe8cf91ace516c15883f9084e3f6482281d1044a28ec51082471489359e0e58f8b00e10ac616282f703aa0ac464c4c2d8b2615fc0e581c718363f3c3968c2d1ace575a021c7b7008542a651592a2a1331974951508980de2b62557cb29155d407e5c78f5d159925ce02c8972955f193c55782451595404e4ab901e9fcb02a4294468b857a530c3454c3398663f946ee83471b9d3f961a483531e15143628686409f9f4bdc00685fc9a072dd40f18a6c85db340c3a783ad05d92c661a58b189a930f1420043518caa0d425d7c553175d1afe6a490ed0d7e439a7a9d0f322160e4c88f4e57875a395a6c3c0511b0d3a861d6909885db0bb472a4e2d80c23f923eec1d11995122e63a808d0fb503c62c985e31c623f3c85890e1038e40443ee84b9218610041db83c5217a0ccc078848a985b3d4c2c0948f1ea622464488ea08fb738a46e58c2d1c5916ee76185bb011a38a22ddc88321321f6c2ce885d202616ec80a4ec39b963b5c76180272111428e0468ee097872f0c6e54edb9dce302c76d50998056553a844c59d2a9d421e93b82f2a10315146654d019a0242041d583ad21cd420677383a91dc541e690d8eeb21fa0ebc87c4f29a10241e41d48f28a10b1bfc2b85081a16e439c1c890c6a0ff4ca42be507d8c7214fa83cd0b3072e42aa83bc96700e1340685b90b3075e3b5a5d0c05b01090f0e1e18ba08c2f340429f88af0c2d325664a893e995732ac038506fa12a0ea4852506d837614fa7a9d09b0126389a715ce2b1ea638a24c8c99121ed41ae17d90b09957015c0de85ac9417333c28249698baa22f2148c581052124d632784a71269232e03185e11195240606e8969285e34ac0218a0b015606f401044e79d1e3a0c7458e91088a139a46bccab216e235c8564291920242520eac1d5052141a692380f2a0cf1074248868aa0cb491c1b4501991824062726c3531c99406680c8368a0c71b3c4b19018a0c311d423788f525f9417e0bd87fca0bb462c24191c6a0b30c640214d1787b210022e3c5631a2d07862e3900c838307040f04935926a193a2e5c5cb264d414e2f5851e86a3195c1934343ab3e0d4474683431ca90d461a8834522dd40961c991b2a03f502c29f50198e26159c332500f876e1012774c5a50b52255263fcc7f1dd14036341867f0faa258c321500788e20be2715c349065e38aa784c0b105012b9e9348b9093f30a1c14a8b628523401c5a88291177522464488b8305322782448c295052627e226dcb8309b62df22c0d4e7151a2b9a1d2c4830b010e76448839d074a45dc1d38f08a01322ac6b645158a2a2b344de829715e5145628a8b910532278a28ac2930a29401e0ea89ee82c7177cadb414782c6051a7c2c8ab09a53c9e45884ce9abb1c1c6ae4e23815a3c9a32fc65f0d4931ee2e885708cc3198463d839b075a3e12652c4f907011a2e2d183808b4f48b430880b1015a388c100445b8e561a2a22ccca508b2116a2d1c5a30b4d10c625f84309fdf0ff41f48be699bb0ff466e43b981520ee205dc0bb08f93fb61fe8aee9e470e9c1c68f2293cb2794a0d89a48a63573c29890b5065e42fa298c33b068e42a222ccca50a6211649004fa1a2363cbc08e8fa09fcb328c7d44fc580c207327d4cc8b1ac654a26acc3d70e0e1c0430e84b68887110c8f34c91884628d222dd17d08b645d2416c65d11411d963f8876482b720b49268c90828f056c0a34997868e265a3c3c33d2a61112e22587868a771c6c29d400b8676002a6a8c5d11aa131460b68d5889eb13d462841bf80f606fa486c72112191dce1f593a08d5b03643b941118d5a0442000c183000128e60be8a38897b0a6425e400b8a86002a3b0c6250ec112e62a484b886ef1c5c1bb4be9851e2fa2628c29118a11fbe0bb8af087431fbc8b88f4507424742655cfa9073e32aa7d4d0c70716434a7b5c02103fb043c0fe4901a01a42942ce89009ddb05dc9a68ad88ebf43dc80f917322e21d7c82942ef8a920bbc3ed885d24fe4a0481247e78fce2e3a21bc47d08fe13e421b4c959dda0a4c14c955717751e7e16a8f6a83e732543cf81f29f4b298c1788a689f3b2e4427889e29f13037c11c4f6f999e0aba7b5d4e717053d9626984d108ca14227b1d5a513dd3d8669a8b7d13c220745c144c38a121414261847c988f453c8fe4b29988e09045944d5b959e506c5124ab19ab62ac45288acc9ab73d745978b8f1ab6280a7aec24704862c4a7a9c33d2151185e30b84969e7f0714aae4f3783720a0a794c393218907f60fe82809e4f02c40ba4dc59b8a3fea790cb8f0c4a2e4278fc9171ae13c7630886429e2b1cc43454f0781ba4cb25e1ce29075a38d24b4c0dd12d250ba230d5c108c125a6385896897832b745e08b55178635845914f05a21e44b41c990f69dff0e4c8874db18e2e189433a4c439b622e042538b788b9f16442e741fd837607f413f45038a062af2378c6f118853bce5668adb09c62b52777d57517593bb675284a92afe27ba752c9f3094227da73ac5390b5215843894c698f3a125a462c7f9126d173e39688c50bf2173c6344ddf940630146718b609ba739d46e983931bbd39d61d683951ce9017602e81c297e7)) (q (ReplayFast.packedGroup 6 0x222a1f0caef03ce28a2108c21107c2152c7e1904d1302384a5cfcb9f043208448244b9f9ece083c7bd4b879e5e023473d46778e4219da3a7d5bd0e9e19ac77c8dad21f52db696d88951a2a033239ecdeb011a3ab21e1c73d011a0f0a5b3cc2f03d22eea3a7c74f21fd144e2898ce696a30da4201405d829a4c8402e4b498b7e4c6259dd2911916386259ac19703ae2e5258fcb7903d22f2a58bcaef03d22b32559c06f15652afe57181e915952ace0bb882b11c526ee55f8acb051226ea558d3b324d633124f8c9f11f392a4656889e796920a344f34a899ec22b2a0f2c1e52b6129de77e8dcd1df23bac75a8543110128fe9488c6b0fc62a240ec49d583420c124e7c3f31fdd08f6658823c927707640b2816b18bd0f361b683cd06d10c160ed87e303b21c1c380876d01520c12378c76d03b90d0e97e870b02310d061a183410de20d1c1a98e508de30d048ae83491cf9140eabf8f6285ef11a497e42d58a060bdc16a86f08a070b5428182f692030f6446cc07d11b1232e56689e3051a2d1245fc0cb029d223e14389d490eb4d94a5e810f2459212e1f895b085cb1be417247e98df215c23e4cb7503d22efa3d3ca3302060d241a38c528f0316ec24b474f8f023bf21a0c34f06820d3472c465f827604cc0ba4457862a0f341e28a3e889f516c91b8619291d08f606f823c889b1c0432f44438886113a222ca91174e0a1c5b34443889a110c22b84448887113422191728df70a1c5b6411981ba125c37b81188c2f12845cf444f9c42113c8bc843d23d517de0f48b8682331bfc3838cfc816702cc08c45bb8dfe1c1c3858cfc888b11148b145b987e63fb22d5c0cb24f90e561ca83ad237d1186282956508c116a6415927c8aff04f409a896c8a53421c2dc450d8a6614d462d8d9e89cf4b9472d83af1b9d04a609485fa8917212c9b68fab088e3e32022c1a90b220112213c4271566091c1208b3488bb32645dd43c38786323a213cab3162e090c5d243c388ba21d478742ed873e0e34878412982521002158c0310aaa41fa0eac66f0ce23d42022c045035103c683790a0808b0114079817701ea1edc03784270bea53cc2fb80cb1a264acc0638d3b2456314466192650b264bac2e3857f0bc603c40e6814303aa2abc49e874f05da02347488e1f0416139a0eac3c31a020752078c3db038a01841ec80f1155e24f44c8874f0fd2023410a8e9081e31e9c9384045884e17d402282bf01e64d8405485f70a524a8c32e81bb0dfe16b4066859301e10a4656d89b9159e167c51241d58b7631d2078ccc308020df41e2888f10410116213857f01e2164c557804525ee03cc1ed94f325d6075414881cb08022ac40c483c505d90a4655785890bea17dc0e68c4b0522302c4c8848b05610a460e685f50bee178c06e8bb30c2e32ac97e85a30156033421c85aa83ab2abc2fa85f707b6075424f84a90c9e2ce41428aaf017216242fa85f707b6037430b8539246e32a415788a70b5a0dbc14885a9251a497c20e850c8b5312a432785a904821ca459d893b139d16a658f8b5103de1f220eac0b90b12073403281d5091730f442384751a250756254864f14ee193c4e48d93177503c621381d501e249c20eaccc325d653cc0ea804501e6109c2c4857f0b2617d42fb83db09160a1445f895919520abc45387130ac2182c94684d5080216a41e28e2b1ae21bea2d4c4270b26162407981d5117e15fc02292eb1986122c0e594f31a9a16a245fc01701920c9c3d3ce2b117d16a614285890bea17dc1ed88cb12b232a415787e7114e418c94684d51ae1122e2c985f5039a302c2008cd507b1075602280f3084e07540e580dd0b1215fc2c985f50bee53cc97586170a7248dc65482af114e21ec2d6829126a2340428685990bc610e463a8ec3011a3a847144291993a352469541d581e6109c2c481cd01e2073406e857f0b2617d42fb85e329e64bac5d98617189614e465592fd0b461c4c05588b1019a33bc21c8f290522075461c4045884e15fc2d48593155e122c0e281c701e616242fa85f70bc653cc9758cc31cea312c932853f2a52070c4b180150036211c19380cd087201142d5c2b10f4d011664a8c1b008a0cbc71d45a9838e49c42458427038a071c2c4857f0b2617d42fb94f31cea14fc4b18847192a1f6a245c4270afe164c2458aaf0b5203740e385f50bee0f6ca7986170b56062455847a7a21e390c87b87a7225916a606e8427038a071c07985890afe17d42fb85e329e64bac66186171766347c62585990b5616a448087130922346c0eac4a903a9346e60d83490d2e37347508e488fb7389c0468ed48917037421381c5038e03cc2c485f50bee178ca798cc30c2e16ac2d489010e2612445d98d1f078631d424587db1dae009c76d4bb3908e418428647c993de2ecc5a884dd0f92521a62cc72118b21c843394ab38c9e2b441228ab28fd3193c3f482451a3532ae37f8caa9897255c836901298171a4ca7e4045811a01141998c4b18163c4260dce39011a3baa49fc02d004e378a423c6a50db9109e2bf85932152211c0bb8427155e53cc975832d2566171a213c4270ef1211e079878919f242a421385890b2615fc3bc8847038a0abc5158aaf25d615d4654929525fa24fc254849f16732ce41208bac908f33e458d82b1183607f40668b1b19f228ac0e681bb108e) (q (ReplayFast.packedGroup 6 0x126e2dd849a8163184405842cf84a24d8495186f70c2a263c16748c59a5a23148be854722f523162a0854322fd2276ae689e090eb21d4979863e90830d04a7e832c890b21042768484908333cc579483b8482091c59e479d98a2193a3afca5115711d3e1d48d76898b13146b64395872a0e6c8a84733802a3852316c6f70dfe23d423a86dc8bcb312461d458789923c2c7a783a91e911326264917b075647fa264c3af075a45d2261c9171b21130633894e0886f150c21b448589de271a230c99915950e661d78399236d10de335862c85df1c1436e427985de12a4250827885df0bbc24284dd14290bbe5ed849f184909e64f984dd17a108463ce883a81df247427789ea817703bc05d82ef01965524108825b055e09e44a880eb034e0da40b48af700b6095494a873308f10bbea1180bb0196084412d83ff05de2ecc07480eb055e130415e90770b260da421b891714be0f6c14285e3047e0cac0d081c51e7e2c140898d6d1042221c18c8f1f0fcd10de15e8117185a333a177c4690286282c2df87328423084460e426992a63f92108c0bb07fe032c064821104aa4a540ff820308f214d429c85e50a09084605d859306d209849bc821108f2032407580e901960ffc1ed85e3087230d452f907704d2107418c891700420bbc28a82d519f6221a177d12921f244d47228997226109a62c98a5f186a0da41958aed12d209a46b1827f122e044c26488870a2a3f7487c8e45110244c2134c26905aa221c60d89fd15cd09a605982ee842302ec06480eb01d2032c1ff83db087214146b1937904c2164c1b4850509aa02e411f832b186a533483b826915da25a410884c505df25440b48ba084230b543a740bba84602ec077c593098203b639680ec8177164c1ff8c35086e084461a8a5f098203bc23e847f09aa0ffc1ed8439047e02ec28288410d26107423082ef04aa0da494a901905fe071c38a8ccf05aa130c4fe8d711a7e379407f8a4900f22d1a261ca2f15ce078c03c8ace88c31a4c2ea888a85df212428285e3047e0cac12a9295038e072c2618461225a0bbc87b44c3838e072c66782d5225a2e7c3af4211986a0ffc108843782ee36649db8d471c2e14d421b421181de11f423f84d50872141442484c3083a297c26083db047e0cac12a8cd3252a3cfc13f82d5042229da077c0ef2be60aa444e8dbe81df03bc260c58f118903be23f847d1b3a14142608735057605ec128858701de36fa573caeb0c9d27e64fc8ae69b071c6c28e48c5a99a0f722c3c5f50b0e11fc23e8d831092141429f88c5083a39d2264c4c90705373e36e9085108d336e66d8e5a918b161c05d85051cde23123afceff0ebd31ce72d8e4f0736373a210c01b084231a2449c89318e534562ca836c97eb064ca2443b987722562576c1a517e9246648c84ed15d9256668a8958899b25bc2664d3f93de12844f440ef86d203bc2b383cb1a7d2fe69758cc300c5282e50582ae96bb133c48b4a2f8c9e128451749fd9bbe12845ae89fd19c62fe27f6ce81011a3cd27e7c001033d3f0e66290649f43006c0fe81c28fd31bdc3f44e8b8b0e15bc1b448818a8a2202582d1f31ffe45b4745903121012bb648c84d9176915a62b48aed09b22c12540c1e3150102ee05d8508933b09ec658899c84eb03fc13a4f419d1602347a0474f98361d3c6b887e68e9f0b543a78d7113de2eec0358ce89837390c87b8fdb2b7a531253bc64f0e9e28a66b88acc927f28a456642119836084475a8c810aaa29da108c93f28be02341088de2970f02445c34a2983c628a277bcef71c893e7606387de9ed728dc0f18ada9def023477b4925924a0d924f5c4d913d530f60fb8c3c9ecf16543474f2387463c8a0e0c07b03813d8e23a927a9cdf1aa47374e758b4a39d22f2c6b50bc922062aa88808adb015c2b6487f848e21fa70ec72b1c39325e15d8c969b1312a46c44c6d847e31b258cc027163133262c6853e85970b3466482ca9e13080c7848200888311047d04091812602446ed4d47a9de4bd41b493851a8d02c6101820101624c8a7b0c25527453cbe0a3937e9e23064c4a34f0f8eda205c0ee47df83061d643ef4b3995e62b341458ac08b771bdc2dd48bf89fa22fa50bc49d167106361af83d881fb03f40c6866f0ce247723cec4ef09b2285a3c0cc690f3a1e0277ed09f21c6083c81f4eeb99ce585499a4edb80d62692761d0e921ba19ac8724eada71a03ca73dc5e101e938ae038805300a225421a6c34d18b9140e281864e869b0d341a78e469aeb0c4c2ed83d0938327046ba4aeb89422baa4e0c4d909de2702710cb9103d2300a399c733055d387e0f4960a9bd7446488e866b22412dae5b58408973f2e7c8974c3d9f160082220cc3d088136b60f489e292030d6c480840483af06540eb4d6b832a222a69dc65b25f92dae1ad8b6a8fc71f8c0ec81651ad5346e535941b1739289e57181e7144d2d26a248b489a2b0af40ff4cef836a26025a4cb4906691e0637b87809957096c53a4c99947e331255ad33519ce18942094323956a01fc0418322992b1f8c9e48980991f0b5445c4c75811a3c0a62fc409068122be457942e8cf3076433c81da810b00ec0424c5189422bfa61ec12102463a9a605d52900c23daa5d9d5df08fd111e74884471d05010e0218020974f4cd4253820c93031db40ec41d783ae) (ReplayFast.packedGroup 6 0x5c46dc8d1d041e350a0b8c2bd05820aec27695211286353c35d8d4a82cf0114160810305761a245d38c79008a1e9c382816708da11cc63984cf0e0a1c3c0b886fd19aa496c4e786db098531e6022870f02e20bf46398cd516d531ce0b687108d131e9c37e870b0d12165417d40458e1e1bf42fc81a70e1e1bf42fe92490eb2060c02247a78e1e1bf43d385f90bfa49245764979aaa225e23d3c7a718d3069ca7947a798d20cac4bd87a698d3071c15f922f18471d6415e82bf05820aec4a08ce7184607446848ceb1a0a17b40f781e3169d308e15f82bb058225043ac8a4903de31046928d210a8217b46654a49857a0b0415d8a5503d22922609c9670ff91afe35f90a721421aec8524abb8c9e2aec1228ada912b0af40ac8165021622525dfc27b160e07e429f8bbb8336426258ccc8708ea2b760b088cb29012b061db82d2828f05dc0a34a3182ee4d3447149bd82ee4bd40a548cb9196265e9bf80d902ee2acc6c648cb84c2265c91582a11195265e0bb895983721ff2465c10b089e09ea329d22f0ca522fe4cb8fca9097212c144484793a2255a3e3c9d1264508c637b823112b11f16a1c88728513232c14489d7050e26f2144c28905262b02353c2fb08f1174e2c982fb15d9112e337844a8b370d24aa243058ba60c12291c0270a450c1682786a72082166c76981c72126402c16287c52122068c7e481d129920c1451282130f8e3db482b938d211e1b8c3608a6a8f8f1a9ca64859b1da61f1484881c72016068c7e481d1209e1a9c82082c521260c1451282131eda1f1c52e43058d4e0c146d247c58f8a211c82b47c58d4e41042cd8ed3212617b4a648573209e0b140e388bf14be4d2c3e2827d211619c43278a31177522fe35390412992413c162909315ae084c7b6938d211e1b8c3608bb8908f1a9ca64859b1da6424c35390410ae6413c16281c7108e533452f934b1e2a09f416a806f1f12407c3db87c724f9211e84985ed0d4e41041628ad704263db43e38b8c8d4f1a9c0d390908d4f1a9c1958e2506960bec82b47c782e60ea41c98ed3211e543483845d38396174a353ce252126174c0d390910a8206847e485ed1996071c0e8900a8ba73b4c2cdc08d1c4914a625f8c8a8a470d2c2f685411632148c294456d8ada3a6c63e8e5c8adb15b41a4834b23f515b68be835322e50546563864102a2183c634430986d20f141b642ef8d4e4f72155d02523e908ee92987c6829f0ab40a7823b18c615b417e423ba48e053a0c6c6e30cbe488c177414f855a29ec17e405d945e23ca026c2ad00ba1b8c026813d0282051e03788e2809b0ab402e804d01031cac2c58846809b0ab40268147034e49f2026c2ad00ba1b8c0e6850f029e046c09d81f1031a01640268081105501360b586e304ba1adc202938d116e07340d181a70476273c155832b00990aae9c683090b2e48dc2b192210ba50636156805d0dc604ec0f8938d029e063420483090b2e217c2b1832d14e90636156805d0dc604ec0f8938d039a143c12e8a2f029e1adc08d832b020e07340d181a7156e0132083c18d24b5017656e82ad055648745cf81cd020e16540d181df0b362b1c02e459b95ba22fa155c2ad15ba073427d8c8b18c6041c27e86d315ba0ab40a786b70236068c0d382ab039a1654320860b0b1a2b1c5df832b009a51240068ba70206258a026c405139e305c6398521009a43cc61190ac809b013460992c700563752290cf33011a39fa026c5210b3601347994c73a182442c611c2c5203d2b7603789f382ee23360d387fc8d0f031c6114107855a041c395858b0d0e1a943708c73020e0ab44538687039a53cc7744107829e041c45f89f2820f053c08384fd13e5041e0a7806f0b2e0ab40bb88cd2676041c0a548cd819627ca453c6351175097637b825c8ba70cb456e456da6761c420a7c593029e10042c8878919f1053e453814f09fa0be4576414f8ba61cb41de82ad0dc2053c352856d0ac62f8c1ec48a7914e491c57648a7855a229c9a5410782ca041c4664c738282422202ec17700b9314631a88ac8e8f1b8c370892f0d4914de2d6907c809b01343a3445388a614da624c68f2a6930ee94a94c328d9001e16e80068f3f1e7c6b88db4986b20849db4befa8922fba612c3710ee5306e2c8955a97b75334a3c4925924a0db25e8c47913a655b41bf9300977f08dc308853e836316740d8474780561d1ca064bbd9afe326c63c43ab8756481a3d0c55b0f412ece8af9149072e456a48dc3a912352e8691990b321b210f486e4b9f8df232b21d5c3ab1f7645c2590c2ff164121a643487d1160b20e4a0143ab87560ea47a246238c464ed46bc4aed834e068c0224aeb977e0fac5de4a719352078c4f14a399472564c8cb49dfa4320d2457542b793be29c2159c2b705662c42575c32f1ccd2b9e20e89168a0f1bdc69944298852141a53bc39722991e860e880370f4128e62a9855b2001184e01b8a38892312442b586130cc929465178dce8c0304c43004a1790564eda49ac427126a129c50b4a2f8df21c0436e4661830a179410c8660942b324c34749bb8c861b344aa43278ace0c9a44ec9bb111f2274149888e93fb10fc72949f3861219024f5c8b9178126666e98c72932f00c4713498f8342071c0ec49698a020e7248ed1e91e760ebc8f64615808200821c2c05f0709)))) (q (q (ReplayFast.packedGroup 6 0x1c6c52d82b90a7a2b9415b80dd1a0613b428d883510621eb443c822d1b62074c2b988450d362f6c5be441d81a229d426d8789260e091c53a81e3083a29e467c896707b6269ca388a6c883b078c1238729052a189400f830310b655ec3e782b714de29cc43c841d0c4a29d49d58a3d25fa192ca6685730ce9136e53a8269921e1b22093c6b71a62136c142812704d2160226dc4db0d3a2d0c1508269024d136e98384db28ae13b45ba44dbaaae2c346214269a42a2ac461e41278d6e4c1c53a878915da2b2c69a812709b60a14546810b12ae242c1ed8ae5056e198c2fc858912a5049e57686b71a6a2b2c9838a750f1208fc06d85ab16f2191462184e90c7a20cc436826916fa14eca2b86ed024e4a9229dc177047e0a1454689592ac909a615f86b70d3614ec1428a8d042608242fc810b015e0c142c48b070cba09a226dc6b7260e216c5bc874309b64e6caab8b0d82ee09547834743a60e29d43a1890b07b62b949d582b695db4c1c0f180d1048e189414a83032af6216c15b8a73275629ba558c1990dee2ada4b3c04d10971cb4094480d84c21a3a2edca5f0e5a1b6c31c88ac892b037483b443588da4e221ecccc307b10f5624b84950ad60c921e8c3fd16fd0c7e5c68c01048a2cb2185c5db07a20c2c2b185fa8617176c1e8831d063e35d41ea856f0ac606a417d884119550bce9818c9f0b5902be4258f911f7e0bcc7de80af1d661f7c6f740af9bde3efc1798fbd10963e4465c852301e60e7c1c983a91f4e3e7c7dc80af110206847ac42f39bde20347df884b1f222bb44b38549086a0bcc3f087551bde2bb44b3830a886b37bc576896710963e447df854919720e7c1c983a91f4e3e7c7dc80af05ea1f843aa830b83462ac2057c43905a232f425f8539061610d43ad80ae95db3ecc4258f91069237ba558d5451eb1259e4258f91004e37ba45dc5ed201e1e9a425c0f3034e212a459d2a71165212e6f78fbd011a3acc7df85410bda024c7d382fb06560d6c7ca8fb32a7a2134428873b10ba071c6f48f5f1f5a167440f85b71f721b040e58f82901b023475947df875a148a3d3c5451ad2495c1984705839e2ac235fcaed0bf51a9e1cd91a6807b0e6c7cc403983061d643498039007a2f5a21bc865086d187654381e3172108de9b9823684fb48042918e968233072c2ab80ef823203bc13e83d30342071c0e589d503b601549458b9f0a6f0984322427d87a6011413e450d8692152416f444f82821b8a177c5d905dd0fdeaa880cc87a7046407783d32aa20fdc35b811901de0f4c0e393ed2522072c06686f11e1e2604995867d0e0e1c040d181951042015c0df945b05aa113c46088b908062f0455788d6889f491cac043f7823203bc1e981c703960fdc00d805700aa06fc40680cd1e1e068c995959705aa38845b38c2b08ea11dc0a943f7823203bc03883d3808a04bc09b806f105605a4356427d81d603a4065907682e3082410a8304823305c408c85d3299a4f340e581c714be09f42fd8ecf008a06a47ce8cd50d260f4caad92eb19864e5c0cf8b0d0a6a3a2c396863f271a0b547b28c2b122e193c850904b041644d21e9cc9919aa1a4c66193972a4e345a0b8c1a70bf6011407480eb12ce01c409780cb1056031c0ba816905fa23641b48400823304640b881e58ba606a20b8d2eb03963b3c05481c703461f7c2fd8a5f299a058466a82812ab6321c10281ff25c214349a5867d09a607ec16a8505122e2f443539129226644d4898912306b62514883411981d2011407581c7039609540b840ef838e072c022811901de03a412a80eb02e3113c83b40ef823202a467381c70396019405c92eb02ce321c10281ff25c214e40fd8a992132015c08a81a30d1e4cd43908c2b03ca212cb0680ef25760a346c2416785022efc35792368233071c0e5811902e21c140b383f703461e9c45d86bf11a63354975827b198622ec5d086bf001a2d3c29b85970ac60f4a29bc20d0b1a0d7c30e85130d4a14da5a7cf29051257bc84d48bba6c23baa3d3ccd511761e9c77548bba48e1afa1fbc1670e0a05c408c81c703960fdc66a87a71dd61afc23b92db125e504235fc6e30d7e104a1fbc70502e2071c1fb8a7503520da466a8cc50f4f35749e643f78656317a0b3c70502e2046490b87a714ea059c347897b18bd059e53a92171282071c0e5804500ca02e42c592eb195222ec1fb8cd505f225ec2368166917723d45cf87d487ef339c209851318720904b068d9309e20fdcae88b4e8f4f3d9c2ca8fc305d51c160b886df808a38aa0b8c06f0dbe1c140d38137025e011406580c710560bf446c816916a205c2382c16b026e011460946df80de04dc0978045014a05d406c80208c3b427c81c8e271f964274495909689875484af64119828225e408c4171834e0db41a08a74823305c4a86814119ce071c0e580450232144c12e928b00a2014c97e895102ce4f343448eeb1df904660e581c702e25434673804509860464209825d2516014402992fd12a21a249e68eeb213d046600693350c4a44bc34480dd0232355c24b44c382e254340e3826102cf35cc206868f0b5a228c30e88ba808b059c02287a702da1c2c16082bb02e2040c24b84c30d132eac2509334898753dc0d394ec82e302ac670416780ca059c06280450f4e1c1437e82c10576072c36f841319ce) (ReplayFast.packedGroup 6 0x32240468c56818b28cc16082bd018a54a43ac82db177a54fc2f68dab0205031616d8a33018a319c61f87df1a11031638786fd05b615cc2fc875903a21554519854505ae0af415f82c10576339c524894103de031461b8c571882552c96240c58e1e1bf416d85730bf228cc1a5808d018a308a16dcc69008a32140468c52812f025c5044045808a53ba000c6cd0da6000214dc7891b7d048e235950a8187030c7c08eb102463eda129c4770c8908ee11d81a722f606847f48e5b0062023478681c720460dd43c2875322e20d4c464423b9cb63e3c04681191e1908c61308640843f023474a41f59d1e02347a241af9c5a07320c5c3c505a504862508912823f00cc2ad9576823b100405d84048187030c090811d1e95030e77d811f2265030648b879e816b151c319937b1105027e1a48f7a81370cac1a582fb1ee10266110821f047e50d2036c6a50dc1013e00183a7011a39f43fb8e66800701b479d82fb009e16d404c8f4900060e8c927409985fa10e417d832b271a318c7578f511e86027c30280991e32120c20c880b0fca248475f81a11dca112c6ee404f85f6013c78c809986b63cc40498ddc809f01b479d82fd08720bec1958003271a318c7578f511e86027c2a386050906106440588090fca21ac49087031d7e085c04d400380da0bf46ee8003248e3abc012804e80073cec17d8f431bba3d2417e843906563d4430284830066026402380030832202c3f2882312424c5475f866f0137068477240998e9a202426c841480db0bf421c846d103e11ac7578f491ea21aec2a38ddd004a026405a846d1d5e11ac7a8806d042e4a5412a8ee480db11ac03681a104622adc94a406d9e863d440368ee481333d447578ed11902026a027c43908e211ac7a4891d1e86027c24184d909de105c40880c0809305044bc400f80920e6c1cb800f1e92072c0078049072e0e4c8ba838d23aa0bec1ad919d23e63a4c17e843911c2013c7da8025013247a423592010a8e1af410c809b211a224c4e9409b813a181c5f2409980660bf421c82fb0656027c29e404f872e0e6c08c8f48801f01241cd8393001e3c2c02781191f19013e024839307363c2c0e590fb0172071c810804f216a084c04c809b0d6e030c82a81f522ce183c233864281871844163930305e6327c12988a32ab63c24a0c8ce6813742d40e39021058a026c131826520aa532c056927d2aa1026e978823b05350266024839307363c2c0e590fb009e42d4109917d216a45bc036c68f29f5013e72c823f038e4084027817f1abe0b6c01281a11fce00c403681d10f1e1e2c3a2877f0132026c04e818f031602240ab855928f9025e922818a801f01241c6800f0a76318c40f91dd271a47247d191cf1cfa025c0e5911c812f027c10c951d13b9003e024839b035e318c00782fd087211cc23282fb06560d6c6f68e851d1a3a6c733809f09061fc443589dd0396391a007c049073606bc1fb8049073606bc0078faf05f6207c195835b1f563e4c2418ead03423d5c0e3898b1af5003e1cd81af05f60d6c40f802518c6003c8cb91932342030c3b5886f13ba025a061c219012f072c884400f85fa10e417d832b103e318c06191ef001e08640e59124801f0bec1958033001e24443c7400f98c6207c17d832b05fa10e406191ef0a8e478c01988c90ea221943b38897001e025c04e90830396071c892902f0d7a06c431982631259030e019802505b6027c1ca80c323f6197439d88091b820dcc1b887390a4e0c3232ec86b13ba072c89540c3813e0094241876501850e5604f803303960e5429ec48311921fc43a64395a3f6086489541af85f60bf440f938d06560d6c21c8ddd1e763abc7a18f19004a027c24187f10e9a54c2024c0491e4a0ebc8dd8395271a0124792865d234e0e541d791bb1ce63e6c17d881f06b646bc8da80132305012629e91510a9204647cd91b5038e409c2ce863d1ce6281c3eb9253035e01243db41afa2a23e6c2a491b51ce6281c3eb9253038e409c2ce937f00e2012602481af03a206847f8463d823203ca2cdc6d30a1114f629e81191f3514f617e80b90b3614f40e589bc8a7b318c2328145238246d48d7853d2225166e17e91b50b36318c232863d2381166e32e91a71ce60bec8da802506b6460c17e84392376166c33a91c108d646bc04f84830182136440884168ceb46ec30f81cb22261b8c10c8a108b3746ec090859a8cbb24cc1ed853b074646ec1fb865d1f350fde239814107ed19761ed853b236a0e3449983a32376318c8e0881f0c7b46bc29e859b8396444a29ec09f0432277443792e9112e39ca29dc53b074e371a29dc6a71e6110ae29c842a8663151419844db804e166a223c39f12350b3e0bd82ce883b14d464843df85860342118c70704610ade06b868680fb01f45ad411382263cda0e0c5d9038108b61608b3483a71a5c223412793f22ce207cc3f507be2f12068c41d09b614f49838a750f1203443908d0301f22e0c0e9812713c201ac6c980b9241103e639689670bf227842c484ef00d603e46f292bb050a223c05c92f5189503e607c80ff16860a8c62541d3883a380420e84db01a22ca49838b11196e2de40e980d5056e033c32586b70e3629d468184ed0a3620d443c8db10ae62f6c3888a8883a7107426d930701a22c445948cb716f2192c35b8d3514ea)) (q (ReplayFast.packedGroup 6 0x4f5c2ea88f30572006c06b85a90a2a100494881b3038a27aa183c1110513174c2fd425f803633ba0b1cc6b034614b2088c11101e6097c03e8cc302c60a243e48403060e16bc0d481df05f61be42ee938f0ffa0cb44a5817725b625d2183c19518d6208417c832c8513058c661811101e601f414481df032a20840d182fd299d0a2612f811101e601f438392d118c20a241e989cf080a1a620b1c07d003606d437880f502c50c0e6278aee85130c7c0f4901e82c701f412f81b500361bc42ec8981002a0a240d1836d06d60bf44098162851301f40da87c9147e0bec196411181e601f412f9291036a51240ca882b03660a24410830325d601f494881b500e2512404185df05fa07140d1885f05720c24055811117e2135c77b430381e601f412f9291036a51240ca882105f210243e481a306810bce14982871402294c5af42b99ad622f212fc07d2782096691a905e80fb01f49eb807d04b2097c60183e10572257450042b98572121c60042b989e21c6c14c86250aae0a745af869d01fe2a7c671425f94ca01f212cc07d03ce09645328a8684b3079c03e83e104b225744d44259989a29340fbc29d0aad01f603e84c281331084214849680fb0bcc00685d311e6187449f837300fa091c2e980990c4a0c0cabd8a81299a4f7c12c407d86e60bcc15c86f70e5a01f42c980d103ee097c324923880fb24fc4f682b90e5a187404c807d14e2032c0bb837305e636647b087e706610ae602283730e42297415c82f3001a17f41ed830706ea0c34a1787130fce2e2434a851d0c9220c442285cd170a17fc06881f70bf10dd6179807d14e20dcc323832f01a2259c1ba81f78ae607dc6c4437585e600342fc433191fe2c4a183c2f3001a0bfc2fc825f813201f453883730e42032c0bb859301a212a4a5a883510364e147b08b89261e2c4a03ec5d3060e034404c837305e6003439084a9296a20c4414807d01ba5334186849727be097a03ec3730e420c1c06884a9296a20d440d807d05fe2e249d98331261e2adc589407d80fa0cc62e994cc80fb0c1c068837305e60034186861d0e2e01f42b984a9296a20d443c942f171253440fbcf21159901f61b982f3001a0c3430e830701a22b341fc830d1e42544440e8ce3047e3d745c58b4501c64f342fd81f7080201f401043078236297403a82f3001a164c197893f14be17ec1868f2107b60ffc30e89f1170a207467185cd0b3e2e2c5a2960306de045c590425f8c3a102c1838b8a84b3078c53f4099aa3e0dd449f837305e6003404c85730b261624068825f0c3a0964314887f07f2362447f862317d21bb4589823f168a4c149e680e303ee254c1428f8b1a7109661b9825f0c3a1c5c04c8573127e547c31483750c8e28ac33983db10fa20e4274825884bf02642b9893f06e6547c31482f3001a0c340268647113629c204cc2f3001a23cc30e951f09d20cc405c82f315d20dd449f8373001a53342fc85fb07b609645f48835107a1e8c43c87d304be007c5898b4501b609549e680e301320a1461e4375894e0dce1798d4486630bcc1988b8f0fd60cc41798b8f2a3e24fc5748645015e02fc53881770c3a35e441a887904be3d8458943318c3a24fc1798a85048e0a5442d951e865f164ca66430d808a1cb473185f885e709a426142db83ee3e2216cc59118610b060af82d484cb17ec4e7423384464a52104cd611435067e0dc802082ff33149359372812f025c0d385f1033d025e04b81c702cd025e04b817f033743cc0e581679e0602347284097a03a42b40b390f303963c0c8af85f103463f8c728803103a2025c1118225245e41420b3d01d215a0a14162816720a20994104819b0596057c55e419b8bc6066c2ab8abc8337170c67341678c2248bc58c816701c6196447a863e82cf184462d89d102cd05fe142819f215a05fc162861118b648bc0548b190aae456c160901d1e1e559450991570d7e01145338bb103a23f8c2578233033606648a4853f187a168a160c89903320aea0cfc1a7034245741a08e511fc6457c2a087dd203a071c63a417fa0a20a1485682c504121afc2ab8ad6826b111c8d4839123ad037e4c8809b81360cf41978e38813720048774039807232fc7bf40399f0217b406f8f771bc60b6c7c0854100723dc417d809b06b63dec17e81c71ee63d6c16c953d02fe1674426885105821cec42e8f7d1bd216dc7bc86bb08d602ba06fc0931bc500e601c8de28013494c9218008813f14fc0e186af1f4100e604f8f810a9232fc7bf87df0bda3a7c0e38f5b00721f740d08f54807332fc0d48045197e3e047bf87df1d3e148c1d48f7d07263dd41cf8f771272015c0388135027a071c01c82f3033e066c06f8bed079215fa0cfcf81197e3dfc29183a91efa1f7c74f803907263dd42f68cc5033e3dcc2998ac10f4d0bce9e981dc85b7023474f42d79a4e0cc2160c55318c6207c0578f790a8618143c88de8857f06cc64a42bb837606e4416416da8b602a4066817728c9057e0d9827b02ca1f12087c1b3037e0a040878021020706544c040f58baa31c2062d519081101160b6870f0dfa057c06285fd01ea0b0415d804505fa05b4385810304c253bc3448711086a4bf2062c04505f61d640c1816d0e1e1bf438582c1057649241ad85f90352040c24c82610d11011602280c4857b192c33b40c5818a) (q (ReplayFast.packedGroup 6 0x4e1406380dd098e164c19785fb14fa50bc18c835b156620ac088805900b607344b288868a4f131c24a8593098631dc14a878911e62a5a272c3f314f9130e54a84d70986298226bd3d7098f08345498a6504b6155c54b8a2d18de0a744d58c4d149d125e0b49500892b12541068a6f04b60fe40bd94c903e20a746378a2d152e293c67189aa892b29bc54a93d714c2125453083f91b2e28b224ac497092a26aa24bc967092d130e1238a2c895f160c19044a3910e01f224cc3ad00f9125e5168295152d12561498a2c890b1c649df446b91ea15c40364045808a1252233c04512e50c9e0228326889701143004447808a26ea21ac0450cbd10a60228b6c883301147f24417808a344a20ac04517ad102e0228c2c87ef011483343e1808a40321e9c0450b8d078602281e08793011477443bd808a388a1cfc0450b450e560228cfc87230114368438d808a347a1bac0450dad0cc60228680864301145ca412d808a04b20b4c04502d10c7e0228566861b01144b64303808a131a179c04512d50a0e022896284fb0114190426d808a2582133c045101d08ae02288888453011443d421d808a1f520f5c04512a905d60228950814b01140524155808a1c4a087c04502e904161a98d0e81af13c4a0192b90255034e05f8629015d033e146803880fb0f2406b8375021e0e5458980d3019e01345c88b8f020a01f2067c10f06ea07ac06b8375021e033c5c8807d072a2c4c082c15b168a358456640cf821e034c1ba807d055a294c5a282b50eae035c5c6823f0e4a581c0aa87070b821be438085dd0bbe17645178b9f077a38745c2861f09aa2e2c5c7807715ca4b643fa8105171220c441e82ff0eee20a40678d9b254105561ba807d0eae043c06b9607171a0e54589818f02aa07ae1e48b8e831f006c15c41558342192c087837501a61c9403e8a53168a0ad415694491946077c5c2894900fe17145c586a3108a20c428d882b09aa2f8a087c0d300fa043c2ea8155009a23ca0aac0d700fa034c087815504be499403f8a1682ab01f408781a5270601f40698195034a055491a882b021e08fc55987ef09aa17ec1ed8d7082ab069403e810f01a60dd40938a5f0671043e1ba83c901ae08fc1ca8b17031e07ac3e787a3045238840aa8331021e0872114c0d301ae01f452982ad06ea0f2458b818f03d61f2c3de87cf0f5a0e5411f833103d2043c6008b5f091a518c0c18bfb289216bc27d8949173e2ff20c7c07d06ea0a540c78e2083d7035c11f8a18831f07a4179410f81a601f40f681ef031e0a840af40d386ea07ac13e810f0d6e034c58b410f86ea07ac06b807d1c420e5458b8331021e09845c78d6102b62d12087c0d704c20dd40f5827d1c4207a41ca8331162e30046b0810f16bd07ae03e80d702b6035c03e81eb0356068497b41eb8452035c1ca822b0ba60dd43968515047e17ec1ed826703d6121451441eb83d621a41c6422b8ba64e0c03e4229975201f20f5c0d31409056e0d082be821f01f406986b7021e17741ba80d703664a440ad840503d623dc0d287e283d707ac1a0836d0f9107ae92392f5058e32a20adc37501a6055403e81b32522035c08781eb0452101435b807d039e056c25684e50a0a4762114c07d2522273a0add02d02b646aa0f5c1a11691055635b8f2103d20c0a087c0d700fa06cc0d081da81a701f40f580d305461aac08740d383d60dd41e4815501a601f45a28b6103d22d7c2ea8cf911e60c341ed8593131a2d520f5c37507920554069851517222d8c60295c70f9e1eb4710807d03664bdc9cb818303260594598848d03da035c14181a50dea4e0a0c7c1e916bd034e1ba807d0722034c0c7839f17520cc20c7c375031e0e54589418f86ea01f406b8395165e0cc42ea88f3061a15cc2c981a50c8e1c345918bef0b5e128c4578b2a82ab08fc06b40d386ea088c1e480d30482407a069c0ff051a0dd41e981ef00fa073c06987d10f96182440387bd02aa09b4a3182710356056c37686ef252208a40c192f7031e07a418f418f97ce273c1e040d383de03fc146837507a608ac06983e10f86201c1fb897706ea01f40e78b8f29b6060ca248b85031e1c843d8418f8b8a17240f58797031d0fde02281ef288e0dd403e86e70dda1a541648229171e2e240c185af07ee17543968cfc87ef01f40c19449170a073c5c684b30d9635ea1f0c1ef288e0a3407f807d04da518c13881ab0dce1bb41648229171e2e2c5c4818325ee076c5c6870727be33c42fb43d383de0dd403e81cf0f5e1eac3d488070f7e1f2c136946304e206ac0ad86e70dde4a441648b850ee601dc5c683c10baa0f6c67c422b909e08ac5c786e928e50e461ba8391180a0f2613080d6873f095c06b439197220a3407f8723048e0b243e787cb0f5a1ef41c88b31072b095406b439180fa07bca6d826d030606ac97b8e20871b272c50189d71ac228121bac25b01ad0dce4468a2e86632c4c0f48b2c863f1dcc5c2430983264fb40da88a0860f239c59d427d9b5a2802133cb4513c609ac5c84111808a05dc58140d780fa04441848ba9060e0ffc2e981a9032606549eb85d511e60ae452f801b01ae16a4038831f05fa191457482670a121e6c80485bf18763cfc0e64267907e099c48b917904fa480a18fc0c901e50c2603e811117520bec183807d0222174c0d48193032a) (ReplayFast.packedGroup 6 0x92417582fb07750926124834b20d5092612482eba0d6148c8704249a1c20bec85893550726072c0e390c300ae092428780d084e743842b98369011a09cc77042a9807e0da2139d0df05f61fdc19590bd038e40442ce85410396427c2f68e7910a2217465d85b721c61b0463190dc848b1014492422d87822c243958593045a2bfc334865711e21a442b18a3f0792231a116c3c1161200044e1859308322ae41758183045a52bc18087ab0f52177c94887bf0f961e340d58ac52ad603fc13982c8845b0aa456b841915720f1c94881b7048a193c1e0822d16110aa62438c6f2992193c4e184a105510baea248af505d6091432783c11612164c4028ae285d7512418081a905d615cc3278cdd05e10c0657a848115c60c8c1f28301080642ea20cc19318c251149f693610e0e06cc0ef841927a50f1e66e83c71612331c0008aef15ae270c277872900d6146c41992eb256e05bc9fa8ac4878f33741e0864f0d6e330c2c28ad70b462bbc4e184ed078e2f1c6d4458598de4e5495a89c30f3a16122d1c8ef11da4f0c4348ac5048a06cc9f68ab88b2709842ca8cc30ee2217a1e0c5930782270a2c9c5b904c2164a1e0c48716e6098447788ed0b720f049e18ac487832b5c14b84f10e3a500c4188833033a1ffc436929115ea01dc1e086c70c3e35cc2cbccc3278d0f06377869b07822c041b78f00878f08fc6378ad700022c242d185930c9e091455c81931e224fb49b0879d035606cc0f68d83078e2b122c9c177144231bc56b80011612232c562828b0d3a1ca40bb8597106621b42c986c70c3e35cc0c787fc8b4708fc6378ce68b2f1c6c28d859389aa13a44758af885530aa414e8585961223b456288ef0b9515fe3958782800b00dc19e8005119115e629d807c8ad33e146d08692863f000427f422b84560c7c1b445538ba6165a293c6bb22350e1e1c384a28a1f4a4420044fb8bda003a269c50514be3d92263c33d1241130e2998bba892b4c046d1445b81fe113e6f2807c884713bc03e44159b6e01f211bd275065215ac11b43dda3ae1af48ec439f8d9a1b4c0aa43358ba6176a186cd6f26050bce2508b4a826f2e740f48c0e825f190c00080cc824f049c2b4891909b213b437d40c58aa63992031c15300f900fe263835b0c7a0ffc1af803f038e072c52f807100a60a0402b8063018a4f5c16a40c580e2015c02994cd039623cc0478b9f045217443fc860f20fa2fc2031ca5f00fa1e240a988f30a12141408e84d3084618fa01fc03f018a0ffc031869300e215e4028805302ea2e4a031c0c507fe0d7c398803f026e04bc0318169172603a49c1830c818b174c3988128807f00fc39880c506be062e6a885f8818b0314a6f403f807e554400b8ab2807f1cc401f818b0b0a0d7c2fa94fd066a055445882f325f9062e01f818b082a0ffc2bc83dd0b2635946cc8328831700fc398839f0e6217e41ff803f0af20f742c98d6506521cc40c5870125fa323497a93ca882b1cc401f839f926217e201fc03f26fe1a4a0c5c39f03150dd61ba8349068e3a621bad17b06a6396a19ac6ff0cae0c9a15bc47308ee1b6a0c2c0d1093e12a40c281e315390aaea8680f2830f01740c342a5811a3ce209ac135176509961d0807c84630aac03e41b586ba0bea0cec1b319cd0616aab8bac829f18441518201190e4822088ccdd181a091c66840ef8b2a190206cc0150ff9018e0b4857880bb1b543678154809b0f6c132400181de01340a782ad00ba000439586d301b206143db81110b563bb40d4819d158e0464031400181de05dc0a782ad00ba4abc0da8eed0196031c08c857f039a322c0eb84a30d9a0004099837500c6485c56341b581de01340d440ef80ba03bc27e8231034203bc03e805d0da6053c30786110c6a0a0c006825f066a03d445b82b70eda263a077c1a1055a053c0268b9f11e64b74077807d146209840658119174e0eaa0c2d21d02322f8a077c2ad173e076c0ef81c7243903660378fc50945018e06380cb009a0ab402e81cd0afe0a94031882b0f6e070c03f8435173e0ae2031c1cd02ee005429381b51b3e504202ec0d9055a4b7402e80ef1dd90176156804d00ba4b740318a7b041a0364673825d08b64cd431486e300fa053c0e6850f03090b9657b8f8880c705dc03182ad05ca2c2c15c4141916e01f2031c4fb01b205dc20a81410266031c3fe82b90eda12542ef879b00c5105606c8eed27d20366156841501b23cba20ac2ad0dc6113c2618414889f05ac06c937e82771bac08840d9855a1b8c099813b089e01340e6814f25ba031c07480d90816112e18c836901a106362028c16827304e422540d9818e1db41568a2f031a0364445444f827e113a2aac4ed00f90aae2aa82aa8b271cc462845919a8232622c4c56311f1160e035807c8aff2b7464345678d9e1b5418f4559875e01f2015c02b0a9234322aac74f14ee45c2155c2ab22d914f60078d0a8a77003c8ed4445888a2b44561828b15f9149e07484e588ce073224ac76d036a125226bc5e500f9131e0bb8ab300de05a409788e2898703645594319863232ba24ac7b7021d0c664ef8319067a0cec72c43199c9a450a16cc18900f9016602c826100b20c6416c8a9286330164243953680b3016426b8a6080b329f402c89ab09ca130ca388a2c80b3139454a8a2d0a4e12845478177092a))))) (q (q (q (ReplayFast.packedGroup 6 0x6be1e584ba8093069c1b080f300c206bc66a8049046106be0d380f306c20d7c2ca81a3035e04bc37b87070c1634ac1c684170ac218b42379360835f4a8c079922f00fa0eac0c48f63035d110601385492591030e2208f23018514ce299837f146914be1a7833d2175136646b80571229087644f821c820f175c08340b7a5ea010c3db80b688d34cd45728baa870712fc297801b07050e862ca84690c760e82234ccc701a2174c2f483a1114e0f2423485d72b320cb2234c8a70792175c20143a18b2a331c395840d0dba23c42e981cb07422eaa216d2db0812171a1d0c0d100fa102424f83a0884715942a94135880a04d214fce6b0e82336a141c8a503d5052e05c87b4821b052c5d1810d14ca3082086c14b174619340868a0d12fa25fc2ab829d077e2d920a5c5dd029619745b98b3304822be20a5c29f182a0a0c60f814b0fa220e4250842c8507098416184230e5611a49688f6719860a0c42f820c88d304345068af905260a7c60a8bcb07f2127c63b429f853e0b84211cc21021a2834326886885c3098468c85950bd10a7e60f814b0fa2307c3918839021a283432684230a35052e391810d141a51cc57c410d8c66052c030810d0f6a307a086c10d09aa193438d851b107a1f4c00f8af8821b04340a5c95d17450436030807d07e6043460c84d9000230840a58d71047e4cf4170894c829700043118c20821b01f40308177021a363c0a582e1053e3082170c28507e6078c02c88fd047e072457c93ed04822cca14fc07d053e043408b8a0d0cbe2d9214fc07d08d2197c5b2829f174605bc2ee429f853e0b8446d465f81fe197c6f2872914ca2e8a32fc28d15f110b6326842c8cbb307c1238af88c9b0fcc03e463380023082311c29515f111a60008a0c87830174157434d869a11a2125c66b049503e607c83c08c3b0d74155441b80c2106a2f4c72b04c219a4676800111e2346430783c9096e17a496d80f28c330a8c439448f8c9a156c247460985464cca300c57306d517760f1805889fb2fd455744699c7e44741a98c5c85530aa41b643cf89fa08d2194c17b1cf504d64e7813482d305a41e7832882e73b340b9907a822b2bdc936868508d204522cbc5970bb317646b985dd116917f62fe960c8bff171439288188bfb387c67f45f783d2078c52a45f580c205822edc6a50e5e4a7a09ac13500f907e629c81f903851616030807089cf012c3d044e59e8e0eb48b9441f8b761e04210841f1211125e03e800380063d3a090d44729560482242c06b09090e2e07a800c81db174c07642ed9ea60bb488a838b21f9117611f844b80c23bb221dc06126fd10d603087b4881701843f743e182ee01849c243d380c22532136c06101e5099e0308f2e846b01844de41d393f6322a098c4e70261053603086de827f250c13341398b2a0be2099c1d30b0904c66ed8e571d29042625091bd26b2048206cc0611461032e200839c818f08d49514061821204cc0bb80c701b203a409880cb2a12018412d84350eda0734205826c821304c40658177023205340e6810d19160422098c0c701b204e43b6813104b601840658177027e016c415816904db0bf4225413f8196050c09f810985fa128a06ccc6f01b2018408480c7193e0ae2084c0d9119601840658177101a0f846439217021206a2133cad705162b12084d2eb04d9036608480cb00c205dc95980d905fa0da209dcabb08ba09041238b40821305dc9598061153206a40639373198a177c15c40d981b2032c49e8a99155e092206cc32b019601840bb81a905f20cac959843a80c325740848a99018e032c0bb80d911b204ec3fe82672522177c030810684cf16542e982668277042407481a5027503662e98405019604240bb81a701b24acc17e892484cf2e9c77582488277031c46c813a8213031c1e9806f021205dc13388d9092e1db42ed80cb05f21ff4196825b01a10f4e0bb88cd04ce0f4c0bb816b09c9099e1e985db021205d40bb87fd2992032c17c826701a217960d1825e87a704fc0a185db01960be41ce426784ce0f4c19645db8ba61022084c10913e51736a528c6d0491172e01282b087df09847b3433f867e39e2072c0e520b103e61f780f88857196c215457f8c7615fa237c14f058d0b6e00d82da825f11bc09744c384aa130a13dd48f0216186413d45c9920210222e3c32b1081111e2238640869b0f6c1a645c38a7218446cf45c19e9e000c2c345b5820237922d5c4ed2b6512162d984848b53174c47945a387fa143a2c2ce5513fa3972287c50f0b09164e2c988031342193a2c9ca3b144a090c5344585963a2b5c1218bb68a1f20ec3af44e997be079c53c443ba7660c621fdccc508950f962748d70821f2364010810f24b50f8629a865514290f262c583e0821f017c087439d873a01f20f0c1552606078434643c787021ccc1c143c195d60fec1f28be6877723f403e42718d3a07bc147827087530d4c0c443018e2e21dc36342f18876248a175c2eb1335092e1a9898282db02a40b08965153205b207bc66f044a092c3d987b901ee1d4c92a9544825f02ac307812e85d71f843aa84da8557158c2a9427397ba07a45c040af842a084c05742499c6201f412490b104e64382124c24921be4924aea4273a1460e4c1d490c305564372124d5d704924384139835b2162148c31e93548493) (ReplayFast.packedGroup 6 0x20e03089f480e70b0c05883e5157e2c9c12080b907be046c157807301062f4ca9686f30f5e021c09240838e5617a41f388f080e70b0c55f800109e60a4c05883e503de03fc12083df00e605ac041807f0eda1bcc05583d517a502b60f681e90abe2c9c39382c304e60f7c55f9295052651cc05887cf07ca08040ff87ad01fe54b429a8539002e02b42088bd3064a126a080c255083102c616181e907be06cc51f838909e602c44c48b2702022f6408b84bb02de2afc94a81ed17be090438e82c90f9e1eb4a23849317a50406161838909e602c40f483df020211b40af82a3157e2f7c38e869b097a2c7c130859688db0b0c1c484f3020207a41ef81b30162262459392f9178a01dc51f81ed157e0904228c6f3088719a45e9438983d20f7c97c8bc505420ce442181bf0d660e245ec807d080603e46dd40b183d22b8c39382c304e60f7c0d98a3f03d2091ca3987cf0f9a1eb4436844327da2c9c2288bdf0f1a1aac15186f90c3202c436e4451848e18942288bd9097607b4449944717a5110e0ad83de882b1eb43ba4411a8924a440c181ab0f8212321ddc26107750f965a181e916b10eee0008259018203441dd81a105f6097c2d7944900e2100c20a43bb80fa030412c80d107ca104400082fb077655441b9c1cb06e60ae2208c419155d0f9603e82590182034417c83e509fa2abc20193ed038e305a1f2c2f90182096403e800101a20eecaa88693057200842ef840309b10eee20489148183096406885d30bf603045fa84008183096406885d50ba623cc48194cd14be17ec1ed8aaf01820ce4208889108860eec4348ea518ed0eee5658b111702555c47f40c184b22abc068858107ca030422183bb07ba2d0a221cb8317c2247c63b43e58b022abc1f28b8317c22f3c2538c7681832abc9ef84430356489c06043e5955e11b45e683e5170111b642d8adf16ae35845924443947e50ba208d3c7036605940b58a3f27a10f765658b111ac22e020abc0ff02ad09669eb93c10e5e096c2ab920f18de0a7412c84e9144e0f7467189f503ce269a1eecb5903ce292a12cc25b04b10e1691a87fc87031ae49af40638a0a4aa4031433d8b5a054c3588504860b43b485c839321910bc61958d490631009e01382f485d334bc66240298052379c0118ea2805300940148dd085bb11cc37142cf8ce23b0a13cd533270e0e041c28f2684ef2b9c5f941f983f20c62108c2c71e7d07e6981827c83e7071c58d41b582322c6a07bc1b50066028c0f9924701ee149c89041f3a23e491c07b41c1996641ea0dad38d0065066e44a827e82db0bec01940fd8bda36f207bc9ff07b9028e05181a10066491c01980a30336068c07b824923a603f434781cb02da193c105907481ef10e423b847308da474c07e91c5038a072c30280f68337066c17e84770346068407e419b99ee068417e92eb00c211b423984770346066c0da926b25fa19f495a86ff26a248dc79f41b58ade11dc347847325d601849b988b30422072c5c3419ba5d634ac347836b13ee2f5482e827909e2497c5f04139a48e1a3a051c033014604e2086c4730be9028e92380a3038a072c00885fb021a066c73e808d092d066e0cd817d0a41066e762808d1c1105f62f685410012213467b8e88821b3fe47fe8ff31ff63f0475c866b0bda10fc3028411021a11cc7fb4139839615d2051c1b5014503de8e991cd23a23cb42089028814700440d38061033604e423b80a325d6330c064804301ee3fd48e291d3239a462416e860502fa07fc61d8277297a245a0bec55b02fa088c84c85bd05d21664299874b0ef62704313821081ef069c09c8cc30192010c0088d2b0ba603dc84c85bd059e070434440f7834e04e423b8cc30192010c0088d2b00c2066c051843903fe03dc7178e811bea39dc730866f19ee24a207bc0f703e6072c0468f1283e7174c24185e5053a2eaa07bc1cb011a3caa051c43926c207cc0da80a31c5e14bc0fc40a381ee37d47fe8fc71fd63fcc337833d014503de1788e77230e472c839833d041603da178c3050cde0bc470d905b067a4c5441284c6860b3a04182892b231d0bc6112866f0416145c49341f39fea09248e291d3239a41d4105822503e613744da41398336174c030801102720be40b0861d19864bac195858d1a564d8464b8f2703f2109c49a850f239a07a450f41f99f9a092486590cf207a0bc485d419b80c20044239813902c2033430e8f63198634ac9b080a5192e110c7e68249219638bc86a903d1b6642ea0b3c1f920da0812019c5f70065025e775929519d900ce2fd8167038e4574019819b0be2025c8af8541039e28fc19581a11ca2332c7f14097833617c485681cb038e43cc16582c5012e2b5a0cdc5b70335188eaa380090f2916de728808d1e06084e0e585568337066c673915d22be15042f88097215a06847f18167038e4074004859d03a2216453382950b6d025e10a821322c2025c7c34033806617de0d38e510c7a31d2019d15d1ca244fc8af808d067e3c0c42a81190ea63e1c89f8e5100660cb446445658ee6519c96c456185aa0afc28945538396071c78444e58492341c2e6866d09c914ae2fb852a89e727d40f489e0897706cc66744438156109c49a85d30b4612ec66b844302661d6c04684528977462483a91c523a63fd410584f28463005400b8cc30085)) (q (ReplayFast.packedGroup 6 0x1f400c80330af20d2c14f408b834e022c1b441e18bae533a036c06d0dfe16b42dd406d811e0e7c0aa846b00da113418e82fb02690116000804502ba263a0dac3410031034618c80d082030dac0808018835f14ac2098ce7266a35844a040ada52210140568d1518d506464e68a1d138608244ed415f865a057a0abc36b07fe0da4038805319aa134c2024139913e28ba06fd5e914cd033e15a81568137529c26840978e6222b201bc5fd041a14ac05f80ce80572ffc07640099c9201f404b8e3900123734015801302720ebc01b4097836a0026724807d001238f4015801302720e4c1cb8e39006f391440f87f718c6390c7208e3b0016392a004c00900ae112c03840098012071c7014009834237c409c8e490056004c2f68541001205f40e8884d1c720b5c25c8e891c7638f41958d488057025c0d38e27034637c42e981391c8632fc0158e4b025e16247208e3b006e0cac1d28223044a48bc7094037803225ec04d402b827232fc08c8dcd1c86025c0d38e27034637c4337864f0416384c06f832b06c20d7c71c8e3b1c9200ac2ad80370fae1cec9218921032208cc72040df8152174c9c782b90aae4cd204bc7b50b2a00642c581a70272046404b8e4b025e25ec341867f039a037c0d781e0812f390c2ca8207034e389c0d185d3003204e4203944919ce082c24f8e13175616f404b41b59b9a126472441398272069c0f98019027207fc0da8e270346174c2ca93612992143a0f9c3f91c7d04e61a68013027239242a081a11be207fc744884d001207cc7014139827206d47098e2720d2392c1058c49002507fe71f85ef1c9106d60da8cbf1c7e392410b813918c607fa09cc34d0271085e65f834d027200e47258cbf002638fc7248257042e389c0d08df102fa01f470183a7038e373212bce43197e004c725866b1c7e39241a6905310a621942f58289003200e422a854115de193c31883a71ece29043018dcd04ae154a0ffc1ff1c8909be30d8c9c84b30cac4bd88b8845315cc17388b900561f6439f87df1c4e390c3389512842b0bc40c4408f8ba6023c425828911e624e42e8832f045200043498a5f0e5a085483e8501115a183c7c2408f811e23ca10ac1cb173e16a20ffc3a300f9004e89b826f042a09bc89b801300fa0ebc9c691308027096401c8e4704de07fc3fb9109103e4494895801300f909661378259226d09be77c81a5226e003c03e42598ab244c2127c8b90031085624c90fa83ff44740498e46834b036466a416f89ca01f20b5c401051105861a982b082bf0d9400c40f781ee0b9c0af8d7d0271057e0d380f31e5a375407b834902be3cd40d1812f1d723cac26d843d08823cca0afcdd501ee0bac0d18eb882730db400c40f781ee03cc7968dd502be3cc41a980f71d4e04e40d08f331d7215042f682b082bf32fc07bcf03248e03dc78180a31e663bc47968f350a8e057c76e866f042a058431788710f76093a0b0c60500223caa0afc0f71e5a3c0c0d381a11baa3cc475c801104963cac4298605087e10da09cc0251ba904162e9938282030cdc0828e61067639f2068c3690031030602b8584815b14b41b18018810f098407982fb0b2a04e2041c06101d610a2039c2611d590066060807304b20f440418101155e2afc0568273162203441248c432aae19f400c8b4304020f740f78b83207a000420384f3113a03fc208401980e609640418273015a040455782492aae037462183d101a206cc0438a3f0d5a239c00c8a88815b0964041827300e6040458880d1157e0eec5c18d6102b62d0a041c26104b201cc0b08b43015a020c0008b8307a21a7403e94e70b55020e12c807302c22d0c0af818302022c4415980d109e603fc041816b03de2b2a041c25902de01cc2798161168603440af8197035606dc2578083170505be0d1815e82d728fc948866916ee2dec03b865101aa1054117416184b203440af8195032e06cc0b581a51ade0ce42cb80f302c22744654416b815a01cc12c80d125f22ddc2e281b3147e057c0ca810116220acc55f8261119619a42cb84f313a22dec58f80bf02de19445c1871909c22df425d8161080632820afc261035209640688073015a2afc0af82bf16860184279888f01fe1c94227415f84c20964068807302be2d0c0d98da482bf09640af84f3157e03442d7858b00e602b46268b830642229c6b9415f84b2034412f8ad88203096408080d0824b06cc5e48338816303fc146844e815b01cc12c8b7e810713d403e4073815a0b0c55f83df03d201cc05883e5024a06ac5b98b2702be020c5ef415f83de0904143826f29d504961618abf01620f940f480ad07be28fc9488989178a2c9c03b8241024a27d40008bdf29ca110a092cb2703de03fc22840b183d202b41618abf07be06cc0588989024902b61ef810103d20b0c55f8273048e0f7c0e78b2702be0f9414381ef1ac2571c5ef87cf0f9600041dd87ad0f7a13cca6d952d1b4e02b46bd81ab147e40ea0afc1e905862afc1ef80b1024b021c14a8bde810f05bc15186ab02b205940af93fd0b4e1b72041c3bb01e501ce1618abf07be01cc054876d05721c1c041945b01622f1c14984f28107095c184407387be01cc0c9850a80e70b0c1ef8abf010e02c41f28b2703de01cc07f8082810f0a14143815f16b101ce13082c3157e2c9c120903900e6) (q (ReplayFast.packedGroup 6 0x25c4dc832b00f22b5c5fa8aad120e4c3c17f8e19159a0dbc03584ef076a0ecc2d8879325f252dc07f8abc80f72b3c05a864f00f64a44a24818301de2b4407a88350f5a037456994af0129037618880dd060d03d604b89b900f22b5c38f82f30eba2b4c56a83111c6d03be0c180971372243425388350f5a21e40c98aad196e52bc15e8adb15a6187c188933f1a5638642949350816b2b2c03c808080f701e4afa8ad680f3025c4dc807b15b61c6c03c8acb05122b3403580f505f6174c619407b816a2b2c03c87210b9e193a03cc0790b9e03b203cc0ef012e26e456684ef0a3620cc95b883110521ffc1128acf15b63bcc4748abd022e1ad403d8a251ab601e42e9836f05fe3d94068407b8baa4f1c25d81b300fe01ec12b92f6829f4be455e4147812e26e20a0cad515ae2b345678c250ffe20c4217410180ae0c3a07ac0f50812178c08040f582362b341ed88dd11be03d45128ce703ce023c112803f0ba62b6c5678291077e23941b78abd15aa055c9d740f581ea046caa886931115040646f83db11ba2b5c0478adb077e2af408d85d31ace04a204bc09701ef01840a34097812e2b2c077806102ee099c142840b09aa0ab456d871b280220c4419882910da040407b8ad10d862b54566881515ae08946c68acf0c6e2af2080c4d5050a1b1c34e82a1157903de13382ad15b601843da8c1081df0fa41fe8acf044a2b5a04bc10104d902565fa8aac81131c9403682850546116c55e408195ae02041fc832b11ba237c67380ef0a3a025441a8831106e023404487ed10f21ef43ff814105fe28fc25981ab03662b3c55e8bf52892025c15a8aad030626e407f80d70e922b6c039864f0aee192c1aa85110ce60b9c2a5822704ea108c377869f0d42071c7a7855d250603dc6a4853c8283050456980dd029e26e40809408829f339c0a08ad30cd2193c3568ad7029e067497c8acf0b8a2744a5e8d36829f2b5c67380ef012a1ab404083f90a3a20c43ff808d06562af406b8adb1b162b3c203877309660dbc1998033029e2b543548f85103e1a120a7cc25159905066738ad706560f8c6c58ace81df0cac2548461094a193c32b8ad104c210842ec82b8812b339c56b808107f20cac04a8acf0812522c17f80ef06ad025e6739449032a0cac08089871b29025604083f90a3a20dc3b188350fda0cac1db8077012a019404b8ad7080e17fc1b7814105ce0d64077c573194d02d62d480730f11025e19583b702d50206390871b0c9e2b6c039c26101020114395840d0db601cc022872b0d1e174c478832b0002102490780330b8e0d24349826481030114395868d0cb21a3c2e9840d0db635cc478832b00021adc039808108720ee4204920f1c3638bc0198e811cfe171c303820b0d2602d407b4081808a1cac20686db00e61a3c2e988f10656000421680f280db011412e80810911011631d804500da025c5cf83c8812f01b431a867f00ba205c0d3863b0b2a0be41d0406d80da0114395826126061b82036c6350c760004395814f0d9e1ed496d82610352485c7e78cc310bd011631a809700da1b3436c872b008a3874039822a808b18d40aa84b700da1b6431d80010b4a03bc0e682fd008a1a4c12240ef81de327a0aac155080a05b20aac6cd06621cac0aa88a30cae18d431d80010a020de40d692eb07d906b621980f280db05b403686cd0db2100c44f81eb200e093a0b6c16d00e634520b6c06d0d9a1b6431d80010e5605b40aa81eb0cae01cc3da92db035a00620b6c635096e01b436686d90c761cac03982e1241e09f45cc801880db1b3431a863b00021cac03684b70ff21ed496d92d105c20c9c0b640a9880a3e5a036c6d90d9a0cc4036872b059901b6366833101e61b3439581550cae19540f5833112b61b6431a863b000202a421992db00e64bac13f82830d9a1cac0aa86570caa07ac198863b0002227403681f885074b345f841ad86560c9c0d640978ff20a0c04b416995220a1c14989d8818f036c06341098e4204220b1c32b02c504b65d4812c820705940b44017802e040a116c06113890386130822c815302a4329409981c2026211ac2850581027e00d809e842b0fc42d5418980c22b62080c1a704aa09841958145000201846cc8997035e0c8c2048100828b00642e98235031213e413080d9028a01846cc893d051201f417e8214831308d418f9227051200640b585d30f320bec130823501b205149eb82f100fa06140c44235861208d218ecb9b162a189415e430980c205dc0e58af085d7142423a847301750b5e11f841905120b5c28781e901e6046403080f70b06272216bc0f3025e021c6768d150646057a164c3a913310ace17d80d083ab31fc0ea8d22853f3b0c26092010cde47ca139cced27650406907810082db483c203816d05ce057a0c5c7310b1e062a12bcaf703424f4a119c70900f908961ff8288843b023475a4217810e0da2104c5e30b66101430085f283ff155c34441e181ba4edc9d641398cd624a2062c0c51d25043e052810e811705ec12d92b280db18d436c8139043a111c1a88318808b0004aa881a7011e071c0d0807100a6015c022806d0dee1bd439586d309a216b497e942f0246323440981f280db069c0e5806c808b00040388057008a023c0e58b9f18c6022a01bc03719cd022e0d381f303c2022a0f9c409241e) (ReplayFast.packedGroup 6 0x3c97a8023094600a42828509013602ea014c0d9087607142f040238512001c9eb85d301a203b403e94cd044a002c1fd81a9001e4bd452f8cc1039a008c205809901ba11f416885dd022d008e1088f3f10924a5461d92fd078d003e112806101060bac05d8887129e09e2005c255156e482407182e91986039c6aa82e4800f174ca668a5f05120f6c00185e305f60cac112807d001e0a6c3c488f30bf21c5400580071532482405c8255279a00440868223279a4bac0f682c7099e245c167851f0c9e140c42b851b0f7620d441887a31052086c12681e315562a8c54584e31361001e14483db05f60bf400582230ba6003c3c485f911e60a6c03e835b044a0caca668a5f004608fc0d08c7b000e01e47b584ed120a23f466682851f1607f411e81670399008e00585d305f6003c3c488f314be03cc91592eb1d5a013c0088b5c800f000c2f180071e82008c2df83991d7637647a285410ef9008e0018023075e00aa003c0030bc6207c2398471000e16fc011802920063a3c8fe85430ef900a6014808d1bf100a62a0817d0efa3832011cebb1e8a05f476340078ba628e400185e3188e150c2be884d248600a410c8023038a001c8018e8f2332047c81940299d5600f47d8402380121df47ed400b85f6008c002c04f000a002c10f8f4a80170a24027800508160d6c2e994cd285e003c3c488f3053601f4112832b0006178c2a0800b1bb603141cd857d1ce221342df9253039a383caa982ae801715040059247002202341d882a5128a3c5a005c0f303421cf4046802502c23af2002c28905fa10e403e835b044a0cac00185e308e23ab440f847303420014014839b011a04b40058df71cda05f42df8e0a825b37cc72f817d0b7e381a005c5412a7a002c241884d030237fa014c0291ba237246f081391bad00a62a0862100520cfc060885512223aa2014ceb700520582060c33f24ae37a2002c0030182023478d8eb11e7a001476040c19cd23a746fe81391d0d013e14482fd00fa0d6c112832b0006174c2f18f4108e23ab440f8473034228e400381f48057023474740078a82302442680071d763aac2e58dd8800f0e6c04689931d223a0c2df80071c19008e17d85d3001e1e24479829b14be135420589171876008c0e68fa91eca132c00892f4804707147b7401b9156026a001c01b04c2000a007c18b05f9000e01182250036174c03e800f0056000c06085bf0342053c027808d1bf638442ce84e68183003c03e85d30056000c0468d3c80570a24011800f06b604c400d400f80fa174c01182890036003c01f802b038e0684096400f8ba6003c0a38f4e801f174c14d80ed00fa297c01182250036003c2df802b039a161c0d092f701ba03042ce8ec9075a408206ec4c50c8a0844a998ca4818301f40078587013208942df85e3017614240a1848b00b226547508fe703a2408204cc225097e0e0c05d84fe8057008c11285bf0ba60a6c076801b03964afc16980c100265594a9980bb088a116425f848a80470bec011402785e217ea011c07d0ba617ec013801905e2003a00dc01b0032079403e85d302aa003c01180d10a4a0d02013c0190ba647e417d837480470bec00dc02704da08942e9807d02aa003c2df801b00ca07341d7802b05fa013c04c83351d2647cc81a829b00461e1c2ce82af01ba1d3204ccead0057009c136807d02aa006c2e9800f065e0a2411281e5099203449ba8cd300560e2c430817f0132222a013c32f1835006e2e9801b0c7a3b9200dc027000205e42e9807d02aa003c197845d0312072c5c9922b00c24f841f083d30282006c213864508620f0a013c2250ba601f40aa800f0b7e0cac66a80031e1607346ee85c1005614240c5829b0a923b2415785050a12282c4308263095a10e41638f3b004e3d4430287d724a620241b381b082ab0a242e990eb0056053c7a7826903960e2c14d801308ba17e46b382d4829f174c0a3c08d1d3105069f082fc8263174c0e58013011e04c406c93d70a2904c62e981cb038e06840d2812d801e467c81b91bf1a52401208bcba525fa185a07ac5250fee039e1e280f5130a49ac1af9375046e337c331832b080a0aa409680e707ee1e2418140e7878a10142f1898524d6039c66f84810ade1cb416388c5022e0f4c13b829f00fa0eac098858719b2185424a885506fe209c2d084390955045e680807c81eb0f144c2926b06be4dd411b826f01e503be77380b51dae3b946a6852281bb494c62a40b59c6a03cc05a8e2902324e346e585591c6502d631e82e7178601f204bced50ab2428204ac5d70b590226022868e8103021c68a407b808a3d9a03bc0971372020456884eb00f22b5c03d85c507d601dc39287f505fe159405a83b7159a10141b5857305fa1fcc1c98032810302d404084d500f60edc03c8ad70b8a0fac03b8acd028213dc56d87250a361fd441b82ff10ce0822040c09713722b3403d83b700f2050456b83eb080a079c27791d7144a15942d9836f010217b456d841d0af22b2c1778cc880f701e456b807b07ea2b3203dcacf00f601e4673814700f22b5c044807915ae2b6c5668485029d01ee05a807b159e08fc3278097137202545698311267e34ac383865b07b203cc64e801119aa2b341d5806b09de19bc4698f4c812b193c03c8ce700f22b5c38f82f3094220d4419881b0ff6)))) (q (q (ReplayFast.packedGroup 6 0x565c15c40278006003401186390bb6339c2fe828d0a55008600b81cb038e000434987c72aa2335403e801b023214d42a6830b040a00fc1768027000601f421c802d003203e40b18020805b000c03e84390656273c0198579015200b42a282f50fae1f64929873f0afa13ec81581c1235100fe00180012aa214d47878cd506161a4c3e3806d05f616341b5804d0ade0c5c2bc81ff2232329cab5805280570db40da40278ac6057a011c6a5126d005e0e580170046024c00440238046046490480170096006c21c81c7039618f40d381a1002600240138557007e19ecaa88980804f000c015807d0396006c21c804b002e18f40d08009034e004c02a85b3038e015c161802700c63f647e9839311763f5c1e28fd480c72204311901680af005c0e58009034e004c0d0804b003610e40e3806f007f000c55a81af10ea43fc4408fe08057005c03e804b0036072c01f802b00ae084c09d405799ca03c427c8cd48057000c01f801b039606842ab867b0056104a01fc03f034201e201fc003002e01f402581cb007e104c09d810119c900fe00b807d0096071c0e5803f08c631bc0068057067a018a03cc0170096072c03c807d00fe33942ab813a80ff000c02b8ca308c6104a03cc0030396012c00d8439038e069c2ab841300df4a440134055847622047ef40178396155c00b4027800601f44e78405257e008601987410a7622046e24017800601e4037807d0036071c01380552522005c01088a9139e10140428127010604fc03f808983d201da041c003026e020c04482c5050e07a46d4408980062ee45da83710ac9021627c84250999020e0018b5303d22dc203fc00312860a54276828f0b662d1c8eb856509f20dc45a640558006339c02a8412804f01e4037804b0036071c0e5956509be09eca47810b004e502c5f5853f0e021bfc465800319ce01f408c8ab5058e02bc18281a7034207cc2b8831b08fe0c4c0428021027a0ef203cc003039601c410982d5037e144a025c04b0006071c0e581190aae482407993b70f6a21d44c781ae80ab0a3c295404b8396155c0254053a3a23fd431190288097012c17d83ef0006071c0e58119001a482406c81af2aa21a4c6b3899d108e080a027c119197d012e0e381190096069c0d18da48097071c00b811905f6012c1b58bf7038e4a4400d85af03b6015420f95b68097000c9488404807b000c202401b838e072c08c803d003601bc17e800300023c7426f86430c8a183c431853703f6012c49d81a30159012e00184130a5608346738941051e07bc01c90430892411a00dc03d038e072c08c807119aa014c027801b00da012c320860f0c1a2fc400186e125be48d401b401b9e3a32c416a85090035013e66a807d05fa00f40e381cb05da054c00185090a02166c36684052aa21a4c7c280952a72183c25b8394809701b4372403f8cf20684165403d804603dc0e581190aae18f40d080290057097c0384029800617f4106933501a6339a013c27b024a502c0cb853e804704643da401b840e19143978746801f0ab4036400b8d1e0224981850900361412003c8fb021d0016004834f068a43da001c003000a174c17e800b000a071c0e585d314be001c03880530502023c195800f05aa1cd4094400f800a000c17e81cb0ba622e2003c0f70009000e00281190ba6001413487890bf20a6c003808f14be000c0e581c701e6068400780d925ea33546b384d105aa245c80d8fdd02fa44ca007c0050396001c06c8289000a023c2e982fb007e055a005c2a90031001e00285d30552001c0a2800504d200642e987890bf20a6c04781cb00e23e2c6474007851205ac00c800504d21e2404785d314be07940e39291000e0f14662856f0b22025429f82c7260207ec23f856900de1412003c0050396174c2988d8708ba01c2002c0070baa002c0d09265031e01fc61a85d3000e002c0d085d505724bdc0e2926502ca08b40c79449000a1d5c00780ab0a1225bc251400f800e002c0d0895e8017001400385d30baa07940c7800b19a6330c215885e80170014007816a800b008c00382fb05fa009c2e9875714be4f8400589170009008e01180278fee0a22011c5d3299a068463d800725ee06dc29f926502ba17540c782bf175204143ab8c6111c6094c008945b0a0d002e07980d125d600449c684ce800f001ca6f85d3193e0984003c02705120f6c0118029047e002c0038c77050a00ac0e64027807a07342e9878911e60a6c14483db004600a401382af050a001c03c836f047e17e438a800b14be05140308177044a4af428e81491062135406e80990ffe04741e18d1b0ec22e92013c03d039a008c2e98289000e0a6c3c488f300520f6c03c836f047e17e438a800b0542147441a883110f21ffc12a804b044a009c00c404b9a36279418e941d0b3e29a201ec007005200ae2e9828919820342014c00700160b62011c5d30536079400580070512174c06883fb001e31ac07382d8801f174c0688289000608941e28019059201f2005c5d3299a49cc2e985e3000e4f5ca66828907b6000c3c480ed0bf21c540058019030a0d4c1a3837518664bf41f08c450a82253c2b6866b0a06569c0e282af1c0a098c02581b10f16494c39f88590af603f493f85510a9e0e04442400b81da174c00380d127ae533452f8289044a01f400583fb0352) (q (ReplayFast.packedGroup 6 0x14c02c805b079e018a02dc083013a0144013801d0e52091ca3987d110720a4c02980590a361d7463b84d50042128447a88d50125014e028802700a6018c03c808300e6098403d801880a70144000802680a31adc052805100b61adc029808100320fe4904801d00c602e46c9806b007d0206028805b0cb2095435b804f05b6038c0298063052e485c2de859507de1ed410b861f01720204171802101ea045406640518446026c028801e81371adc05280190d6e014c03183f910d2090400e40539196013a028c59504c2085c66281a8809f03c407e80a1020e013c028805300c602741df404f81e2028404d804f1349026e34e828b0135041e21a80a481e3121c06bca65014b029406b40a181e2295c050812881e3121c09440d7803e2aaa069c47705b9005600a81b90f8d032e53280ac814b028400f8a6b03d2009a050c01f14ca25744d981f714b203fc390825b29920a146f28a8680f3129c9dc401f803e257403c80ac813b0fcc01f4079803e257404e801f0d6e0254069801d01e2091c03c8c76813b007c1fe809d014205dc030801d1ec223fc06e40a192ba007a04ec4a700b212d403cc3e10189007e00f89b100f2029404e883310da20c4031871b03ee022c2ab89a3135a0a1432480a0814b018c179808b135901e670f8062803f01f41f9806b110a035c419883d10da1f4c00f8079015a07dc52b40798b6613c4052401f810601e400e801f03ee0252027c3fd009d0246048859501ed024607b83db198609b4073809103923354948800d24b502461ed80e701961de40e2826d0346426408f8cc720be0ca41bd8505122e0242065c3db01e6330c13680e7018e041c1be837919aa032c4b4807c818f0bec2ca80c7034e0d741b0810f198e0a741738cc301e64a74051801104a6516c6ac80e6821f0bec06381a706c2043c0e58778821f0bec1b081a701e6031c17380a3198616541ae8111023e0f5c383845e818f0bec2ca82fb05fa068c0a081a706ba32fc92384730dc6532466182310192010c0cf825f018e04b2078c027052a0252021c0c9008503860468ee281971dbc41040a586ee007204ec6250039026e10a807c80e327bc57289e8809f338c00e404d84860af200ec071019601340f38071003a299451b401d92ba155c14e8071009e013407881e7133e288c278801c811318e442f4071809a01c4044401da5b220cc43692b710621ef4392812b1ed200741358aa500d2027450487690f1d01c60bd93c104b60e12027c0710136013c21c804d12ba267c9ca89b7090e299432789c7137e1a7497f8285299208fc12895828137079c026404f809e193c243807080ef06cc0a0404f80e22994027807180ee07a4026404f8872046c28484a70cce13ac026807d009e16cc09f404f81e22bcc0358557050a0a74ae98ac8809b03c40708077021e01c408c804f009a0a74153809b077e029208cc0e10aae01da087c0e114ca01da070c2c30e5203840388001014a043c057845b0135043e151814481c30b0c07080a5028e0a140a2811881c30b0c06580e1009e013443483bf047e044c04d810f27d9051e16180e100c205dc2aa8d71047e4e8c08940e1858603840654145821e0502050c69d29d2179c3624031941e00c40504143879656da0a0c017039904fe3228c11240504f629f837d007a32d209cc2a3053a04c209bc1a704d9000e0018190826b000c0ff413180062ad2096c003035d00de001803681bf000c06f4129800614aa093c00308d104960018560823f000c2d14119800604fa088c0030221045e001818c8227000c28740e180060382087c0030339042e00185fc820b000c775410380062daa080c0030b9103f6001841281f3000c5d340f78006483a078c0030b7103b6001851281cf000c4e740dd8006250206cc0030419034e00195f08197000c67340c580061a2205dc003175502be00195b0815b000c99a40a980061cda052c0031385026e0018ac48133000c5b740958006299a049c0031535023e0018b68810b000c59b408380062a9a03fc003161d01e60018a5480e3000c584406f8006309a031c003135d016e0018a4280af000c59e405380062342028c003119d013e00188ec809b000c477404b8006102201fc003150500ee0018c288067000c59f402d80062dc2013c0031551008e0018c2e8043000c550401b829a069c00d924701a1006e0978061003603a4075825504b60984917863f04a61914a99860d08ea008c01094c3070d0086030801b01d203ac12d8255245e098431f860d0046191423a84392a66094c0d381a105aa0abc83c8259039a004c00481c300aa148c0e780208047119c0898c06804317b42a08ccb1fa5006e00d8027005a18e425b802101d203ac410817508ce017c0e680230ad60172016c00308ea11dc18a84090739009e001801b08ea11dc06584051839008600d803b000611d423b882111f6016c09a401b808a018420785f5019a05444978ac701d6096c05380a5280e1a9430492c302060f04ac44017800600840e5801700da0004aa8802d001a071c34987c700e2014466a807d00362dac20284091b0e0c4418981ff004e3c12010c003002e0004aa8802d039601b400681c70d261f1c038805119aa006c01080270046496c31c85db139e013c6f59334805b005c1b9801a804f01b400080271e1e) (ReplayFast.packedGroup 6 0x43497e80cd014e4ccc016400d804a001e17380eb01d2006c0d0801d002e0a140e280a30126003404f8073003e0a8c00380d119ea01ea00fc0d90179005600980eb01d2006c0d0801d002e00540a08467003e008c0928a2f0052027c14680d10d5600ac2fa819a805703a441086eb023900a600d8017016202ec05780c9015607a44f38453011a04ca011c02b09ad007e00a8141002603ac074801b0172068400e938d0dc60494011801f013d008e1ad84670106208417e401587b6004c00d80b90342007400b8285038a024c04f8073002a007c151872101a233d407f807b1b02135425184790166012a00fc3db013203641108b050f49005600683db06b60044695802301d9004e0d0801d002e4edc97a8013183a00540a080250052007c017809f006252043048036806311c403e80c5018500be0d0801700de02c40508089085600b658d80af02d2009c65340298dc628bc12e80690052119427b807d25fa322c06e838e804b068400b812516350056009836b25ea4edc0d08255003a005c0e28067001a01fc00a803f08de0174151856b0c16034433281ef00fa07840738172802b01cc03f809f003a005c014807d002a0a8c06884ef03de048403a81e10cfa039c1008172802b01cc04f809901b2507403c81e101ce3fb2009d3b70342095400e83db002a0da401680470c3e004c06783110079004e00a8369003a09540d0802d002e4edc023802f0c3e0f6c195806f01620284044842b002602bc0b481e9004e01c405f9366802700240098039004a00c410e402f8c3e05041ed81a1002e0cac09286452a6602a40048013007210e4409838d004a015406781430a8200c40178fd2808f050400b832b008e04943718a2f00d200a423e807d0a521982023c8c50012004c01c8afb004a01542f682b11d6a1f7c7e9402da5ea4edc0e28067001a00b401f804d00ed00b6039807f0c96003414292f5005211fc23e84d509224a541c88f3f055e026406c86950d660c044098078802b0f6c9db81a106b6344403580150c3e007c69580cf00de028430880b6802b0504195802d024a294451786f50fd201a404d8014805b002400980391b8600945d780470eaa215c604802c80d74edc0d081c500ce01cc04f800d05ce0f6c9db807d0e42040c277836f0a3620cc3fd806b076501360e2803f0ace0132078c1c51e7e1c0402f40ed80e6033c314807a80ef1b5420b400f80ee003a044c089001d038e0e781388053073c01440df85ae003a06ec1cf026903660e7813081af073c0964037839e00da06ac419001d03460e78128819f073c09340cb839e0e82062c1cf03a502ee15c800e8163056c00740ad846a003a052c2bf001d028612f800e813f073c085409d839e041204dc1cf181502660e780fc812f073c07c409583ae003a049c9d5001d023e0e780ec811716bc007408596e6003a041c6ad001d0206a24800e80ff073c06e400d839e003203dc1cf01b101e60e780c480eb073c05d4073839e02b2037c85f001d01a60ef800e80cf07640074065832a003a031d235001d017e0ee800e80b7177c00740598326003a02bc821037a41f2029c5030a2a00cc2e64051812e4292027ced5002642941149094805f0cac0178315022e0b7a010c4d50041012e025817480470d6c064803d020223ec0118174809b1b64022847b20fa12440c385d70079012e1e6803c807f4bec157402b81a23304015403b8656012c1a040358096057a019c1d5075e0a7a016cfdf2276092c8964027893a129c777402380be010a003c2e70146039c375800680430abca618916803f048c0228ae0800705ec9e08385000500561b5810306d1000e007929d003a05ec0f8808b03ee121c4ae800303ce01d400a8023005a00ec01980ff03de090c3794015802a0264037805701fe09c406a80cf0f8500562788625002a023c03f8243021100563128d6112e212840424003a53a079c001400f801e005414280f1012a1c9400f80a5055a0a8c4d2845b0141007e00780f104c2007c535807b00e6296a00fc14b001e03c404a83fd002a1adc02782a1134a00746c98edb00f9005600a801f040e008400a800f012a0ff403286b7009e007c00e88cb134a052c6c94021802a007c007820704c2106c4d2802100b2003c04a801d053218ac1194021802a007c35b804f04c20c3401080270cb2038c97588990501009e00a801f040e003c51d82610d6e013c186802103da106c4d2809507fa500c41992b7106a1eb440d84f11186007414c80fb252a33b453180d50ca208bc0138035093e296c41783ee806b035477a930f091e019c0348612804f005400e8299001e13c435b80df22650086658827f02b21ff200ac00f002a03c4535801d012a1c9405080010162269200ac00f004229ac036800f0196009c02c84a7003a18a404a8b4b106a21e40268a3b002a130c12a81410376027c0b38d9e804f003c00e806d019602541fe80351476164c325803f14b6009c53180c5024e3e9417980d50bda20d489687ad041e213a01fc57718c900d60a081bb0d56095426180db20fa097436e823901c630f2013c6ab0cfa4d2483680348043081c06b400f83d201440138729003a014c02c805b001e01b42bf8063050a00842da803e80b70144013872900b60a1415182ad0142018c07f8de5007d016e0288027003a))) (q (ReplayFast.packedGroup 5 0x21c0d4880d0f6a0c6409782728007021c00181a3000e1ed422580b900da121c092809f01320024002808d19d1001e00181a30b7a162c0438017090e071409b87b525d6001c022922f19520aba003c1370196121c20692eb038a16f479f929519da01d424f95da8007000404381a9101a0c643da812f0e0900060008007000500060058001000e16540d18141001a03cc6618011013a01bc050800f0856047c06f835f0092010c49a401181b60aec5cb400f800e0004005801d002e16540d1800d01e6330c05c844b01aa01a40078113145e05c452281e9027600244e4808d1b25003e00380d5001e516a006c001000e002c00e858d028216540d180170896031c05a80f30492330c00681250022234c00980dd012e039402b401380021654007808b014202240b48781004d0046371825d145e01a406e82f7012d003685288bf212a36bc286400b8002002c0e281a3000e16542b980911986019c039800d013a2adc06d89470c8e2e5c03c80e318b100360058001034607140038cc300ce4bac136801d002e165405a8249001a0a8c03c8a4701a201fca2d81ef011a3b2a006c03f01b240540e88fd0801703cc003c1a700030004001825b00030004003808700c200343478017025e085c68a81a919da01044c2800b094500361308000800f1ed4000c00701720034000823f00c2007400b809d00e6027c39080110bea025c03d8d9f0c5213ac5638e9123f614642e687df03a90046000823f0352003404e8199098601cc00b800710420044009812f08ea11dc2e1926b027a128a009c5cd02de01f4239803280230004006809d047e06a40038079002a0044935400d800e000411f8061035201646618113002e01bc006840f085624d46a9808d19063d12006c001047e001c661806f002e06a403280610192208433e80bb012a2fe403187070e02016c4608141002211cc15b868b055d001e9cf8001802e001c05a81a90026006c000800d019a092466180ab012e01bc69d8779011a3b947738edf01823b641ad898501dd006e0098007002e003403085f504924bac6618097015a03c43ed4013800e06a407982491986004c00a84770035005607980c9002e0db41b48615002a071404a81bd1026037200dc01108e6034c2589351038a017c97e80788027001c07981a9002e004c097847508ee54cc251836d06d20d0c4c24013800e03cc06493e10352005c009836d06d200540e28095011e013a00ad2eb08ae00f2009c0b5002211cc029805100420382006c0f3000f068412a8017000e05dc03080011b1a238c06b80a0800f007400b80130036005460e8011000e0034371825d01a6) (q (ReplayFast.packedGroup 1 0x400c82610006021c1248017016a0d240468ed6800700042438003010a007400281a30102029407b80f328b6330c200806701be071491040058002) (ReplayFast.packedGroup 0 0x14063800300020aac01a400580020acc001800100320aac17d803a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35706 : (runProg 6 (evenMask 217) (s35706,get4 s35706 0) p35706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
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
  intro h8 h24 h48 h68 h72 h76 h82 h84 h86 h88 h90 h102 h108 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u48 (R u15 (R u8 Z767 8) 15) 48)
  have u18 := (R u82 Z864 82)
  have u66 := (R u86 (R u84 (R u82 Z902 82) 84) 86)
  have u114 := (R u86 (R u84 (R u82 Z903 82) 84) 86)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35706 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R Z7389 u108 108),(R u1 Z4 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5162 u102 102),Z7850,(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z5814 u102 102),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6780 u68 68),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,Z7619,(R u79 Z344 79)⟩,⟨Z1497,(R Z5476 u102 102),Z1497,Z1497⟩,⟨Z2189,(R Z6084 u108 108),Z2189,Z2189⟩,⟨Z3101,(R Z6868 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z622 15),Z4427,Z7697,(R u15 Z622 15)⟩,⟨Z1770,(R Z5578 u90 90),Z1770,Z1770⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6332 u108 108),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3254 127),Z6993,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4664,(R Z7771 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),Z5715,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2672 u20 20),(R Z6612 u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3501,(R Z7126 u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3725,Z7450,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1314 u18 18),(R Z5418 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2113,Z5851,Z2113,Z2113⟩,⟨Z2969,(R Z6814 u68 68),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z421 1),Z4140,Z7639,(R u1 Z421 1)⟩,⟨(R u86 Z1534 86),Z5500,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u48 Z2248 48),Z6132,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3139 63),Z6891,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z690,Z4492,Z7717,Z690⟩,⟨Z1812,Z5607,Z1812,Z1812⟩,⟨(R u49 Z2510 49),Z6438,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7011 u108 108),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u84 (R u82 Z998 82) 84),Z5089,Z7795,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1937,Z5733,Z1937,Z1937⟩,⟨(R u49 Z2719 49),Z6670,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3563,Z7154,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,Z7577,(R u65 Z130 65)⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨Z2140,(R Z5978 u68 68),Z2140,Z2140⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6833 u68 68),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R Z481 u12 12),Z4325,Z7660,(R Z481 u12 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5523 u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2327,Z6242,Z2327,Z2327⟩,⟨Z3197,(R Z6930 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z715,Z4545,(R Z7736 u108 108),Z715⟩,⟨Z1829,Z5652,Z1829,Z1829⟩,⟨(R u49 Z2542 49),(R Z6514 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3321,(R Z7027 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z1065,(R Z5110 u90 90),Z7816,Z1065⟩,⟨(R Z2001 u47 47),(R Z5759 u102 102),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,Z6706,Z2806,Z2806⟩,⟨Z3593,Z7300,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3816,Z7601,(R u65 Z239 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5457,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2158,Z6032,Z2158,Z2158⟩,⟨(R u127 Z3062 127),(R Z6849 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4380 u90 90),(R (R Z7680 u108 108) u118 118),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5545 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2355,Z6284,Z2355,Z2355⟩,⟨(R Z3227 u118 118),(R Z6977 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4596 u102 102),Z7753,(R u79 Z746 79)⟩,⟨Z1856,(R Z5678 u102 102),Z1856,Z1856⟩,⟨(R u113 Z2622 113),Z6558,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,Z7098,Z3380,Z3380⟩⟩,⟨⟨Z1181,Z5138,(R Z7833 u108 108),Z1181⟩,⟨(R u48 Z2035 48),Z5788,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2855,(R Z6730 u68 68),Z2855,Z2855⟩,⟨Z3641,Z7352,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3697,(R Z7418 u108 108),(R u1 Z8 1)⟩,⟨Z1289,Z5170,Z1289,Z1289⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),Z5823,(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u49 Z2932 49),(R Z6786 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3875,(R Z7624 u108 108),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1503,Z5485,Z1503,Z1503⟩,⟨Z2203,(R Z6094 u118 118),Z2203,Z2203⟩,⟨(R Z3118 u108 108),(R Z6873 u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4444,Z7702,(R u79 Z646 79)⟩,⟨Z1786,(R Z5585 u90 90),Z1786,Z1786⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6342 u118 118),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3258 127),Z6997,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z937,Z4684,(R Z7777 u108 108),Z937⟩,⟨Z1923,(R Z5719 u102 102),Z1923,Z1923⟩,⟨(R u84 Z2680 84),(R Z6624 u118 118),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3517,Z7131,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7469 u108 108),(R u1 Z40 1)⟩,⟨Z1363,(R (R Z5422 u90 90) u102 102),Z1363,Z1363⟩,⟨Z2122,Z5861,Z2122,Z2122⟩,⟨Z2981,(R Z6819 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z440 65),Z4160,Z7643,(R u65 Z440 65)⟩,⟨(R u86 Z1541 86),Z5507,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u48 Z2259 48),Z6148,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3153 127),Z6895,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4512,(R Z7723 u108 108),(R Z694 u16 16)⟩,⟨Z1817,Z5615,Z1817,Z1817⟩,⟨(R u49 Z2518 49),Z6448,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7015,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R (R u84 (R Z1021 u68 68) 84) u88 88),(R Z5093 u102 102),(R Z7801 u118 118),(R (R u84 (R Z1021 u68 68) 84) u88 88)⟩,⟨Z1941,Z5738,Z1941,Z1941⟩,⟨(R u113 Z2744 113),(R Z6678 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R Z7158 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z194,Z3774,(R Z7583 u108 108),Z194⟩,⟨(R Z1416 u20 20),Z5443,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2145,(R Z5992 u68 68),Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R (R Z6837 u68 68) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4336 u102 102),Z7666,(R u76 Z489 76)⟩,⟨(R Z1629 u16 16),(R Z5531 u90 90),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2339,Z6254,Z2339,Z2339⟩,⟨Z3201,Z6943,Z3201,Z3201⟩⟩,⟨⟨Z719,Z4551,Z7741,Z719⟩,⟨Z1833,Z5656,Z1833,Z1833⟩,⟨(R u49 Z2547 49),Z6524,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3327,Z7031,Z3327,Z3327⟩⟩,⟨⟨(R u86 Z1110 86),Z5116,Z7820,(R u86 Z1110 86)⟩,⟨Z2007,Z5768,Z2007,Z2007⟩,⟨(R u63 Z2823 63),(R Z6715 u68 68),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3613,Z7331,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u8 Z258 8),Z3830,Z7606,(R u8 Z258 8)⟩,⟨Z1466,Z5462,Z1466,Z1466⟩,⟨Z2169,Z6044,Z2169,Z2169⟩,⟨Z3080,(R (R Z6854 u68 68) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z594 76),(R Z4396 u90 90),Z7684,(R u76 Z594 76)⟩,⟨Z1723,(R (R Z5552 u90 90) u102 102),Z1723,Z1723⟩,⟨(R u48 Z2360 48),Z6292,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3233 63),Z6981,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4604 u102 102),(R Z7757 u118 118),(R u79 Z750 79)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5695,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u113 Z2633 113),Z6566,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,Z7103,Z3418,Z3418⟩⟩,⟨⟨(R u24 (R u8 Z1202 8) 24),Z5142,Z7837,(R u24 (R u8 Z1202 8) 24)⟩,⟨(R u48 (R u8 Z2039 8) 48),(R Z5794 u102 102),(R u48 (R u8 Z2039 8) 48),(R u48 (R u8 Z2039 8) 48)⟩,⟨Z2870,(R Z6742 u68 68),Z2870,Z2870⟩,⟨Z3649,(R Z7360 u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3704,(R Z7429 u108 108),(R u1 Z15 1)⟩,⟨Z1298,Z5177,Z1298,Z1298⟩,⟨Z2095,Z5837,Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R Z6790 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3880,Z7631,(R u24 (R u8 Z369 8) 24)⟩,⟨Z1510,Z5489,Z1510,Z1510⟩,⟨Z2229,Z6106,Z2229,Z2229⟩,⟨(R Z3122 u108 108),(R (R Z6877 u68 68) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4468,Z7708,(R u79 Z657 79)⟩,⟨Z1796,Z5598,Z1796,Z1796⟩,⟨(R u48 Z2465 48),Z6410,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u127 Z3262 127),Z7001,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z941 u20 20),Z4704,(R Z7782 u108 108),(R Z941 u20 20)⟩,⟨Z1929,(R Z5724 u102 102),Z1929,Z1929⟩,⟨(R u84 Z2691 84),Z6638,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3525,Z7136,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R Z7479 u108 108),(R u1 Z91 1)⟩,⟨Z1371,(R Z5426 u90 90),Z1371,Z1371⟩,⟨Z2131,Z5878,Z2131,Z2131⟩,⟨Z2989,(R (R Z6824 u68 68) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z449 65),Z4180,(R Z7647 u108 108),(R u65 Z449 65)⟩,⟨Z1553,(R (R Z5512 u90 90) u102 102),Z1553,Z1553⟩,⟨Z2303,Z6158,Z2303,Z2303⟩,⟨(R u127 Z3164 127),(R Z6899 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z703,Z4525,Z7727,Z703⟩,⟨Z1821,(R Z5624 u102 102),Z1821,Z1821⟩,⟨(R u49 Z2524 49),(R Z6476 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z7019,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z1048 u22 22),Z5100,(R Z7806 u118 118),(R Z1048 u22 22)⟩,⟨Z1945,Z5744,Z1945,Z1945⟩,⟨Z2765,(R Z6686 u108 108),Z2765,Z2765⟩,⟨Z3579,(R (R Z7165 u108 108) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3795,Z7590,(R u65 Z221 65)⟩,⟨(R u76 Z1426 76),Z5448,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2150,(R Z6016 u68 68),Z2150,Z2150⟩,⟨(R u63 Z3037 63),(R Z6841 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4359,Z7670,(R u15 Z524 15)⟩,⟨(R Z1656 u88 88),(R Z5535 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2345,Z6262,Z2345,Z2345⟩,⟨Z3213,Z6968,Z3213,Z3213⟩⟩,⟨⟨Z723,Z4564,Z7745,Z723⟩,⟨Z1837,Z5661,Z1837,Z1837⟩,⟨(R u49 Z2596 49),Z6532,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,Z7035,Z3355,Z3355⟩⟩,⟨⟨(R u24 Z1130 24),Z5126,(R (R Z7825 u108 108) u118 118),(R u24 Z1130 24)⟩,⟨Z2024,Z5774,Z2024,Z2024⟩,⟨(R u127 Z2837 127),(R Z6722 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3618,Z7342,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z3849,Z7611,(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1470,Z5467,Z1470,Z1470⟩,⟨Z2179,Z6060,Z2179,Z2179⟩,⟨Z3091,(R Z6859 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4412 u90 90),Z7689,(R (R u76 Z614 76) u108 108)⟩,⟨Z1734,(R (R Z5557 u90 90) u102 102),Z1734,Z1734⟩,⟨(R u48 Z2364 48),Z6308,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3241 63),Z6985,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4624,(R (R Z7761 u108 108) u118 118),(R u79 Z754 79)⟩,⟨Z1873,Z5706,Z1873,Z1873⟩,⟨Z2645,(R Z6584 u108 108),Z2645,Z2645⟩,⟨Z3456,Z7118,Z3456,Z3456⟩⟩,⟨⟨Z1248,Z5147,(R Z7842 u118 118),Z1248⟩,⟨(R u48 Z2044 48),(R Z5800 u102 102),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u24 Z2878 24),(R Z6768 u68 68),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3661,Z7374,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,Z7437,(R u65 Z27 65)⟩,⟨Z1307,Z5186,Z1307,Z1307⟩,⟨Z2107,Z5844,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6810 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,Z7635,(R u1 Z408 1)⟩,⟨Z1519,Z5494,Z1519,Z1519⟩,⟨(R Z2240 u108 108),Z6120,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3126 63),(R (R Z6881 u68 68) u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z669,Z4476,(R Z7713 u108 108),Z669⟩,⟨Z1800,Z5602,Z1800,Z1800⟩,⟨(R u48 (R (R Z2477 u16 16) u47 47) 48),(R Z6430 u108 108),(R u48 (R (R Z2477 u16 16) u47 47) 48),(R u48 (R (R Z2477 u16 16) u47 47) 48)⟩,⟨(R u63 Z3266 63),Z7006,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u84 Z951 84),Z4728,(R (R Z7789 u108 108) u118 118),(R u84 Z951 84)⟩,⟨Z1933,Z5729,Z1933,Z1933⟩,⟨Z2700,(R Z6656 u108 108),Z2700,Z2700⟩,⟨Z3553,(R Z7147 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,Z7567,(R u65 Z126 65)⟩,⟨Z1390,Z5431,Z1390,Z1390⟩,⟨Z2136,(R Z5956 u68 68),Z2136,Z2136⟩,⟨Z2997,(R Z6829 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z459,(R Z4315 u90 90),Z7651,Z459⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5518 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2316 u47 47),Z6166,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3182,Z6925,Z3182,Z3182⟩⟩,⟨⟨Z709,Z4531,Z7731,Z709⟩,⟨Z1825,Z5641,Z1825,Z1825⟩,⟨(R u113 Z2534 113),Z6494,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7023,Z3317,Z3317⟩⟩,⟨⟨(R u86 Z1057 86),(R Z5104 u90 90),(R Z7811 u108 108),(R u86 Z1057 86)⟩,⟨Z1978,Z5751,Z1978,Z1978⟩,⟨(R Z2776 u22 22),Z6698,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3586,Z7169,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3810,Z7597,(R u65 Z232 65)⟩,⟨(R u76 Z1430 76),Z5453,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2154,(R (R Z6024 u68 68) u118 118),Z2154,Z2154⟩,⟨(R u127 Z3051 127),(R Z6845 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4372 u90 90),Z7674,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5540 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2350 48),(R Z6276 u108 108),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3222,Z6973,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z742 79),Z4584,(R Z7749 u108 108),(R u79 Z742 79)⟩,⟨Z1844,Z5669,Z1844,Z1844⟩,⟨(R u49 Z2609 49),(R Z6549 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,Z7067,Z3373,Z3373⟩⟩,⟨⟨(R Z1176 u88 88),Z5131,Z7829,(R Z1176 u88 88)⟩,⟨Z2029,Z5780,Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R (R Z6726 u68 68) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3633,Z7346,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z3860,Z7615,(R u15 Z320 15)⟩,⟨Z1479,Z5472,Z1479,Z1479⟩,⟨(R Z2183 u108 108),Z6070,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3095,(R (R Z6864 u68 68) u108 108),Z3095,Z3095⟩⟩,⟨⟨Z618,(R Z4419 u90 90),Z7693,Z618⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5569 u90 90),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2381,Z6320,Z2381,Z2381⟩,⟨(R u127 Z3250 127),Z6989,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4652,Z7765,(R u79 Z787 79)⟩,⟨Z1911,Z5710,Z1911,Z1911⟩,⟨Z2668,Z6600,Z2668,Z2668⟩,⟨Z3465,Z7122,Z3465,Z3465⟩⟩,⟨⟨Z1274,Z5156,(R (R Z7846 u108 108) u118 118),Z1274⟩,⟨(R u48 (R u8 Z2048 8) 48),(R Z5806 u102 102),(R u48 (R u8 Z2048 8) 48),(R u48 (R u8 Z2048 8) 48)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6774 u68 68) u108 108),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3671,Z7380,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R (R Z7390 u108 108) u118 118),(R u1 Z5 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5163 u102 102),(R Z7851 u118 118),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5815 u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2912,(R Z6782 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z3868,Z7620,(R u79 Z346 79)⟩,⟨Z1499,(R Z5478 u102 102),Z1499,Z1499⟩,⟨Z2191,Z6088,Z2191,Z2191⟩,⟨Z3108,(R (R Z6869 u68 68) u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z631 15),Z4428,Z7698,(R u15 Z631 15)⟩,⟨Z1772,(R Z5579 u90 90),Z1772,Z1772⟩,⟨(R Z2397 u112 112),Z6336,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3255 127),Z6994,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z917,Z4668,Z7773,Z917⟩,⟨(R Z1919 u102 102),Z5716,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2673 u20 20),Z6616,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3503,Z7127,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R Z7451 u118 118),(R u1 Z36 1)⟩,⟨Z1341,(R Z5419 u90 90),Z1341,Z1341⟩,⟨Z2115,Z5852,Z2115,Z2115⟩,⟨Z2977,(R Z6815 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),Z4148,Z7640,(R u1 Z426 1)⟩,⟨(R u86 Z1535 86),Z5501,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2250,Z6136,Z2250,Z2250⟩,⟨(R u63 Z3140 63),Z6892,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4496,Z7719,Z691⟩,⟨Z1813,(R Z5608 u102 102),Z1813,Z1813⟩,⟨(R u49 Z2514 49),Z6440,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z7012,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),Z5090,(R Z7798 u108 108),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1938,Z5735,Z1938,Z1938⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3566,Z7155,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3769,Z7578,(R Z139 u68 68)⟩,⟨Z1398,Z5440,Z1398,Z1398⟩,⟨Z2141,(R Z5986 u68 68),Z2141,Z2141⟩,⟨(R (R Z3016 u90 90) u114 114),(R (R Z6834 u68 68) u108 108),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R Z483 u12 12),Z4327,(R Z7662 u108 108),(R Z483 u12 12)⟩,⟨Z1606,(R Z5525 u90 90),Z1606,Z1606⟩,⟨Z2328,Z6246,Z2328,Z2328⟩,⟨Z3198,Z6934,Z3198,Z3198⟩⟩,⟨⟨Z716,Z4547,Z7738,Z716⟩,⟨Z1830,Z5653,Z1830,Z1830⟩,⟨(R u49 Z2543 49),Z6518,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7028 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z1075 u81 81),(R Z5112 u90 90),(R Z7817 u118 118),(R Z1075 u81 81)⟩,⟨(R Z2002 u47 47),(R Z5760 u102 102),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z2811 63),Z6708,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,Z7321,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z244,Z3817,Z7602,Z244⟩,⟨Z1447,Z5458,Z1447,Z1447⟩,⟨Z2162,Z6038,Z2162,Z2162⟩,⟨(R u127 Z3063 127),(R (R Z6851 u68 68) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4384 u90 90),(R Z7681 u108 108),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5548 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2356,(R Z6286 u118 118),Z2356,Z2356⟩,⟨(R Z3228 u118 118),Z6978,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4597 u102 102),(R Z7754 u108 108),(R u79 Z747 79)⟩,⟨(R Z1865 u108 108),(R Z5679 u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2623 113),Z6560,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,Z7100,Z3395,Z3395⟩⟩,⟨⟨(R u24 (R u8 Z1190 8) 24),(R Z5139 u102 102),(R Z7834 u108 108),(R u24 (R u8 Z1190 8) 24)⟩,⟨Z2036,(R Z5789 u102 102),Z2036,Z2036⟩,⟨Z2859,(R Z6737 u68 68),Z2859,Z2859⟩,⟨Z3642,Z7355,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3699,Z7422,(R u1 Z9 1)⟩,⟨Z1292,Z5173,Z1292,Z1292⟩,⟨Z2083,Z5826,Z2083,Z2083⟩,⟨(R u113 Z2940 113),(R Z6787 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3876,(R Z7626 u108 108),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1504,Z5486,Z1504,Z1504⟩,⟨Z2204,(R Z6096 u118 118),Z2204,Z2204⟩,⟨Z3119,(R (R Z6874 u68 68) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z647 79),Z4448,Z7705,(R u79 Z647 79)⟩,⟨Z1787,(R Z5586 u90 90),Z1787,Z1787⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6344 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),Z6998,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z938 u20 20),Z4685,Z7778,(R Z938 u20 20)⟩,⟨Z1925,(R Z5720 u102 102),Z1925,Z1925⟩,⟨(R u84 Z2682 84),Z6628,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3519,(R Z7132 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7472 u118 118),(R u1 Z42 1)⟩,⟨Z1364,(R Z5423 u90 90),Z1364,Z1364⟩,⟨Z2125,Z5867,Z2125,Z2125⟩,⟨Z2984,(R Z6820 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z441 65),Z4164,Z7644,(R u65 Z441 65)⟩,⟨Z1542,Z5508,Z1542,Z1542⟩,⟨(R Z2266 u12 12),(R Z6150 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3154 127),(R Z6896 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z695 u16 16),Z4516,(R Z7724 u108 108),(R Z695 u16 16)⟩,⟨Z1818,(R Z5619 u102 102),Z1818,Z1818⟩,⟨(R u49 Z2519 49),Z6450,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3291 127),Z7016,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z1023,Z5095,Z7802,Z1023⟩,⟨Z1942,Z5740,Z1942,Z1942⟩,⟨(R u113 Z2745 113),(R Z6680 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3574,Z7160,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3789,Z7584,(R u1 Z200 1)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5444,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2146,(R Z6000 u68 68),Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z6838 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z498 76),Z4344,Z7667,(R u76 Z498 76)⟩,⟨(R Z1653 u88 88),(R Z5532 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2342,Z6256,Z2342,Z2342⟩,⟨Z3203,Z6959,Z3203,Z3203⟩⟩,⟨⟨Z720,Z4552,Z7742,Z720⟩,⟨Z1834,Z5657,Z1834,Z1834⟩,⟨(R u49 Z2549 49),(R Z6526 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R Z7032 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),(R Z5118 u102 102),Z7822,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2009,Z5771,Z2009,Z2009⟩,⟨(R u63 Z2824 63),(R Z6719 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3614,Z7332,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3842,(R Z7607 u108 108),(R u8 Z262 8)⟩,⟨Z1467,Z5463,Z1467,Z1467⟩,⟨Z2170,Z6052,Z2170,Z2170⟩,⟨Z3085,(R Z6856 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z603 76),(R Z4400 u90 90),(R Z7685 u118 118),(R u76 Z603 76)⟩,⟨Z1725,(R (R Z5553 u90 90) u102 102),Z1725,Z1725⟩,⟨(R u48 Z2361 48),Z6298,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3234 63),Z6982,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4612 u102 102),Z7758,(R u79 Z751 79)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5700,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2634 113),Z6568,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,Z7104,Z3420,Z3420⟩⟩,⟨⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),Z5143,Z7839,(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R u8 Z2040 8),(R Z5795 u102 102),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2871,(R Z6744 u68 68),Z2871,Z2871⟩,⟨Z3651,Z7363,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3706,Z7430,(R u1 Z18 1)⟩,⟨Z1300,Z5178,Z1300,Z1300⟩,⟨Z2096,Z5838,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R Z6807 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3881,(R Z7632 u118 118),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1512,Z5491,Z1512,Z1512⟩,⟨(R Z2236 u108 108),Z6108,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3123 u108 108),(R Z6878 u68 68),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4469,Z7709,(R u79 Z658 79)⟩,⟨Z1797,(R Z5599 u102 102),Z1797,Z1797⟩,⟨(R u48 Z2466 48),Z6412,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u127 Z3263 127),Z7002,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u84 Z948 84),Z4708,Z7784,(R u84 Z948 84)⟩,⟨Z1930,Z5725,Z1930,Z1930⟩,⟨(R u84 Z2692 84),Z6640,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3536,Z7142,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R (R Z7481 u108 108) u118 118),(R u1 Z92 1)⟩,⟨Z1382,(R Z5428 u90 90),Z1382,Z1382⟩,⟨Z2133,Z5914,Z2133,Z2133⟩,⟨Z2990,(R Z6825 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z450 65),Z4184,Z7648,(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5514 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2304,Z6160,Z2304,Z2304⟩,⟨(R u127 Z3165 127),Z6900,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,Z4527,(R Z7728 u118 118),Z704⟩,⟨Z1822,Z5635,Z1822,Z1822⟩,⟨(R u113 Z2530 113),(R Z6486 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3297 127),(R Z7020 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u86 Z1051 86),Z5101,(R Z7808 u108 108),(R u86 Z1051 86)⟩,⟨Z1946,Z5745,Z1946,Z1946⟩,⟨Z2767,(R Z6688 u108 108),Z2767,Z2767⟩,⟨Z3581,(R Z7166 u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3797,(R Z7592 u108 108),(R u65 Z225 65)⟩,⟨Z1427,Z5449,Z1427,Z1427⟩,⟨Z2151,(R Z6018 u68 68),Z2151,Z2151⟩,⟨(R u127 Z3045 127),(R Z6842 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4360,(R Z7671 u118 118),(R u15 Z529 15)⟩,⟨(R Z1657 u88 88),(R Z5536 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2347,Z6264,Z2347,Z2347⟩,⟨Z3215,Z6970,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z731 15),Z4568,(R Z7746 u118 118),(R u15 Z731 15)⟩,⟨Z1838,Z5662,Z1838,Z1838⟩,⟨(R u49 Z2597 49),Z6536,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R Z7036 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u24 Z1136 24),Z5127,(R Z7826 u108 108),(R u24 Z1136 24)⟩,⟨Z2025,Z5776,Z2025,Z2025⟩,⟨(R u127 Z2840 127),(R Z6723 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3619,Z7343,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z300,Z3854,Z7612,Z300⟩,⟨Z1471,Z5468,Z1471,Z1471⟩,⟨Z2180,Z6062,Z2180,Z2180⟩,⟨Z3092,(R Z6860 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4413 u90 90),Z7690,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1735,(R (R Z5558 u90 90) u102 102),Z1735,Z1735⟩,⟨Z2367,Z6310,Z2367,Z2367⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6986,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4628,(R Z7762 u108 108),(R u79 Z755 79)⟩,⟨Z1880,Z5707,Z1880,Z1880⟩,⟨Z2647,Z6588,Z2647,Z2647⟩,⟨Z3458,Z7119,Z3458,Z3458⟩⟩,⟨⟨Z1259,Z5151,(R Z7843 u108 108),Z1259⟩,⟨(R u48 (R u8 Z2045 8) 48),(R Z5801 u102 102),(R u48 (R u8 Z2045 8) 48),(R u48 (R u8 Z2045 8) 48)⟩,⟨Z2880,(R Z6770 u68 68),Z2880,Z2880⟩,⟨Z3665,Z7377,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,Z7440,(R u65 Z28 65)⟩,⟨(R Z1309 u18 18),Z5190,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2108,Z5845,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6811 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3886,Z7636,(R u1 Z411 1)⟩,⟨(R Z1522 u22 22),Z5496,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2241,Z6122,Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z6882 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,(R Z4480 u102 102),Z7714,Z671⟩,⟨Z1801,Z5603,Z1801,Z1801⟩,⟨(R u48 (R (R Z2478 u16 16) u47 47) 48),(R Z6432 u108 108),(R u48 (R (R Z2478 u16 16) u47 47) 48),(R u48 (R (R Z2478 u16 16) u47 47) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7007 u118 118),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u84 Z952 84),Z4731,(R Z7790 u108 108),(R u84 Z952 84)⟩,⟨Z1934,Z5730,Z1934,Z1934⟩,⟨(R u49 Z2706 49),Z6660,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3555,Z7149,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7569,(R u65 Z127 65)⟩,⟨Z1392,Z5432,Z1392,Z1392⟩,⟨Z2137,(R Z5960 u68 68),Z2137,Z2137⟩,⟨Z3003,(R Z6830 u68 68),Z3003,Z3003⟩⟩,⟨⟨Z465,(R Z4316 u90 90),Z7653,Z465⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5520 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2318 u47 47),Z6168,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3194,(R Z6927 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z710,Z4532,(R Z7732 u118 118),Z710⟩,⟨Z1826,Z5645,Z1826,Z1826⟩,⟨(R u113 Z2535 113),Z6504,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7024,Z3318,Z3318⟩⟩,⟨⟨(R u86 Z1058 86),(R Z5105 u90 90),Z7812,(R u86 Z1058 86)⟩,⟨Z1989,Z5752,Z1989,Z1989⟩,⟨(R Z2777 u22 22),Z6700,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3587,(R Z7170 u118 118),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3811,Z7598,(R u65 Z233 65)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5454,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2155,(R Z6026 u68 68),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R (R Z6846 u68 68) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4376 u90 90),Z7677,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5541 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2351 48),Z6278,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3224 u118 118),Z6974,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4588,Z7750,(R u79 Z743 79)⟩,⟨Z1845,Z5671,Z1845,Z1845⟩,⟨(R u49 Z2610 49),(R Z6552 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,Z7071,Z3375,Z3375⟩⟩,⟨⟨(R Z1177 u88 88),Z5135,(R Z7830 u118 118),(R Z1177 u88 88)⟩,⟨Z2030,Z5781,Z2030,Z2030⟩,⟨(R u127 Z2849 127),(R Z6727 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3635,(R Z7348 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z3861,(R Z7616 u118 118),(R u79 Z340 79)⟩,⟨Z1494,(R Z5473 u102 102),Z1494,Z1494⟩,⟨(R Z2184 u108 108),Z6072,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3096,(R Z6865 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z619 15),(R Z4420 u90 90),Z7694,(R u15 Z619 15)⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),(R Z5570 u90 90),(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨Z2384,Z6326,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z6990 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4656,(R Z7766 u118 118),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1912,Z5711,Z1912,Z1912⟩,⟨(R Z2669 u20 20),Z6604,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3467,(R Z7123 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z1277,(R Z5158 u102 102),(R Z7847 u108 108),Z1277⟩,⟨(R u8 Z2049 8),(R Z5808 u102 102),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6776 u68 68),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3672,(R Z7381 u118 118),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3684,(R Z7395 u118 118),(R u1 Z6 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5164 u102 102),(R Z7852 u118 118),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5816 u102 102),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u49 Z2920 49),(R Z6783 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3873,Z7622,(R Z349 u72 72)⟩,⟨Z1500,(R Z5479 u102 102),Z1500,Z1500⟩,⟨Z2197,Z6090,Z2197,Z2197⟩,⟨Z3110,(R Z6871 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z634 15),Z4432,(R Z7700 u108 108),(R u15 Z634 15)⟩,⟨Z1782,(R Z5580 u90 90),Z1782,Z1782⟩,⟨(R (R Z2398 u102 102) u112 112),Z6338,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3256 127),Z6995,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z935,Z4672,(R Z7774 u118 118),Z935⟩,⟨(R Z1920 u102 102),(R Z5717 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2678,Z6620,Z2678,Z2678⟩,⟨Z3505,Z7129,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,(R Z7463 u108 108),(R u1 Z37 1)⟩,⟨Z1343,(R Z5420 u90 90),Z1343,Z1343⟩,⟨Z2116,Z5855,Z2116,Z2116⟩,⟨Z2978,(R Z6817 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),Z4152,(R Z7641 u118 118),(R u65 Z434 65)⟩,⟨Z1536,Z5502,Z1536,Z1536⟩,⟨(R u48 Z2253 48),Z6140,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3151 127),Z6893,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z692 u16 16),Z4504,Z7720,(R Z692 u16 16)⟩,⟨Z1814,Z5610,Z1814,Z1814⟩,⟨(R u49 Z2515 49),(R Z6442 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7013,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u84 Z1005 84),Z5091,Z7799,(R u84 Z1005 84)⟩,⟨Z1939,Z5736,Z1939,Z1939⟩,⟨(R u113 Z2739 113),(R Z6674 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3569,(R Z7156 u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3771,Z7581,(R u8 Z154 8)⟩,⟨Z1401,Z5441,Z1401,Z1401⟩,⟨Z2142,(R Z5989 u68 68),Z2142,Z2142⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z6835 u68 68),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨Z484,Z4328,Z7663,Z484⟩,⟨(R u24 Z1617 24),(R Z5529 u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2330,Z6250,Z2330,Z2330⟩,⟨Z3199,Z6939,Z3199,Z3199⟩⟩,⟨⟨Z717,Z4548,(R Z7739 u118 118),Z717⟩,⟨Z1831,(R Z5654 u102 102),Z1831,Z1831⟩,⟨(R u49 Z2544 49),Z6520,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R (R Z7029 u108 108) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),(R Z5113 u90 90),(R Z7818 u108 108),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2004,Z5765,Z2004,Z2004⟩,⟨(R u63 Z2814 63),(R Z6710 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,Z7323,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z247,Z3823,Z7604,Z247⟩,⟨Z1452,Z5459,Z1452,Z1452⟩,⟨Z2167,Z6040,Z2167,Z2167⟩,⟨Z3068,(R Z6852 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4388 u90 90) u102 102),Z7682,(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5549 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2358,(R Z6288 u118 118),Z2358,Z2358⟩,⟨(R Z3229 u118 118),Z6979,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4599 u102 102),Z7755,(R u79 Z748 79)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5690,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2624 113),(R Z6562 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,Z7101,Z3412,Z3412⟩⟩,⟨⟨(R u24 Z1191 24),Z5140,(R (R Z7835 u108 108) u118 118),(R u24 Z1191 24)⟩,⟨(R u8 Z2037 8),(R Z5790 u102 102),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2860,(R Z6738 u68 68),Z2860,Z2860⟩,⟨Z3644,(R Z7357 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3701,Z7423,(R u1 Z10 1)⟩,⟨Z1294,Z5175,Z1294,Z1294⟩,⟨Z2084,Z5835,Z2084,Z2084⟩,⟨(R u113 Z2943 113),(R (R Z6788 u68 68) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3878,Z7627,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1506,Z5487,Z1506,Z1506⟩,⟨(R Z2212 u47 47),Z6098,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3120 u108 108),(R (R Z6875 u68 68) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4460,Z7706,(R u79 Z648 79)⟩,⟨Z1788,Z5587,Z1788,Z1788⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6346,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6999 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z939 u20 20),Z4688,Z7779,(R Z939 u20 20)⟩,⟨Z1927,(R Z5722 u102 102),Z1927,Z1927⟩,⟨(R u84 Z2683 84),(R Z6634 u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3521,Z7134,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,Z7473,(R u1 Z44 1)⟩,⟨Z1366,(R Z5424 u90 90),Z1366,Z1366⟩,⟨Z2128,Z5868,Z2128,Z2128⟩,⟨Z2986,(R Z6821 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),Z4168,Z7645,(R u65 Z446 65)⟩,⟨(R u86 Z1546 86),(R Z5510 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2295,(R Z6152 u108 108),Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6897,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4520 u102 102),(R (R Z7725 u108 108) u118 118),(R Z697 u16 16)⟩,⟨Z1819,(R Z5622 u102 102),Z1819,Z1819⟩,⟨(R u49 Z2521 49),Z6454,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3292 127),(R Z7017 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z1045 u22 22),Z5096,(R Z7803 u108 108),(R Z1045 u22 22)⟩,⟨Z1943,Z5741,Z1943,Z1943⟩,⟨(R Z2750 u118 118),(R (R Z6682 u108 108) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3575,Z7162,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3793,Z7585,(R u1 Z201 1)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5445 u102 102),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2147,(R (R Z6010 u68 68) u108 108),Z2147,Z2147⟩,⟨(R u63 Z3035 63),(R Z6839 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z4348,(R Z7668 u108 108),(R (R Z510 u66 66) u90 90)⟩,⟨(R Z1654 u88 88),(R (R Z5533 u90 90) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2343,Z6258,Z2343,Z2343⟩,⟨Z3209,Z6964,Z3209,Z3209⟩⟩,⟨⟨Z721,(R Z4556 u102 102),(R Z7743 u108 108),Z721⟩,⟨Z1835,Z5658,Z1835,Z1835⟩,⟨Z2594,(R Z6528 u118 118),Z2594,Z2594⟩,⟨Z3351,Z7033,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5124,(R Z7823 u108 108),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2010,Z5772,Z2010,Z2010⟩,⟨(R u63 Z2826 63),(R Z6720 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3615,Z7336,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3847,Z7608,(R Z272 u22 22)⟩,⟨Z1468,(R Z5464 u102 102),Z1468,Z1468⟩,⟨Z2171,Z6054,Z2171,Z2171⟩,⟨Z3086,(R Z6857 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4409 u90 90),(R Z7687 u118 118),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1728,(R (R Z5554 u90 90) u102 102),Z1728,Z1728⟩,⟨(R u48 Z2362 48),Z6304,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3237 63),Z6983,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4616 u102 102),(R Z7759 u108 108),(R u79 Z752 79)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5701,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2635 113),Z6572,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3451,Z7106,Z3451,Z3451⟩⟩,⟨⟨Z1235,Z5145,(R Z7840 u118 118),Z1235⟩,⟨(R u48 Z2041 48),(R Z5796 u102 102),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u24 Z2872 24),(R Z6745 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3654,(R Z7365 u108 108),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7433,(R u65 Z24 65)⟩,⟨Z1301,Z5181,Z1301,Z1301⟩,⟨Z2104,Z5840,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z6808 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3882,Z7633,(R (R u8 Z375 8) u16 16)⟩,⟨Z1513,Z5492,Z1513,Z1513⟩,⟨(R Z2237 u108 108),Z6110,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,(R (R Z6879 u68 68) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4471,(R Z7710 u118 118),(R u79 Z659 79)⟩,⟨Z1798,Z5600,Z1798,Z1798⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6420,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3264,(R Z7004 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u84 Z949 84),Z4721,(R Z7787 u108 108),(R u84 Z949 84)⟩,⟨Z1931,Z5726,Z1931,Z1931⟩,⟨(R u84 Z2693 84),Z6644,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3545,Z7144,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3760,Z7483,(R u1 Z103 1)⟩,⟨Z1388,(R Z5429 u90 90),Z1388,Z1388⟩,⟨Z2134,Z5942,Z2134,Z2134⟩,⟨Z2992,(R (R Z6827 u68 68) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z4188,Z7649,(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5515 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2312,(R Z6162 u118 118),Z2312,Z2312⟩,⟨(R u127 Z3166 127),Z6921,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z706,Z4528,Z7729,Z706⟩,⟨Z1823,Z5636,Z1823,Z1823⟩,⟨(R u113 Z2531 113),Z6490,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z7021,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u86 Z1052 86),(R Z5102 u90 90),(R Z7809 u108 108),(R u86 Z1052 86)⟩,⟨Z1948,Z5746,Z1948,Z1948⟩,⟨Z2770,Z6692,Z2770,Z2770⟩,⟨Z3582,Z7167,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3799,Z7594,(R u65 Z226 65)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5451,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2152,(R Z6020 u68 68),Z2152,Z2152⟩,⟨(R u127 Z3049 127),(R (R Z6843 u68 68) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4364,Z7672,(R u15 Z531 15)⟩,⟨Z1659,(R Z5537 u90 90),Z1659,Z1659⟩,⟨Z2348,Z6266,Z2348,Z2348⟩,⟨Z3216,Z6971,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z735 15),Z4572,Z7747,(R u15 Z735 15)⟩,⟨Z1839,(R Z5663 u102 102),Z1839,Z1839⟩,⟨(R u49 Z2598 49),Z6540,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z7057,Z3359,Z3359⟩⟩,⟨⟨Z1155,Z5128,Z7827,Z1155⟩,⟨Z2027,Z5777,Z2027,Z2027⟩,⟨(R u127 Z2841 127),(R Z6724 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3620,Z7344,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),Z3858,(R Z7613 u108 108),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1473,Z5470,Z1473,Z1473⟩,⟨Z2181,Z6064,Z2181,Z2181⟩,⟨Z3093,(R (R Z6861 u68 68) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4415 u90 90),Z7691,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1736,(R Z5563 u90 90),Z1736,Z1736⟩,⟨Z2368,Z6312,Z2368,Z2368⟩,⟨(R u127 Z3248 127),(R Z6987 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4644,Z7763,(R u79 Z757 79)⟩,⟨Z1885,(R Z5708 u102 102),Z1885,Z1885⟩,⟨Z2652,Z6592,Z2652,Z2652⟩,⟨Z3460,Z7120,Z3460,Z3460⟩⟩,⟨⟨Z1260,Z5154,(R (R Z7844 u108 108) u118 118),Z1260⟩,⟨(R u8 Z2046 8),(R Z5802 u102 102),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2891,(R Z6772 u68 68),Z2891,Z2891⟩,⟨Z3666,(R Z7378 u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,Z7446,(R u65 Z30 65)⟩,⟨(R Z1310 u18 18),Z5191,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2110,Z5846,Z2110,Z2110⟩,⟨Z2961,(R Z6812 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z4132,Z7637,(R u1 Z414 1)⟩,⟨(R u86 Z1528 86),Z5497,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u48 Z2243 48),Z6126,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3128 63),(R (R Z6883 u68 68) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,Z4484,Z7715,Z688⟩,⟨Z1808,Z5605,Z1808,Z1808⟩,⟨(R u48 (R (R Z2479 u16 16) u47 47) 48),Z6434,(R u48 (R (R Z2479 u16 16) u47 47) 48),(R u48 (R (R Z2479 u16 16) u47 47) 48)⟩,⟨(R u63 Z3268 63),Z7009,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u84 Z953 84),Z4732,Z7791,(R u84 Z953 84)⟩,⟨Z1935,Z5731,Z1935,Z1935⟩,⟨(R u49 Z2707 49),Z6664,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3557,(R Z7150 u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7571,(R u65 Z128 65)⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨Z2138,(R Z5966 u68 68),Z2138,Z2138⟩,⟨(R Z3012 u114 114),(R Z6831 u68 68),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z476,Z4320,(R Z7655 u108 108),Z476⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5521 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2319 u47 47),Z6234,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3195,Z6928,Z3195,Z3195⟩⟩,⟨⟨Z712,Z4536,Z7733,Z712⟩,⟨Z1827,Z5650,Z1827,Z1827⟩,⟨(R u113 Z2537 113),Z6508,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R Z7025 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u86 Z1059 86),(R (R Z5106 u90 90) u102 102),(R Z7813 u118 118),(R u86 Z1059 86)⟩,⟨Z1990,(R Z5753 u102 102),Z1990,Z1990⟩,⟨(R Z2778 u22 22),(R Z6702 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3589,Z7171,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3813,Z7599,(R u65 Z237 65)⟩,⟨(R u84 Z1438 84),(R Z5455 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2156,(R Z6028 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R Z6847 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4377 u90 90),(R Z7678 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5542 u90 90) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2352 48),Z6280,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3225 u118 118),Z6975,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4592 u102 102),Z7751,(R u79 Z744 79)⟩,⟨Z1847,(R Z5674 u102 102),Z1847,Z1847⟩,⟨Z2619,Z6556,Z2619,Z2619⟩,⟨Z3376,Z7079,Z3376,Z3376⟩⟩,⟨⟨(R Z1179 u88 88),Z5136,Z7831,(R Z1179 u88 88)⟩,⟨(R u48 Z2032 48),Z5786,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u127 Z2850 127),(R Z6728 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3637,Z7349,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u79 Z341 79),Z3863,Z7617,(R u79 Z341 79)⟩,⟨Z1495,(R Z5474 u102 102),Z1495,Z1495⟩,⟨(R Z2186 u108 108),Z6080,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3097,(R Z6866 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z620 15),Z4424,(R Z7695 u118 118),(R u15 Z620 15)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z5571 u90 90),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨Z2393,Z6328,Z2393,Z2393⟩,⟨(R u127 Z3252 127),Z6991,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4661,Z7767,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,Z5712,Z1913,Z1913⟩,⟨(R Z2670 u20 20),Z6608,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3498,Z7124,Z3498,Z3498⟩⟩,⟨⟨Z1280,(R Z5159 u102 102),(R (R Z7848 u108 108) u118 118),Z1280⟩,⟨(R u48 (R u8 Z2050 8) 48),(R Z5809 u102 102),(R u48 (R u8 Z2050 8) 48),(R u48 (R u8 Z2050 8) 48)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6777 u68 68) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3675,Z7382,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3686,Z7414,(R u1 Z7 1)⟩,⟨(R Z1287 u81 81),Z5166,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2081 u72 72) u112 112),Z5817,(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u49 Z2921 49),(R Z6784 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3874,(R Z7623 u108 108),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1501,(R Z5480 u102 102),Z1501,Z1501⟩,⟨Z2198,Z6092,Z2198,Z2198⟩,⟨Z3112,(R (R Z6872 u68 68) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z645 79),(R Z4436 u102 102),Z7701,(R u79 Z645 79)⟩,⟨Z1783,(R Z5584 u90 90),Z1783,Z1783⟩,⟨(R Z2399 u102 102),Z6340,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),(R Z6996 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z936,Z4676,Z7776,Z936⟩,⟨(R Z1922 u102 102),(R Z5718 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2679,(R Z6622 u118 118),Z2679,Z2679⟩,⟨Z3506,Z7130,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3730,Z7465,(R u1 Z39 1)⟩,⟨Z1344,(R Z5421 u90 90),Z1344,Z1344⟩,⟨Z2121,Z5860,Z2121,Z2121⟩,⟨Z2980,(R Z6818 u68 68),Z2980,Z2980⟩⟩,⟨⟨(R u65 Z437 65),(R Z4156 u102 102),Z7642,(R u65 Z437 65)⟩,⟨(R u86 Z1540 86),Z5506,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u48 Z2254 48),Z6144,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3152 127),Z6894,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z693 u16 16),Z4508,Z7722,(R Z693 u16 16)⟩,⟨Z1815,Z5614,Z1815,Z1815⟩,⟨(R u49 Z2517 49),(R Z6444 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3273 63),(R Z7014 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u84 (R u82 Z1011 82) 84),Z5092,Z7800,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1940,Z5737,Z1940,Z1940⟩,⟨(R u113 Z2743 113),(R Z6676 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3570,Z7157,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3773,Z7582,(R (R Z165 u12 12) u20 20)⟩,⟨Z1407,Z5442,Z1407,Z1407⟩,⟨Z2144,(R Z5990 u68 68),Z2144,Z2144⟩,⟨Z3018,(R Z6836 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z486 76),Z4332,(R Z7665 u118 118),(R u76 Z486 76)⟩,⟨(R u24 Z1621 24),(R Z5530 u90 90),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2338,Z6252,Z2338,Z2338⟩,⟨Z3200,(R Z6941 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z718,Z4549,Z7740,Z718⟩,⟨Z1832,Z5655,Z1832,Z1832⟩,⟨(R u49 Z2546 49),Z6522,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3326,(R Z7030 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R Z5114 u90 90),Z7819,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2006,Z5766,Z2006,Z2006⟩,⟨(R u63 Z2815 63),(R Z6712 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3598,Z7325,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u8 Z249 8),Z3829,Z7605,(R u8 Z249 8)⟩,⟨Z1457,Z5461,Z1457,Z1457⟩,⟨Z2168,Z6042,Z2168,Z2168⟩,⟨Z3071,(R Z6853 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R Z4392 u90 90),(R Z7683 u118 118),(R u79 Z557 79)⟩,⟨Z1712,(R Z5550 u90 90),Z1712,Z1712⟩,⟨(R u48 Z2359 48),Z6290,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3232 63),(R Z6980 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4600 u102 102),Z7756,(R u79 Z749 79)⟩,⟨(R Z1867 u68 68),Z5692,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2632 113),(R Z6564 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z7102 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u24 (R u8 Z1192 8) 24),Z5141,(R Z7836 u108 108),(R u24 (R u8 Z1192 8) 24)⟩,⟨(R u48 Z2038 48),(R Z5793 u102 102),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u24 Z2863 24),(R Z6739 u68 68),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3647,Z7359,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,Z7427,(R u1 Z12 1)⟩,⟨Z1295,Z5176,Z1295,Z1295⟩,⟨Z2089,Z5836,Z2089,Z2089⟩,⟨(R u113 Z2946 113),(R Z6789 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3879,Z7629,(R u8 Z366 8)⟩,⟨Z1507,Z5488,Z1507,Z1507⟩,⟨(R Z2214 u47 47),Z6100,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3121 u108 108),(R (R (R Z6876 u68 68) u108 108) u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4464,(R Z7707 u108 108),(R u79 Z656 79)⟩,⟨Z1789,Z5595,Z1789,Z1789⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6348,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),Z7000,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z940 u20 20),Z4692,Z7781,(R Z940 u20 20)⟩,⟨Z1928,(R Z5723 u102 102),Z1928,Z1928⟩,⟨Z2690,(R Z6636 u108 108),Z2690,Z2690⟩,⟨Z3524,(R Z7135 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z7476,Z88⟩,⟨Z1367,(R Z5425 u90 90),Z1367,Z1367⟩,⟨Z2130,Z5872,Z2130,Z2130⟩,⟨Z2987,(R Z6822 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z447 65),Z4172,Z7646,(R u65 Z447 65)⟩,⟨(R Z1549 u90 90),(R Z5511 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2300,Z6156,Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6898,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,Z4524,(R Z7726 u108 108),Z702⟩,⟨Z1820,(R Z5623 u102 102),Z1820,Z1820⟩,⟨(R u49 Z2522 49),(R Z6474 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3294 127),Z7018,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z1046 u22 22),Z5099,Z7805,(R Z1046 u22 22)⟩,⟨Z1944,Z5742,Z1944,Z1944⟩,⟨Z2755,(R (R Z6684 u108 108) u118 118),Z2755,Z2755⟩,⟨Z3578,(R Z7164 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3794,Z7587,(R u1 Z213 1)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5447,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2148,(R (R Z6012 u68 68) u108 108),Z2148,Z2148⟩,⟨(R u63 Z3036 63),(R Z6840 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z512,Z4357,Z7669,Z512⟩,⟨Z1655,(R Z5534 u90 90),Z1655,Z1655⟩,⟨Z2344,Z6260,Z2344,Z2344⟩,⟨Z3210,(R Z6966 u108 108),Z3210,Z3210⟩⟩,⟨⟨Z722,Z4560,Z7744,Z722⟩,⟨Z1836,Z5660,Z1836,Z1836⟩,⟨(R u49 Z2595 49),Z6530,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R Z7034 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z1129,Z5125,(R Z7824 u108 108),Z1129⟩,⟨Z2022,Z5773,Z2022,Z2022⟩,⟨(R u127 Z2834 127),(R Z6721 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3616,(R Z7338 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u86 Z281 86),Z3848,Z7609,(R u86 Z281 86)⟩,⟨Z1469,Z5466,Z1469,Z1469⟩,⟨Z2172,Z6056,Z2172,Z2172⟩,⟨Z3087,(R (R Z6858 u68 68) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4411 u90 90),Z7688,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1733,(R (R Z5556 u90 90) u102 102),Z1733,Z1733⟩,⟨(R u48 Z2363 48),Z6306,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3238 63),Z6984,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4620 u102 102),(R Z7760 u108 108),(R u79 Z753 79)⟩,⟨Z1871,Z5705,Z1871,Z1871⟩,⟨(R u113 Z2636 113),(R Z6582 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3452,Z7111,Z3452,Z3452⟩⟩,⟨⟨Z1236,Z5146,Z7841,Z1236⟩,⟨(R u8 Z2043 8),(R Z5797 u102 102),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u24 Z2875 24),(R Z6747 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3656,Z7370,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,Z7434,(R u65 Z25 65)⟩,⟨Z1304,Z5185,Z1304,Z1304⟩,⟨Z2105,Z5841,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z6809 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z3883,Z7634,Z406⟩,⟨Z1516,Z5493,Z1516,Z1516⟩,⟨(R Z2238 u108 108),Z6112,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3125 63),(R Z6880 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4472,Z7711,(R u79 Z660 79)⟩,⟨Z1799,Z5601,Z1799,Z1799⟩,⟨(R u48 (R (R Z2476 u16 16) u47 47) 48),Z6428,(R u48 (R (R Z2476 u16 16) u47 47) 48),(R u48 (R (R Z2476 u16 16) u47 47) 48)⟩,⟨(R u63 Z3265 63),Z7005,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u84 Z950 84),Z4724,(R Z7788 u108 108),(R u84 Z950 84)⟩,⟨Z1932,Z5727,Z1932,Z1932⟩,⟨(R Z2694 u114 114),(R Z6654 u108 108),(R Z2694 u114 114),(R Z2694 u114 114)⟩,⟨Z3547,Z7145,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7486 u118 118),(R u1 Z104 1)⟩,⟨Z1389,(R Z5430 u90 90),Z1389,Z1389⟩,⟨Z2135,(R Z5954 u68 68),Z2135,Z2135⟩,⟨Z2994,(R Z6828 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z455,(R Z4313 u90 90),(R Z7650 u118 118),Z455⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5516 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2313,(R Z6164 u118 118),Z2313,Z2313⟩,⟨Z3177,Z6923,Z3177,Z3177⟩⟩,⟨⟨Z708,Z4529,(R Z7730 u118 118),Z708⟩,⟨Z1824,Z5640,Z1824,Z1824⟩,⟨(R u113 Z2532 113),Z6492,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3316 u112 112),(R Z7022 u108 108),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u86 Z1053 86),(R Z5103 u90 90),(R (R Z7810 u108 108) u118 118),(R u86 Z1053 86)⟩,⟨Z1977,Z5750,Z1977,Z1977⟩,⟨(R Z2775 u22 22),(R Z6696 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3585,(R Z7168 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3800,Z7596,(R u65 Z227 65)⟩,⟨(R u84 Z1429 84),Z5452,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2153,(R (R Z6022 u68 68) u118 118),Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R Z6844 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4368,(R Z7673 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5539 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2349 48),(R Z6274 u108 108),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3219,Z6972,Z3219,Z3219⟩⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u47 47),Z4580,Z7748,(R (R (R u15 Z741 15) u16 16) u47 47)⟩,⟨Z1843,Z5665,Z1843,Z1843⟩,⟨(R u49 Z2607 49),Z6548,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3372,Z7065,Z3372,Z3372⟩⟩,⟨⟨Z1168,(R Z5129 u102 102),(R Z7828 u118 118),Z1168⟩,⟨Z2028,Z5778,Z2028,Z2028⟩,⟨(R u127 Z2846 127),(R Z6725 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3632,Z7345,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u15 (R u8 Z309 8) 15),Z3859,Z7614,(R u15 (R u8 Z309 8) 15)⟩,⟨Z1478,Z5471,Z1478,Z1478⟩,⟨Z2182,Z6068,Z2182,Z2182⟩,⟨Z3094,(R Z6863 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4416 u90 90),(R Z7692 u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1737,(R Z5566 u90 90),Z1737,Z1737⟩,⟨Z2380,Z6316,Z2380,Z2380⟩,⟨(R u127 Z3249 127),Z6988,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4648,(R Z7764 u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1896,Z5709,Z1896,Z1896⟩,⟨Z2664,(R Z6596 u118 118),Z2664,Z2664⟩,⟨Z3463,Z7121,Z3463,Z3463⟩⟩,⟨⟨Z1273,Z5155,(R Z7845 u108 108),Z1273⟩,⟨(R u48 Z2047 48),(R Z5805 u102 102),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2902,(R Z6773 u68 68),Z2902,Z2902⟩,⟨Z3668,Z7379,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R Z7448 u108 108),(R u65 Z32 65)⟩,⟨(R Z1313 u18 18),Z5192,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2112,Z5850,Z2112,Z2112⟩,⟨Z2965,(R (R Z6813 u68 68) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),(R Z4136 u90 90),(R Z7638 u108 108),(R u1 Z415 1)⟩,⟨Z1530,Z5498,Z1530,Z1530⟩,⟨(R u48 Z2247 48),Z6128,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3137 63),Z6890,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z689,Z4488,(R Z7716 u118 118),Z689⟩,⟨Z1810,Z5606,Z1810,Z1810⟩,⟨(R u49 Z2509 49),Z6436,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z7010,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z969 u81 81),(R Z5088 u90 90),(R Z7794 u118 118),(R Z969 u81 81)⟩,⟨Z1936,Z5732,Z1936,Z1936⟩,⟨(R u49 Z2717 49),(R Z6668 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3560,Z7151,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R Z7573 u108 108),(R u65 Z129 65)⟩,⟨Z1394,Z5436,Z1394,Z1394⟩,⟨Z2139,(R Z5970 u68 68),Z2139,Z2139⟩,⟨(R (R Z3013 u90 90) u114 114),(R Z6832 u68 68),(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z478,Z4324,Z7657,Z478⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5522 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2326,Z6236,Z2326,Z2326⟩,⟨Z3196,Z6929,Z3196,Z3196⟩⟩,⟨⟨Z714,Z4544,Z7734,Z714⟩,⟨Z1828,Z5651,Z1828,Z1828⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6510,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3320,Z7026,Z3320,Z3320⟩⟩,⟨⟨Z1063,(R Z5108 u90 90),(R Z7815 u118 118),Z1063⟩,⟨(R Z1999 u47 47),(R Z5758 u102 102),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R Z2779 u22 22),(R Z6704 u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3591,(R Z7172 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3814,(R Z7600 u108 108),(R u65 Z238 65)⟩,⟨(R u76 Z1439 76),Z5456,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2157,Z6030,Z2157,Z2157⟩,⟨(R u127 Z3061 127),(R Z6848 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4379 u90 90),(R Z7679 u108 108),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5544 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2353,Z6282,Z2353,Z2353⟩,⟨Z3226,Z6976,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z745 79),(R Z4593 u102 102),(R Z7752 u118 118),(R u79 Z745 79)⟩,⟨Z1850,(R Z5677 u102 102),Z1850,Z1850⟩,⟨(R u113 Z2621 113),Z6557,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,Z7081,Z3378,Z3378⟩⟩,⟨⟨(R Z1180 u88 88),Z5137,(R Z7832 u118 118),(R Z1180 u88 88)⟩,⟨(R u8 Z2034 8),Z5787,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u127 Z2852 127),(R (R Z6729 u68 68) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3639,(R Z7351 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u79 Z343 79),Z3864,(R Z7618 u108 108),(R u79 Z343 79)⟩,⟨Z1496,(R Z5475 u102 102),Z1496,Z1496⟩,⟨(R Z2188 u108 108),(R Z6082 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3099,(R (R Z6867 u68 68) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z621 15),Z4425,Z7696,(R u15 Z621 15)⟩,⟨Z1765,(R Z5574 u90 90),Z1765,Z1765⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6330 u108 108),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3253 127),Z6992,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4663,(R Z7768 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1917,Z5714,Z1917,Z1917⟩,⟨(R Z2671 u20 20),(R Z6610 u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3500,Z7125,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z5160 u102 102),(R Z7849 u118 118),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2062,(R Z5810 u102 102),Z2062,Z2062⟩,⟨(R Z2910 u88 88),(R Z6778 u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3680,(R Z7388 u108 108),Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35706 ok35706)
