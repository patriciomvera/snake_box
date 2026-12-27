import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s30076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105473) (lf 990907373990936658) (lf 57349)) (node (lf 51129237020685) (lf 13691805772) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 138550948364346) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 107761266884616) (lf 1827031) (lf 1827031))) (node (node (lf 9740205138888510980100) (lf 3211559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557072901) (lf 963880284506996808) (lf 3557072901) (lf 3557072901)) (node (lf 128106595147973) (lf 7527136372163099492404) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642313) (lf 765693303332306964) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9731956871) (lf 3277149) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 7527136352371890192400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 9298276019115222040654) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 891813885987192868) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 878287698908119056) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 8043591149838238384156) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 13288333382) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 134152364916786) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 1335431) (lf 17249018049) (lf 1335431) (lf 1335431)) (node (lf 270351) (lf 16913031292) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 136352864600136) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609028) (lf 3277113) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1035927981061849222) (lf 1080977173353726030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 8265123228703135580212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 7305712375291212873748) (lf 7449976939) (lf 7449976939))) (node (node (lf 1224996691971768328) (lf 3211625) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64325255864371) (lf 100065759117336) (lf 64325255864371) (lf 64325255864371)) (node (lf 14698569875) (lf 9396019212) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867109) (lf 1044943972181000228) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429905047) (lf 878287699444989976) (lf 14429905047) (lf 14429905047)) (node (lf 106115288719513) (lf 8043681221830785957916) (lf 106115288719513) (lf 106115288719513)) (node (lf 138003407790235) (lf 1099005865245966440) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615731) (lf 1098979471933669432) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 9463472261) (lf 3260681) (lf 9463472261) (lf 9463472261)) (node (lf 1564823) (lf 900827139937992756) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 138552827412566) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1044912086343516172) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 7315218469) (lf 1135043458626453624) (lf 7315218469) (lf 7315218469)) (node (lf 51132458688581) (lf 9298059835337991585850) (lf 51132458688581) (lf 51132458688581)) (node (lf 110016824881924623630630988) (lf 8560181044298291658772) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013723795) (lf 3277173) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 8855247886883911794712) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482309) (lf 108864469516324) (lf 16443482309) (lf 16443482309)) (node (lf 16712114357) (lf 1099005860212703268) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416393367) (lf 1116999920173121560) (lf 12416393367) (lf 12416393367)) (node (lf 138001260109979) (lf 112161863598126) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718491165) (lf 8117233999950018412552) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072701) (lf 9003002007648207601732) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 11208302727) (lf 11208302727)) (node (lf 12953329821) (lf 878307492936286266) (lf 12953329821) (lf 12953329821)) (node (lf 127007486173319) (lf 9297969756748374245422) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 8560172032700990390284) (lf 6912794663) (lf 6912794663))) (node (node (lf 7526974222789667537028) (lf 3490127) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971431) (lf 109960827043856) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793849485) (lf 8855355999663247949896) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 91266713174052) (lf 16040911023) (lf 16040911023))) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407757334) (lf 102265050841116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843415) (lf 1098983323848310826) (lf 1843415) (lf 1843415)) (node (lf 16712130743) (lf 891806191956049962) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 1116999920441557020) (lf 6107389979) (lf 6107389979)) (node (lf 8389091357) (lf 136351522422836) (lf 8389091357) (lf 8389091357)) (node (lf 16980386013) (lf 7453250292487068925960) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 1044943972449714246) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 548869) (lf 8658034801) (lf 1044956067077619804) (lf 548869)) (node (lf 86322065875085) (lf 14631067738) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348640) (lf 108860778528776) (lf 1585320401457348640) (lf 1585320401457348640))) (node (node (lf 84122371432583) (lf 3391789) (lf 84122371432583) (lf 84122371432583)) (node (lf 30239724199943) (lf 1117002671837872200) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147913) (lf 8043681235024925491252) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803303) (lf 9932406804) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706443) (lf 3440993) (lf 13892706443) (lf 13892706443)) (node (lf 133602945179827) (lf 9298059812248247402512) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998018190) (lf 9298276029010826690656) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 111830139851395719213236274) (lf 1098979471933243428) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3691175955) (lf 878301992559493136) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023607) (lf 7379535384781250838556) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626072694811) (lf 14093639762) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130745) (lf 107764488110136) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1597579) (lf 9482761497348356702400) (lf 1597579) (lf 1597579)) (node (lf 188431) (lf 878307492130979886) (lf 188431) (lf 188431)) (node (lf 42336097181701) (lf 119860458373196) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876131) (lf 8560280116893024223240) (lf 1876131) (lf 1876131))) (node (node (lf 2885902347) (lf 3473729) (lf 2885902347) (lf 2885902347)) (node (lf 7181033515) (lf 1080981571400237142) (lf 7181033515) (lf 7181033515)) (node (lf 129206509478091) (lf 7084387493895012302902) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787))) (node (node (lf 10805715085) (lf 3178861) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 112160387203096) (lf 29140480991253) (lf 29140480991253)) (node (lf 2007251) (lf 105012756578316) (lf 2007251) (lf 2007251)) (node (lf 13724918087124272316468) (lf 990902974870536228) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 18143619751945) (lf 878301993096364056) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184565) (lf 8043699236229295472668) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956933029609626) (lf 6789032397843495747592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266907) (lf 891820485607211076) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 13221601413) (lf 13221601413)) (node (lf 2214830105) (lf 1008913530995081268) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 138553095848026) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 7305676342096147333132) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143965709) (lf 3424585) (lf 42333143965709) (lf 42333143965709)) (node (lf 303117) (lf 8264825971336519286800) (lf 303117) (lf 303117)) (node (lf 51132458688525) (lf 9298276008120105762874) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211023) (lf 115458653700116) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161436819) (lf 3375481) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573461) (lf 8265006119719660945432) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269451923604) (lf 1826852) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443547829) (lf 7453367402570055188518) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393365) (lf 878297595318222876) (lf 12416393365) (lf 12416393365)) (node (lf 1126004372998078618) (lf 136351119769646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105181121531399715726917660) (lf 765686706262540296) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389566557) (lf 8117477228414757322822) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 11208417415) (lf 11208417415)) (node (lf 15100813465) (lf 1135014320964337722) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 8855337970971087274030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 891789699281633292) (lf 15638257831) (lf 15638257831))) (node (node (lf 918820095555379332) (lf 3277139) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174817455) (lf 138548129792016) (lf 16174817455) (lf 16174817455)) (node (lf 112713499443340) (lf 8265123239698251857992) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856946281) (lf 11408850980) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537312403) (lf 107212047671312) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669491) (lf 113260167282716) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711868617) (lf 1098983324385181746) (lf 16711868617) (lf 16711868617)) (node (lf 16577781943) (lf 134151828045866) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 12080021539) (lf 14698127515) (lf 14698127515)) (node (lf 532509) (lf 112162400469046) (lf 532509) (lf 532509)) (node (lf 139103322218653) (lf 9002776794681489833992) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 134153975529546) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8657969217) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 15033983072) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231119008) (lf 136352327729216) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17248821469) (lf 111059801817096) (lf 17248821469) (lf 17248821469))) (node (node (lf 110510650499205) (lf 3162419) (lf 110510650499205) (lf 110510650499205)) (node (lf 10847144907794593103878) (lf 981896882039767116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012041) (lf 7600977391653600460852) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803273) (lf 91269397528596) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7600842263877932630150) (lf 3539297) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 9298167898639304491024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033618214931) (lf 666607518017028104) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 990899676335603748) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893331) (lf 918841536031588368) (lf 10268893331) (lf 10268893331)) (node (lf 66524279119897) (lf 9297996768450533867548) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961242) (lf 1564780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 115461069619256) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1319063) (lf 963877534318641198) (lf 1319063) (lf 1319063)) (node (lf 11953940559313576148996) (lf 138552156323916) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 1098953083654602760) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3178821) (lf 11476770955) (lf 11476770955)) (node (lf 129204361715851) (lf 1080983770423492698) (lf 129204361715851) (lf 129204361715851)) (node (lf 129206375243915) (lf 9150666024534118629430) (lf 129206375243915) (lf 129206375243915)) (node (lf 1126030764498567338) (lf 7748515297854340235284) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1812111379) (lf 3375473) (lf 1812111379) (lf 1812111379)) (node (lf 3825639445) (lf 131951596797976) (lf 3825639445) (lf 3825639445)) (node (lf 14161584277) (lf 860285395295158292) (lf 14161584277) (lf 14161584277)) (node (lf 16712114419) (lf 15570108452) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330428900450345598996) (lf 918823944382414872) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1116998273120780468) (lf 8265123215508996046876) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725987057755) (lf 8559919828922833928200) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 120959433146436) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1006706695) (lf 3522835) (lf 1006706695) (lf 1006706695)) (node (lf 2214797329) (lf 900827140072210486) (lf 2214797329) (lf 2214797329)) (node (lf 98531217785703672605851654) (lf 136355548954736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 7231952416195958210572) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 3260747) (lf 86321394720907) (lf 86321394720907)) (node (lf 1351139264657915916) (lf 6862891436130552741904) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 59928551661581) (lf 8265060184905422045248) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 134150351650836) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944596496389) (lf 3506553) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098979476296319124) (lf 8855355973274968883224) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104422856248672326) (lf 134153237332004) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8121147495) (lf 134151559610406) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416393353) (lf 878307490923020316) (lf 12416393353) (lf 12416393353)) (node (lf 532539) (lf 105565196386356) (lf 532539) (lf 532539)) (node (lf 139103322218715) (lf 891787497707962376) (lf 139103322218715) (lf 139103322218715)) (node (lf 140754468946164) (lf 120959567364166) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1122313) (lf 3490079) (lf 1122313) (lf 1122313)) (node (lf 8265006124671490523280) (lf 963877535526600768) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 40136939708425) (lf 8264961099116549947444) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 115458116829196) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154255887) (lf 3473751) (lf 3154255887) (lf 3154255887)) (node (lf 16107700398) (lf 7379508356586416799760) (lf 16107700398) (lf 16107700398)) (node (lf 61028197556295) (lf 9298167929425630068808) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723048) (lf 882803388063301668) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 99516071190661) (lf 107214597963811) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 136349911810076) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040033) (lf 945860937456959544) (lf 2040033) (lf 2040033)) (node (lf 66528440393833) (lf 8117396152626348228658) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111115) (lf 13087719478) (lf 14698111115) (lf 14698111115)) (node (lf 1024053) (lf 136351656640566) (lf 1024053) (lf 1024053)) (node (lf 139103053652125) (lf 7305739390291907379208) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056439) (lf 127557442535506) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1335429) (lf 17249050849) (lf 1335429) (lf 1335429)) (node (lf 990879889489084556) (lf 16644333688) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 614467) (lf 117661166649416) (lf 614467) (lf 614467)) (node (lf 942181) (lf 115457848393736) (lf 942181) (lf 942181))) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427527) (lf 1135019269370642508) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829174317131) (lf 8855355988668131672116) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117020816129425608) (lf 7453250299084138692628) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035172900632860393480) (lf 3260771) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1482805) (lf 7379400274593406222360) (lf 1482805) (lf 1482805)) (node (lf 12470512451469747699730) (lf 945860934235734024) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16309182643) (lf 909835981346619428) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 1008913528579162128) (lf 12282159251) (lf 12282159251)) (node (lf 11511308765289750364184) (lf 9150449837458353291292) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 121510733373595) (lf 16375513183) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018041) (lf 134152767569976) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 1269903) (lf 1135014320159031342) (lf 1269903) (lf 1269903)) (node (lf 15369576645) (lf 138552290541646) (lf 15369576645) (lf 15369576645)) (node (lf 1990851) (lf 801717702841630732) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3293509) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578863022218) (lf 1117015865977405536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634004080183119200394) (lf 9150449853951027707962) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 7453376399873705295892) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 82814444134824463330082835) (lf 3506545) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864341) (lf 6715398552731947221016) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810581) (lf 990896931314827284) (lf 1810581) (lf 1810581)) (node (lf 139104933028069) (lf 1044956066809085988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101715094462613) (lf 963877532842246168) (lf 101715094462613) (lf 101715094462613)) (node (lf 1116998273120764056) (lf 9298275991627431346204) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 68725718605853) (lf 7231790284410349322248) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 8117513256112264724548) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4764852231) (lf 3293461) (lf 4764852231) (lf 4764852231)) (node (lf 6509830161) (lf 981891933365026870) (lf 6509830161) (lf 6509830161)) (node (lf 127007486189767) (lf 6862999539014284247086) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 7305793435686459179020) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 3359055) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 8264843985735028801552) (lf 11745452199) (lf 11745452199)) (node (lf 12249124504285601153036) (lf 9298140903429819285568) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194287) (lf 9003056024455457079316) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836931263069331474) (lf 3391869) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1499191) (lf 9150666008041444212760) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 882810541734133802) (lf 16577650887) (lf 16577650887)) (node (lf 7986667575) (lf 107763548586026) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 963877533110681628) (lf 6107144219) (lf 6107144219)) (node (lf 3959857181) (lf 117659824472116) (lf 3959857181) (lf 3959857181)) (node (lf 14832853149) (lf 1044909887320260616) (lf 14832853149) (lf 14832853149)) (node (lf 140754468896988) (lf 8560235114981610897478) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 13745036271621) (lf 3260709) (lf 13745036271621) (lf 13745036271621)) (node (lf 417827) (lf 1116999922857476160) (lf 417827) (lf 417827)) (node (lf 1477220814650114056) (lf 8043618184630142189620) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 66528037642343) (lf 134149814779916) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3154239495) (lf 3490139) (lf 3154239495) (lf 3154239495)) (node (lf 1466419) (lf 9297969740255699828752) (lf 1466419) (lf 1466419)) (node (lf 12322848423038629232654) (lf 9298140910026889052236) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 140753663541480) (lf 1044932977064558628) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537312389) (lf 117660831105059) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 6715425576528734748700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2039961) (lf 13154115652) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515448) (lf 9002893911361545863218) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378261) (lf 13087801408) (lf 1946378261) (lf 1946378261)) (node (lf 532543) (lf 112162668904506) (lf 532543) (lf 532543)) (node (lf 778327) (lf 8560117987306438590472) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 134155183489116) (lf 2023615) (lf 2023615)))))) (node (node (node (node (node (lf 90117) (lf 8658067577) (lf 9003002015344788996178) (lf 90117)) (node (lf 6241361941) (lf 13825761358) (lf 6241361941) (lf 6241361941)) (node (lf 1564859) (lf 109964048269376) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 8117450172732132589576) (lf 1827023) (lf 1827023))) (node (node (lf 9740205143286557491204) (lf 3309863) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6778429477) (lf 981894683016511560) (lf 6778429477) (lf 6778429477)) (node (lf 110514274869385) (lf 8265006135112823734324) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044900) (lf 882786895388770324) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745239183) (lf 3318163) (lf 11745239183) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 8265006115321614434320) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998051014) (lf 9298167939321234718810) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896979) (lf 12348489764) (lf 7986896979) (lf 7986896979))) (node (node (lf 1677910035) (lf 10939924496) (lf 1677910035) (lf 1677910035)) (node (lf 31339772813337) (lf 8264952078723155656732) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278219) (lf 13556768842) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 9003001997752602951730) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1597575) (lf 17248952545) (lf 1597575) (lf 1597575)) (node (lf 221207) (lf 878300895061114926) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 138551887888456) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 8117513223126915891208) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 1117005970372755534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 9298140896832749518900) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742795) (lf 97866467393556) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956877) (lf 3260777) (lf 9731956877) (lf 9731956877)) (node (lf 3557187621) (lf 102264782405656) (lf 3557187621) (lf 3557187621)) (node (lf 8929206034056095482002) (lf 945860934504169484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 108858899480612) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7896026202252887867526) (lf 13087473688) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136902151184567) (lf 8265042150715703230492) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 134153237332076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 7453376426261984362564) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 10000343173) (lf 10000343173)) (node (lf 1564815) (lf 918841538447507508) (lf 1564815) (lf 1564815)) (node (lf 47834058006599) (lf 123159932829786) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 76973061996556) (lf 7047258181) (lf 7047258181))) (node (node (lf 42332338626571) (lf 3293511) (lf 42332338626571) (lf 42332338626571)) (node (lf 352269) (lf 83572547584016) (lf 352269) (lf 352269)) (node (lf 59928551710789) (lf 9298077849736501100602) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 9002902902068126203924) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3309941) (lf 14161207443) (lf 14161207443)) (node (lf 93091568007182266614972436) (lf 9297969744653746339864) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832672917) (lf 516132) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 134148204101668) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349909) (lf 1135014318682636312) (lf 101715631349909) (lf 101715631349909)) (node (lf 138001260044443) (lf 113261375242286) (lf 138001260044443) (lf 138001260044443)) (node (lf 12839492374438441861196) (lf 8559955857719852957704) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8389615725) (lf 1044942872938086468) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 13355786375) (lf 3473689) (lf 13355786375) (lf 13355786375)) (node (lf 15100813469) (lf 900827140340645946) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489772093634) (lf 9150404811357684154414) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 882782500026875916) (lf 16040927463) (lf 16040927463))) (node (node (lf 918813498284261508) (lf 3162451) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131403384971407) (lf 123154966773776) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 9298077857433082495048) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040714415) (lf 801734195516096548) (lf 16040714415) (lf 16040714415))) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 105563585773596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761481) (lf 882810542271004722) (lf 1761481) (lf 1761481)) (node (lf 16577880279) (lf 909820590465564714) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 1135014318951071772) (lf 10537361555) (lf 10537361555)) (node (lf 532533) (lf 138550545711156) (lf 532533) (lf 532533)) (node (lf 15101304989) (lf 93467615510536) (lf 15101304989) (lf 15101304989)) (node (lf 1007727) (lf 120959835799626) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 155655) (lf 8658034785) (lf 1099005860212736104) (lf 155655)) (node (lf 121506572230797) (lf 14631329882) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705568800) (lf 119859653066816) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450695200) (lf 7748524298456525225992) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 110510650499207) (lf 3359023) (lf 110510650499207) (lf 110510650499207)) (node (lf 56628540203047) (lf 1135017070347386952) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 8265042163909842763828) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 990873288056274964) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222791) (lf 3473761) (lf 11745222791) (lf 11745222791)) (node (lf 102816485367955) (lf 8855355968876922372112) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092016033906830) (lf 9298276037806919712880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 891820483057057828) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838659603) (lf 878304191582781456) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136281) (lf 7527109337371195686940) (lf 66524279136281) (lf 66524279136281)) (node (lf 67626072629275) (lf 14764728412) (lf 67626072629275) (lf 67626072629275)) (node (lf 17249018101) (lf 882806689282687032) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 516119) (lf 900827139535339566) (lf 516119) (lf 516119)) (node (lf 11953940561512800755778) (lf 123158993305676) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925351) (lf 990866692060708872) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3506497) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532267569981440010) (lf 1117010368419266646) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455051) (lf 8264979114614571089974) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 8117396136133673811988) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715081) (lf 3195245) (lf 10805715081) (lf 10805715081)) (node (lf 64324987412517) (lf 113259898847256) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728661) (lf 1098983321835044876) (lf 1728661) (lf 1728661)) (node (lf 13724936101522781798452) (lf 111057922768932) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31337759285257) (lf 878304192119652376) (lf 31337759285257) (lf 31337759285257)) (node (lf 136901614280857) (lf 8265060165114212745244) (lf 136901614280857) (lf 136901614280857)) (node (lf 9224371956382669815962) (lf 7231754255613330292744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 111063828348996) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 13221666949) (lf 13221666949)) (node (lf 2214830097) (lf 1080971125033140276) (lf 2214830097) (lf 2214830097)) (node (lf 47834057990151) (lf 131956428636256) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693605) (lf 93467883945996) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167521805) (lf 3162443) (lf 5167521805) (lf 5167521805)) (node (lf 892965) (lf 9150269686876188377104) (lf 892965) (lf 892965)) (node (lf 59928551710733) (lf 8855337980866691924032) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584210991) (lf 120956211920916) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 9298023787849274884120) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 115461539381284) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 108862791794726) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 101715631349897) (lf 878300893853155356) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998013082) (lf 138550143057966) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12839492372788972978204) (lf 801715503818375176) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8389501021) (lf 8560199086184591867974) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 13355901063) (lf 13355901063)) (node (lf 12953329809) (lf 918839888039215168) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 6863008549512073887796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 111060070252556) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3293523) (lf 1171471) (lf 1171471)) (node (lf 16174669969) (lf 6641611572038928285712) (lf 16174669969) (lf 16174669969)) (node (lf 120960038027404) (lf 8855419050058031251528) (lf 120960038027404) (lf 120960038027404)) (node (lf 13577380161132323242088) (lf 990885382684229668) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12147925139) (lf 107212584542232) (lf 12147925139) (lf 12147925139)) (node (lf 101717107859607) (lf 119857237147676) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430052505) (lf 882810542673657912) (lf 14430052505) (lf 14430052505)) (node (lf 16577650871) (lf 8117513241818613563434) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 12080930868) (lf 12550627475) (lf 12550627475)) (node (lf 1024065) (lf 117659958689846) (lf 1024065) (lf 1024065)) (node (lf 16980353229) (lf 801715507710803976) (lf 16980353229) (lf 16980353229)) (node (lf 2105591) (lf 990902975944425546) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1106053) (lf 8657838145) (lf 1106053) (lf 1106053)) (node (lf 720662262378037388) (lf 16107462768) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 138551351017536) (lf 1597507) (lf 1597507)) (node (lf 15101304993) (lf 8117477194329896861704) (lf 15101304993) (lf 15101304993))) (node (node (lf 110511187370117) (lf 3309875) (lf 110511187370117) (lf 110511187370117)) (node (lf 10847144912192639614982) (lf 1008918479804039244) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044945627757707400) (lf 7896125296833490157620) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052579048063176) (lf 8117315071340380995604) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 3162467) (lf 1187857) (lf 1187857)) (node (lf 8929043885775664726162) (lf 9298275985030361579536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 63228026183699) (lf 882810539452432392) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880243) (lf 1044942872669356068) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 927848735286345744) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023577) (lf 7379562406379015110684) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357895706) (lf 884831) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114361) (lf 120958627840056) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 1319055) (lf 1008913530592428078) (lf 1319055) (lf 1319055)) (node (lf 11953940561512599404548) (lf 123159127523406) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 666609713080860684) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3195205) (lf 13624254603) (lf 13624254603)) (node (lf 837765199679471754) (lf 1117012567442522202) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129207314800843) (lf 7379562422871689527354) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 8117450179329202356244) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422724115) (lf 3441009) (lf 3422724115) (lf 3422724115)) (node (lf 7852204085) (lf 136349643374616) (lf 7852204085) (lf 7852204085)) (node (lf 16443400341) (lf 882810540257738772) (lf 16443400341) (lf 16443400341)) (node (lf 16980549875) (lf 884772) (lf 16980549875) (lf 16980549875))) (node (node (lf 10330428896601853558792) (lf 918841536568459288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9150449853405433594008) (lf 9298140883638609985564) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332555816989) (lf 630578721870413832) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 127556503011396) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1543577607) (lf 3178773) (lf 1543577607) (lf 1543577607)) (node (lf 4362346521) (lf 918841538581725238) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821732469624815622) (lf 138554572243056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 7305739392490930634764) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3293515) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 7084252365015470014480) (lf 1433647) (lf 1433647)) (node (lf 59929625468941) (lf 9150503900445091135552) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 8560280123490093989908) (lf 16175194347) (lf 16175194347))) (node (node (lf 29139004497941) (lf 3539321) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319124) (lf 9150503878454858579992) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12618104422856248672278) (lf 12819152934) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 9002812842170206535722) (lf 8121147479) (lf 8121147479))) (node (node (lf 6789122479188201341064) (lf 900827138327379996) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362559517) (lf 109963242962996) (lf 4362559517) (lf 4362559517)) (node (lf 123709890977949) (lf 909801896485879816) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 127556637229126) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13745036271623) (lf 3522847) (lf 13745036271623) (lf 13745036271623)) (node (lf 303139) (lf 981891934036115520) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 8855256909476329340980) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 120955675049996) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301739535) (lf 3490135) (lf 5301739535) (lf 5301739535)) (node (lf 16107552912) (lf 7527082309176361648144) (lf 16107552912) (lf 16107552912)) (node (lf 43435743043599) (lf 9150666034429723279432) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200706664) (lf 891810587452260388) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10268876933) (lf 109964249595939) (lf 10268876933) (lf 10268876933)) (node (lf 135801968418983) (lf 138548935098396) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843353) (lf 990896933730746424) (lf 1843353) (lf 1843353)) (node (lf 66528440295481) (lf 9002839868166017318962) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698373275) (lf 12483584058) (lf 14698373275) (lf 14698373275)) (node (lf 8389042205) (lf 138550679928886) (lf 8389042205) (lf 8389042205)) (node (lf 9298167940976811278492) (lf 101164197019656) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2056431) (lf 14093746258) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1597573) (lf 17249050817) (lf 1597573) (lf 1597573)) (node (lf 990878240020267148) (lf 16643981379) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 680003) (lf 119860189937736) (lf 680003) (lf 680003)) (node (lf 942183) (lf 120955406614536) (lf 942183) (lf 942183))) (node (node (lf 900799099506311300) (lf 3424567) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 963883583041880142) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979623499) (lf 9298077846437966217268) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465800) (lf 93468420816916) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3825639475) (lf 8264843990133075312664) (lf 3825639475) (lf 3825639475)) (node (lf 12470512453668770955282) (lf 1098983321566609416) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9224480056519836713138) (lf 13288128548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 1080971122617221136) (lf 14429642899) (lf 14429642899)) (node (lf 106115288719541) (lf 9298023790048298139676) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003407855819) (lf 990907379560972370) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712016057) (lf 8560280143281303289912) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 2483200005) (lf 2483200005)) (node (lf 1564827) (lf 878301994975412276) (lf 1564827) (lf 1564827)) (node (lf 15369609413) (lf 123159664394326) (lf 15369609413) (lf 15369609413)) (node (lf 8929278100447367282850) (lf 891789696731217932) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624369291) (lf 3342661) (lf 13624369291) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 1135030264486920288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058123378647646346) (lf 9298023806540972556346) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8389533805) (lf 108861583835156) (lf 8389533805) (lf 8389533805))) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (node (lf 3557072917) (lf 9150368770466037219352) (lf 3557072917) (lf 3557072917)) (node (lf 2007237) (lf 105013293449236) (lf 2007237) (lf 2007237)) (node (lf 16980582645) (lf 120953527566372) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268893333) (lf 981891931351760920) (lf 10268893333) (lf 10268893333)) (node (lf 3959840811) (lf 98967723868206) (lf 3959840811) (lf 3959840811)) (node (lf 68725987057741) (lf 7305577260705321746440) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250171) (lf 945863681135755332) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4765048839) (lf 3326229) (lf 4765048839) (lf 4765048839)) (node (lf 6510092321) (lf 1008913531129298998) (lf 6510092321) (lf 6510092321)) (node (lf 113812943986823) (lf 7084360467899201519662) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449944167) (lf 7453367388276404027404) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479126669) (lf 3408207) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452175) (lf 9297861653864642740240) (lf 11745452175) (lf 11745452175)) (node (lf 12249124504285601103884) (lf 9298167925027583557696) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943823) (lf 765703198936973348) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772796967) (lf 9298239960631389061144) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430036119) (lf 12819185706) (lf 14430036119) (lf 14430036119)) (node (lf 16712130803) (lf 882798992701292586) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107127827) (lf 981891931620196380) (lf 6107127827) (lf 6107127827)) (node (lf 8389091381) (lf 119858847760436) (lf 8389091381) (lf 8389091381)) (node (lf 121510733389981) (lf 74774038741000) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056891) (lf 945864780647383110) (lf 1056891) (lf 1056891)))) (node (node (node (lf 40133315338245) (lf 3309861) (lf 40133315338245) (lf 40133315338245)) (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 1477237857281687560) (lf 8264979113515059462196) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66527500755017) (lf 990868891083964428) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5301723143) (lf 3539291) (lf 5301723143) (lf 5301723143)) (node (lf 32439284424723) (lf 9150404794865009737744) (lf 32439284424723) (lf 32439284424723)) (node (lf 12322920488879339945998) (lf 9298167931624653324364) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 97863783039012) (lf 1990771) (lf 1990771))) (node (node (lf 12147990677) (lf 119859854393379) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 7084360458003596869660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950537) (lf 945863686705791044) (lf 16711950537) (lf 16711950537)) (node (lf 13872496543863466164280) (lf 9002902918560800620594) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214830101) (lf 13423108168) (lf 2214830101) (lf 2214830101)) (node (lf 516155) (lf 123157785346106) (lf 516155) (lf 516155)) (node (lf 778319) (lf 828737105475076104) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 15570141288) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 155653) (lf 8658067569) (lf 1044950569519480914) (lf 155653)) (node (lf 6241361933) (lf 13826023502) (lf 6241361933) (lf 6241361933)) (node (lf 1564855) (lf 112163071557696) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 882780301003620360) (lf 1843297) (lf 1843297))) (node (node (lf 9740205143287027277830) (lf 3162411) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10773348927598900822020) (lf 1008916280780783688) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15638012103) (lf 9298023803242437673012) (lf 15638012103) (lf 15638012103)) (node (lf 13282160193960349040712) (lf 891794094777729044) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892722831) (lf 3375457) (lf 13892722831) (lf 13892722831)) (node (lf 102816619602099) (lf 9298023783451228373008) (lf 102816619602099) (lf 102816619602099)) (node (lf 999912930287337614) (lf 9298276025712291807322) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255332435) (lf 990893079265738788) (lf 8255332435) (lf 8255332435))) (node (node (lf 3691192343) (lf 13087408144) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136309) (lf 9297969746852769595420) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694859) (lf 1098989372571549770) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130793) (lf 9003056040948131495986) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1204363) (lf 17248952513) (lf 1204363) (lf 1204363)) (node (lf 221199) (lf 878301994572759086) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 113263388508236) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 8560235080896750436360) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3375425) (lf 5033271307) (lf 5033271307)) (node (lf 1400875) (lf 1135020368882270286) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 9298167918430513791028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 8560090972305744085012) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956873) (lf 3309929) (lf 9731956873) (lf 9731956873)) (node (lf 3557187605) (lf 105563317338136) (lf 3557187605) (lf 3557187605)) (node (lf 1810643) (lf 990896930777956364) (lf 1810643) (lf 1810643)) (node (lf 13724936103172250681444) (lf 1098987168514752548) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1253401) (lf 878297595049787416) (lf 1253401) (lf 1253401)) (node (lf 136901614297241) (lf 8855337961075482624028) (lf 136901614297241) (lf 136901614297241)) (node (lf 8191345281055680184474) (lf 630578717038575624) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 108864805060676) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140627507527822) (lf 927848737702264884) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687899719) (lf 131956025983066) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258149) (lf 1098955282677268492) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140957189) (lf 3342663) (lf 1140957189) (lf 1140957189)) (node (lf 892971) (lf 6641512492847125954576) (lf 892971) (lf 892971)) (node (lf 42336231399437) (lf 9298167921729048674362) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 111060607123476) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013756563) (lf 3342709) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 8855256894083166552088) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443482261) (lf 1564708) (lf 16443482261) (lf 16443482261)) (node (lf 139104664461493) (lf 93469628776486) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805780629) (lf 10940022812) (lf 10805780629) (lf 10805780629)) (node (lf 855786745484361882) (lf 123156980039726) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12839366271999406604316) (lf 666607518889443336) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329366109) (lf 111063962566726) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 11208351879) (lf 11208351879)) (node (lf 10805780625) (lf 927848738104918074) (lf 10805780625) (lf 10805780625)) (node (lf 7896134315035445444742) (lf 9297996778346138517550) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 108861046964236) (lf 16577798375) (lf 16577798375))) (node (node (lf 918820095555379338) (lf 3195219) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8781505959233624260750) (lf 131951059927056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960038027460) (lf 8855365006862502707272) (lf 120960038027460) (lf 120960038027460)) (node (lf 8855513644349823500462) (lf 891806189405683748) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268876947) (lf 3506559) (lf 10268876947) (lf 10268876947)) (node (lf 101717107957927) (lf 109961632350236) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040023) (lf 945860937054306354) (lf 2040023) (lf 2040023)) (node (lf 16577880247) (lf 127554758180906) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 11678277678) (lf 10537361547) (lf 10537361547)) (node (lf 4362510365) (lf 105565330604086) (lf 4362510365) (lf 4362510365)) (node (lf 139103322218701) (lf 8117333079141820743688) (lf 139103322218701) (lf 139103322218701)) (node (lf 974959) (lf 127556905664586) (lf 974959) (lf 974959))))) (node (node (node (node (lf 155659) (lf 8658034753) (lf 155659) (lf 155659)) (node (lf 88521223348365) (lf 15033720928) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526433) (lf 123158187999296) (lf 12953526433) (lf 12953526433)) (node (lf 12987084341976450695200) (lf 8117459179931387346952) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 110511187370119) (lf 3506479) (lf 110511187370119) (lf 110511187370119)) (node (lf 10846928735012479320070) (lf 927853686511222860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495625) (lf 8855337974269622157364) (lf 13490495625) (lf 13490495625)) (node (lf 136905372803301) (lf 1044916484390027284) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13892706439) (lf 3490145) (lf 13892706439) (lf 13892706439)) (node (lf 133603213615283) (lf 8265123208911926280208) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728595) (lf 107764958093380) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 909834881834975268) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838659591) (lf 878307490117713936) (lf 5838659591) (lf 5838659591)) (node (lf 35737953542169) (lf 8264979100320919928860) (lf 35737953542169) (lf 35737953542169)) (node (lf 104576584825608357357961290) (lf 15570108511) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283577) (lf 108863999754296) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86441664369572614215221262) (lf 918841538044854318) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953832472922519257092) (lf 131955086458956) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990887) (lf 9003001974662858768392) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3522881) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 1135024766928781398) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314784459) (lf 7527136373262611120182) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250155) (lf 7305793440084505690132) (lf 16846250155) (lf 16846250155))) (node (node (lf 720655664502898824) (lf 3244397) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987412501) (lf 119856968712216) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832787653) (lf 747678908379611156) (lf 14832787653) (lf 14832787653)) (node (lf 13724936103172250566708) (lf 14093533220) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 31338296188937) (lf 878307490654584856) (lf 31338296188937) (lf 31338296188937)) (node (lf 136902151184537) (lf 9150503880653881835548) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810525) (lf 7305541231908302716936) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 8117477227315245695044) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 882786900221427845) (lf 3490065) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 4362346525) (lf 1135014320561684532) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768226848834) (lf 136354475212896) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 8117333081340843999244) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167620109) (lf 3195211) (lf 5167620109) (lf 5167620109)) (node (lf 7315169293) (lf 85771570872336) (lf 7315169293) (lf 7315169293)) (node (lf 59929625468997) (lf 9298059838636526469184) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449960527) (lf 127553281785876) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 101167217918100) (lf 8855337958876459368472) (lf 101167217918100) (lf 101167217918100)) (node (lf 65426781003847) (lf 120959097602084) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 891803992932794406) (lf 2023543) (lf 2023543))) (node (node (lf 10805780617) (lf 878301993364799516) (lf 10805780617) (lf 10805780617)) (node (lf 9224227823600260169882) (lf 100067638165556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492374438441746460) (lf 828737101985251336) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 114852675792889672658419804) (lf 9002920943954426413126) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 13356032135) (lf 13356032135)) (node (lf 15100813457) (lf 918841539252813888) (lf 15100813457) (lf 15100813457)) (node (lf 1646665) (lf 7084369478396991160372) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 8117477196528920117260) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973579) (lf 3359063) (lf 1140973579) (lf 1140973579)) (node (lf 16174817425) (lf 6715425569931664982032) (lf 16174817425) (lf 16174817425)) (node (lf 990904631520952460) (lf 9298140907827865796680) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657386792662171752) (lf 1098971775351734308) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99516339658901) (lf 107212852977692) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 123155772080156) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711868569) (lf 12819300408) (lf 16711868569) (lf 16711868569)) (node (lf 9150697582724241866934) (lf 990885383758381098) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 12080144436) (lf 14698111123) (lf 14698111123)) (node (lf 8389140509) (lf 123157516910646) (lf 8389140509) (lf 8389140509)) (node (lf 14832738461) (lf 9002812823478508863496) (lf 14832738461) (lf 14832738461)) (node (lf 2105583) (lf 1044946171472969802) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138821) (lf 17249050873) (lf 1138821) (lf 1138821)) (node (lf 8117288054694580748428) (lf 16107724912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 112163608428616) (lf 565315) (lf 565315)) (node (lf 1153045214564941984) (lf 8560199052099731406856) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 110511187435657) (lf 3326259) (lf 110511187435657) (lf 110511187435657)) (node (lf 100617059360903) (lf 1080976073842098252) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 8043699249423435006004) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 6567806583544469602324) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9346855575561) (lf 3195235) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061900174174208146) (lf 85772107743256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12470512453668972421186) (lf 12818907144) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315731) (lf 107759387836452) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282175639) (lf 963877532305375248) (lf 12282175639) (lf 12282175639)) (node (lf 11511056563710617616408) (lf 7527136358968959959068) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 121510733439179) (lf 1826924) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018089) (lf 127555697705016) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 1564833) (lf 1080971124630487086) (lf 1564833) (lf 1564833)) (node (lf 13758963909) (lf 131955220676686) (lf 13758963909) (lf 13758963909)) (node (lf 1925315) (lf 81373255860236) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422562) (lf 1135026965952036954) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8634058124478226456770) (lf 7527136375461634375738) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68726792478797) (lf 8560172037099036901396) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5570207763) (lf 3457393) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 138548666662936) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810629) (lf 12819005460) (lf 1810629) (lf 1810629)) (node (lf 139104664576181) (lf 16375513124) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10330428900450345598984) (lf 927848735823216664) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1116994424628740248) (lf 9298167905236374257692) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 68725718605901) (lf 666607514057605128) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315739) (lf 13154222148) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2617319431) (lf 3195157) (lf 2617319431) (lf 2617319431)) (node (lf 6509830169) (lf 927848737836482614) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 138555109113976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 101164465455116) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3342667) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049777679) (lf 7379400270195359711248) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153092) (lf 9298077853035035983936) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16175194343) (lf 990873289130475540) (lf 16175194343) (lf 16175194343))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152566751380) (lf 9298077831044803428376) (lf 134152566751380) (lf 134152566751380)) (node (lf 12618104422856248573974) (lf 11140849702) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 101166478721066) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 918841536836894748) (lf 1269787) (lf 1269787)) (node (lf 8389140539) (lf 112162266251316) (lf 8389140539) (lf 8389140539)) (node (lf 14832853197) (lf 9127100424) (lf 14832853197) (lf 14832853197)) (node (lf 140754468946140) (lf 13288439878) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 40133315338247) (lf 3178789) (lf 40133315338247) (lf 40133315338247)) (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 9297978767246163886132) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3154239499) (lf 3359067) (lf 3154239499) (lf 3154239499)) (node (lf 131954281660560) (lf 7600869285471334072336) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028197523471) (lf 9298239987019668127816) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194345) (lf 11945787428) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147957909) (lf 112163272884259) (lf 12147957909) (lf 12147957909)) (node (lf 7010591510958326464662) (lf 6862972507520915324956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040009) (lf 909834881834975295) (lf 2040009) (lf 2040009)) (node (lf 66528306077753) (lf 7453367409167124955186) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8043618171440365453450) (lf 13087752250) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1024029) (lf 105565599039546) (lf 1024029) (lf 1024029)) (node (lf 794719) (lf 7748461248061741924360) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 127558113624156) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1138823) (lf 17249018097) (lf 1138823) (lf 1138823)) (node (lf 990879889489035404) (lf 16644595832) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 127552476479496) (lf 942187) (lf 942187))) (node (node (lf 900803497552822404) (lf 3506487) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1035927981531652258) (lf 981897981551394894) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50032947060747) (lf 9298086853637220974644) (lf 50032947060747) (lf 50032947060747)) (node (lf 1117024664621449416) (lf 8117333085738890510356) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1224996691971784716) (lf 3342691) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339638579237) (lf 95667712540696) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 882810539720867852) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 945864778902454308) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 1116999919636250640) (lf 12282159239) (lf 12282159239)) (node (lf 101717107974297) (lf 7527172387765978988572) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410684874907) (lf 1098993770618060882) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360888) (lf 990893080339775544) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 4630683653) (lf 4630683653)) (node (lf 1826971) (lf 878304193998700596) (lf 1826971) (lf 1826971)) (node (lf 13758931077) (lf 131955757547606) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 9395535884) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3162439) (lf 13624500363) (lf 13624500363)) (node (lf 352293) (lf 1117024662070427760) (lf 352293) (lf 352293)) (node (lf 8634058124478159274122) (lf 7527172404258653405242) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194637) (lf 7748524305053594992660) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (node (lf 7852171301) (lf 7527082313574408159256) (lf 7852171301) (lf 7852171301)) (node (lf 1613973) (lf 1098983322371915796) (lf 1613973) (lf 1613973)) (node (lf 139104933028021) (lf 1098999263142838308) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 101715094462601) (lf 1008913529116033048) (lf 101715094462601) (lf 101715094462601)) (node (lf 102816351084699) (lf 105564793733166) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555702301) (lf 7453151213295266594824) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846119099) (lf 8560280149878373056580) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 9597689991) (lf 9597689991)) (node (lf 10805813401) (lf 1080971125167358006) (lf 10805813401) (lf 10805813401)) (node (lf 127008023109831) (lf 7379508373079091216430) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 107761535320076) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 3440975) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 98965710602256) (lf 16040452267) (lf 16040452267)) (node (lf 121509793849541) (lf 9298276011418640646208) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943791) (lf 891803990382395428) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836931262867980292) (lf 3506557) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 95667980976156) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650839) (lf 990896932791222314) (lf 16577650839) (lf 16577650839)) (node (lf 16712130791) (lf 108863060230186) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644171) (lf 1008913529384468508) (lf 3959644171) (lf 3959644171)) (node (lf 483357) (lf 123157382692916) (lf 483357) (lf 483357)) (node (lf 139103053766813) (lf 1098953083654012936) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 8560280150977884684358) (lf 1056887) (lf 1056887)))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 1477237857281671176) (lf 9297996781644673400884) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 66528037642341) (lf 1044912086612508684) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5301985295) (lf 3178845) (lf 5301985295) (lf 5301985295)) (node (lf 63225878470707) (lf 7084387473004291375120) (lf 63225878470707) (lf 63225878470707)) (node (lf 12322920488879339913230) (lf 9150666036628746534988) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255348851) (lf 1098976173398310948) (lf 8255348851) (lf 8255348851))) (node (node (lf 12147925125) (lf 138551552344099) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 7379508363183486566428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950489) (lf 107764958199876) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259417144) (lf 120958225186866) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6241394717) (lf 13423370312) (lf 6241394717) (lf 6241394717)) (node (lf 516151) (lf 131953878499386) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 9002839845076273135624) (lf 1843423) (lf 1843423)) (node (lf 1958079) (lf 134155988795496) (lf 1958079) (lf 1958079)))))) (node (node (node (node (node (lf 286725) (lf 8658067553) (lf 1098993765584830546) (lf 286725)) (node (lf 85837127537679366701088780) (lf 14362894422) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 113262583201856) (lf 1564847) (lf 1564847)) (node (lf 1585337444088922204) (lf 7453376393276635529224) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 9740205143287027277828) (lf 3326251) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1368103) (lf 1080973874818842696) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 7527172400960118521908) (lf 13490512009) (lf 13490512009)) (node (lf 13282196222757368004680) (lf 909808493555646484) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 11745222795) (lf 3408225) (lf 11745222795) (lf 11745222795)) (node (lf 100617462112403) (lf 8855337954478412857360) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998050958) (lf 9298240000213807661152) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 101162317971492) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838675991) (lf 878300893047848976) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558553) (lf 7084387479601361141788) (lf 35737953558553) (lf 35737953558553)) (node (lf 50033349713947) (lf 14094426194) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775456441) (lf 7453367412465659838520) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335435) (lf 17248821441) (lf 1335435) (lf 1335435)) (node (lf 516123) (lf 878304193596047406) (lf 516123) (lf 516123)) (node (lf 55530505183301) (lf 117661435084876) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876163) (lf 945830695786921992) (lf 1876163) (lf 1876163))) (node (node (lf 5033287691) (lf 3440961) (lf 5033287691) (lf 5033287691)) (node (lf 3959808043) (lf 981902379597906006) (lf 3959808043) (lf 3959808043)) (node (lf 120410416455883) (lf 9298239976024551850036) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 801722104780570644) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940489) (lf 3342697) (lf 9731940489) (lf 9731940489)) (node (lf 7852171315) (lf 109961363914776) (lf 7852171315) (lf 7852171315)) (node (lf 1728709) (lf 1044940126306500620) (lf 1728709) (lf 1728709)) (node (lf 13724936103172250681396) (lf 13556596772) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13745439023113) (lf 878300893584719896) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 9298059818845317169180) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956933029675162) (lf 6272523563778688778248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 7748524331441874059332) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 10000375941) (lf 3326221) (lf 10000375941) (lf 10000375941)) (node (lf 1318945) (lf 981891933230809140) (lf 1318945) (lf 1318945)) (node (lf 47833655336967) (lf 136354072559706) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852630117) (lf 7305658327697637818380) (lf 7852630117) (lf 7852630117))) (node (node (lf 1946296333) (lf 3375433) (lf 1946296333) (lf 1946296333)) (node (lf 7315218445) (lf 6715299469142098378768) (lf 7315218445) (lf 7315218445)) (node (lf 59929625469003) (lf 9298239979323086733370) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211047) (lf 909808495837659156) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025331) (lf 7527136356769936703512) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443285653) (lf 778276) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 765703203366191142) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268876937) (lf 13087506460) (lf 10268876937) (lf 10268876937)) (node (lf 1126004372998078634) (lf 131953073193006) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12839492374438441861148) (lf 9002677715489687502856) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389566573) (lf 7748542346939895201862) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 13355835527) (lf 13355835527)) (node (lf 12953329817) (lf 981891933633462330) (lf 12953329817) (lf 12953329817)) (node (lf 8486430125394151096454) (lf 9298023799943902789678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 8560181039900245147660) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095354028164) (lf 3227987) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953444497) (lf 136349106503696) (lf 12953444497) (lf 12953444497)) (node (lf 990904631520952460) (lf 8855401035659521736776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 909820588183601188) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 3539327) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107957911) (lf 112160655638556) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761433) (lf 990896933328093234) (lf 1761433) (lf 1761433)) (node (lf 16577781975) (lf 11409391658) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 13087653934) (lf 12550643867) (lf 12550643867)) (node (lf 8389140533) (lf 109963377180726) (lf 8389140533) (lf 8389140533)) (node (lf 123709890863261) (lf 765686710691774472) (lf 123709890863261) (lf 123709890863261)) (node (lf 115457138689183988937637950) (lf 13556875338) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 286739) (lf 8657969249) (lf 286739) (lf 286739)) (node (lf 121506840682637) (lf 15033172035) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559289) (lf 131954281152576) (lf 17248559289) (lf 17248559289)) (node (lf 1585337444088922144) (lf 891787500258377736) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 84122371432581) (lf 3522863) (lf 84122371432581) (lf 84122371432581)) (node (lf 10847144912193109418018) (lf 963882483530252364) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595131529) (lf 9298059832039456702516) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 81371108507668) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13892968591) (lf 3514795) (lf 13892968591) (lf 13892968591)) (node (lf 6863008549520194945170) (lf 9298140877041540218896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 63228026216531) (lf 134153237332063) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 13153894436) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 900827137522073616) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023605) (lf 9150422815860589019164) (lf 66524816023605) (lf 66524816023605)) (node (lf 104575551798932480008470554) (lf 884799) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712114409) (lf 111063023042616) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 1319067) (lf 927848737299611694) (lf 1319067) (lf 1319067)) (node (lf 97926681079912863791333380) (lf 136353133035596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1044909887589253128) (lf 1892547) (lf 1892547))) (node (node (lf 10403029131) (lf 3547567) (lf 10403029131) (lf 10403029131)) (node (lf 129205167055019) (lf 1008926176385433690) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410282221707) (lf 8855337975369133785142) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 107762072190996) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 3825639461) (lf 123155503644696) (lf 3825639461) (lf 3825639461)) (node (lf 16443400389) (lf 860280997248581652) (lf 16443400389) (lf 16443400389)) (node (lf 139104933028083) (lf 14764703780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330320810210796666888) (lf 900827138058944536) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 864792845495992472) (lf 9298077833243826683932) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332555817037) (lf 76974940848136) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599019) (lf 909834884116725828) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1105927) (lf 3522833) (lf 1105927) (lf 1105927)) (node (lf 6509830173) (lf 878307492667850806) (lf 6509830173) (lf 6509830173)) (node (lf 98530627489893313900199942) (lf 138553498501216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 9002812825677532119052) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000833945388945089052676) (lf 3244363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 892941) (lf 6641530507245635469328) (lf 892941) (lf 892941)) (node (lf 51132458639373) (lf 7600977398250670227520) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960495) (lf 9932996628) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944596496403) (lf 3473785) (lf 15944596496403) (lf 15944596496403)) (node (lf 134152768102578) (lf 8043699234030272217112) (lf 134152768102578) (lf 134152768102578)) (node (lf 47834326425623) (lf 12818677796) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147507) (lf 11140956198) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416458905) (lf 878304192388087836) (lf 12416458905) (lf 12416458905)) (node (lf 4362559541) (lf 102266661453876) (lf 4362559541) (lf 4362559541)) (node (lf 15101305051) (lf 882780298319003656) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606975708) (lf 115462009143366) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7305658333200028598407) (lf 3473695) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15101075617) (lf 927848738507571264) (lf 15101075617) (lf 15101075617)) (node (lf 57729259987013) (lf 7527091336166825705524) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 909804097791148044) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973575) (lf 3424599) (lf 1140973575) (lf 1140973575)) (node (lf 12886327440) (lf 6862999522521609830416) (lf 12886327440) (lf 12886327440)) (node (lf 120960037978252) (lf 8855446071655795523656) (lf 120960037978252) (lf 120960037978252)) (node (lf 1657395039200723052) (lf 828760191729549348) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10537345173) (lf 107214463729699) (lf 10537345173) (lf 10537345173)) (node (lf 135802102669463) (lf 131951865233436) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843401) (lf 12348809272) (lf 1843401) (lf 1843401)) (node (lf 2039929) (lf 101167015591986) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 13087703092) (lf 12550627467) (lf 12550627467)) (node (lf 434205) (lf 131953610063926) (lf 434205) (lf 434205)) (node (lf 16980353181) (lf 7231952413996934955016) (lf 16980353181) (lf 16980353181)) (node (lf 2105535) (lf 120960372670546) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1204357) (lf 17249050865) (lf 1204357) (lf 1204357)) (node (lf 990879889489084564) (lf 16643981347) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 581699) (lf 113263120072776) (lf 581699) (lf 581699)) (node (lf 843877) (lf 909801898767892488) (lf 843877) (lf 843877))) (node (node (lf 684626317392527492) (lf 3391797) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875364007) (lf 1117004870861127756) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 8265060178308352278580) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080992019110461640) (lf 7231889370199221420052) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035172900632860393480) (lf 3228003) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 7084252369413516525592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12470404365078690807826) (lf 9127583752) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315699) (lf 1098986069003108388) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429659287) (lf 981891930814890000) (lf 14429659287) (lf 14429659287)) (node (lf 11511308769138242404404) (lf 8265006121918684200988) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 138003542139083) (lf 16376127604) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 12348915768) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 4630585349) (lf 4630585349)) (node (lf 1269911) (lf 1116999921649516590) (lf 1269911) (lf 1269911)) (node (lf 112713432342661) (lf 136353267253326) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 666609717912698892) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3260741) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981793255562) (lf 1080987068958376032) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8043708269824413548682) (lf 8265006138411358617658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194661) (lf 882786898073387028) (lf 7584194661) (lf 7584194661))) (node (node (lf 5570453523) (lf 3482023) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864357) (lf 6641611576436974796824) (lf 64325255864357) (lf 64325255864357)) (node (lf 2007261) (lf 9932890132) (lf 2007261) (lf 2007261)) (node (lf 16443662517) (lf 990907372917112868) (lf 16443662517) (lf 16443662517))) (node (node (lf 10330428900450345582600) (lf 963859940656201752) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1116998273120780440) (lf 9298239962830412316700) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 51133398229021) (lf 6567707497755597504520) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315707) (lf 134153572876356) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764803079) (lf 3277077) (lf 4764803079) (lf 4764803079)) (node (lf 4362346513) (lf 963877534855512118) (lf 4362346513) (lf 4362346513)) (node (lf 118211393167559) (lf 6715425586424339398702) (lf 118211393167559) (lf 118211393167559)) (node (lf 134155989721284) (lf 828739304498331660) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 86321394720901) (lf 3391821) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 8043483056850111528976) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12249052438445024641036) (lf 9298122889031309770816) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194319) (lf 9003001981259928535060) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182728842672787832836) (lf 3219847) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 134152768102548) (lf 9298140881439586730008) (lf 134152768102548) (lf 134152768102548)) (node (lf 14430134471) (lf 860285396771553322) (lf 14430134471) (lf 14430134471)) (node (lf 7986896983) (lf 828755797172748330) (lf 7986896983) (lf 7986896983))) (node (node (lf 3959660571) (lf 927848736091652124) (lf 3959660571) (lf 3959660571)) (node (lf 483381) (lf 113261777895476) (lf 483381) (lf 483381)) (node (lf 16980353243) (lf 990866690986508296) (lf 16980353243) (lf 16980353243)) (node (lf 139105000128732) (lf 134153707094086) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 40133852209159) (lf 3195173) (lf 40133852209159) (lf 40133852209159)) (node (lf 352291) (lf 1080971125838446656) (lf 352291) (lf 352291)) (node (lf 1477237857281687620) (lf 7084387492795500675124) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1908841) (lf 9396125708) (lf 1908841) (lf 1908841))) (node (node (lf 5301723147) (lf 3391835) (lf 5301723147) (lf 5301723147)) (node (lf 16107700368) (lf 7896017190651223769104) (lf 16107700368) (lf 16107700368)) (node (lf 12322920488879339946054) (lf 8265123241897275113548) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248952553) (lf 990889780730806308) (lf 17248952553) (lf 17248952553))) (node (node (lf 99516339626117) (lf 113262784528419) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 7379481341585722294300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1646745) (lf 13154902084) (lf 1646745) (lf 1646745)) (node (lf 13872528070710259515496) (lf 882803390747803698) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1286173) (lf 12886237248) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 109963645616186) (lf 1564735) (lf 1564735)) (node (lf 778331) (lf 8117396129536604045320) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 14764834908) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1204359) (lf 17249018081) (lf 1204359) (lf 1204359)) (node (lf 270359) (lf 16912769148) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 131954818023496) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 9127690248) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803498022609030) (lf 3211577) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1035923583015338118) (lf 1008919579315667022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081278475) (lf 9298122882434240004148) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 9002776801278559600660) (lf 1925227) (lf 1925227))) (node (node (lf 1224996691971784712) (lf 3178857) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 31339638579221) (lf 98966247473176) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309248211) (lf 12818939916) (lf 16309248211) (lf 16309248211)) (node (lf 68727597867123) (lf 990900775847247908) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642887) (lf 1135014318145765392) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297269) (lf 7600959364060951412764) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407855771) (lf 1098999268176199772) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 9003002001051137835064) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 4630814725) (lf 4630814725)) (node (lf 1237135) (lf 878307492533633076) (lf 1237135) (lf 1237135)) (node (lf 8412634141899923931268) (lf 136353804124246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 990868890009763852) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2885984269) (lf 1135039060579942512) (lf 2885984269) (lf 2885984269)) (node (lf 1679437) (lf 8855337977568157040698) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 8117459186528457113620) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 3178869) (lf 12013707411) (lf 12013707411)) (node (lf 7852171285) (lf 8264952076524132401176) (lf 7852171285) (lf 7852171285)) (node (lf 2007189) (lf 105014769303588) (lf 2007189) (lf 2007189)) (node (lf 16712114405) (lf 127550597431332) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893321) (lf 1080971123154092056) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109995) (lf 109962840309806) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 81372987424776) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 990899677409542212) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 10134560903) (lf 3408153) (lf 10134560903) (lf 10134560903)) (node (lf 10805813393) (lf 1135014320695902262) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 7527082325669036064814) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 8117450174931155845132) (lf 7047274535) (lf 7047274535))) (node (node (lf 702640716170477700) (lf 3457359) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 105562780467216) (lf 16040452263) (lf 16040452263)) (node (lf 112713566560397) (lf 8043699260418551283784) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 11140382756) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836931263069331460) (lf 3359103) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93696104730989123407855638) (lf 98966515908636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 105014769844266) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 8117459198623085019178) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127819) (lf 1080971123422527516) (lf 6107127819) (lf 6107127819)) (node (lf 1024059) (lf 131953475846196) (lf 1024059) (lf 1024059)) (node (lf 15101305037) (lf 747672312182259720) (lf 15101305037) (lf 15101305037)) (node (lf 1056879) (lf 990900776921169990) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9739988966106397196292) (lf 3162407) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466531) (lf 927851487487967304) (lf 1466531) (lf 1466531)) (node (lf 13490512069) (lf 7379562419573154644020) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 1098955282677858316) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731956875) (lf 3244381) (lf 9731956875) (lf 9731956875)) (node (lf 63225878437907) (lf 9297996761853464100880) (lf 63225878437907) (lf 63225878437907)) (node (lf 131405532717255) (lf 9298276018015710412876) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 882806686598234148) (lf 7852679251) (lf 7852679251))) (node (node (lf 6641530511650192507012) (lf 878285499884830736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 7527082315773431414812) (lf 1515577) (lf 1515577)) (node (lf 1117015867253129368) (lf 1098986074036666436) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710125199416) (lf 11946262578) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1946329101) (lf 13691543628) (lf 1946329101) (lf 1946329101)) (node (lf 516143) (lf 136351925076026) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 7305793433487435923464) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 16375513196) (lf 9445859000902036996286) (lf 9445859000902036996286)))))))
set_option maxRecDepth 524288 in
private def p30076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44be0ae912da19a10c2880c135220144ae316874a912322444aa893f0e5123ce48788f29137253444d512983ce084a893c729086222e44a1512585b602d415b512390b2250a890c10b020e00b2218c4150861447e3178023053d44762fa88130c15446e3d885dd0fa544660f880ff0489445e13281d2a22b1ecc1e3460f8bea183a889c6690d31444636a86d30c75443e202819506e94436484894b929a252a885d10b164a0e24590510b87260e2c5f2510993460e4c4fc51078cd21a52882d0b51161440e3f587f10f9d440620a803d02b6433421850f9a1f22cca87fc4210d5e18ea87ec04701410f2620183c8a1f708bc11b81d2910f228c44350f998220e1c5f850f7a1da097411b8216a1eb006c0118096a1e7007c04b50f18fda1f52877c6710cda1ffa180c279060143b612e81d2a1d71ecc1e4507d902e41f2874c81b0821439e04190e5924a210e4818842a1c7010c0e3809ca1c30dec0ca819d0139437e20f84850cce119a86ec27b0cd20a7286dc40104ce10421e5c4030795436620187b30795435e0f382189cf71abc05e82b89cdb190c3434e5f8dc21b7431d4e5b9cb639b472f84c31cf539b672d8e6d0982398a86ac4750c8610c2736c4c71cb739bc73684cd1cb5434e26484c51f7d434601c84338c9210ca45cc903117121664818858a19f1bdc37a87fea19b22ec42dc8a310b5432e315862d0f7d432631186250f7d4076339901ca18f1fd43f987f1052e0df411f82e4a18b1fd43f9829905c9141e2fe81050a0d430e200882704de1042860c8270c2942fe40d87d4a17b1b2c1ff80f105ad42ee36586bb0ddd18362fa880f0c1942e63c387970ffd42de17280b7021e12e285ac955112142ce082812ca16342c47da864d1ffd42c632386491f6d42be0a4852286bf0ff41af50ad907e22ca840c3f9210142ae01b842ea153107c033810f08d5429e05984b6a14b07a40f284b6a14718040cd802d03c60912850c8a5111725844454243846a090c096509f8bea1834103890710d7256c4355047a08e236284ec7af0f5a18ea074c6a70dc90396072801501d10a7e13d829ea13702cc25c501d84f64072846d0991f6a42347d55099a13213142618e76a1333f9c2688e6aa12f1aac25c84b5004e1ed431d50959c02424e70f84c31c2142463d885dd0fa9423e0ec8592a11b132c2618e5ca1171b2c37850558c06043c82a5089816612ea843c7b50a3e169a842d0851f6a133c73b5085899a134c72e50839ce63fdc2688fb0921b243c486508184b6102a83fc4030f7641f636987fea0f717fc20187bd0ffd41e639d87d2843b1c640a483128437086c117821ca0ef0cb4099815ca0eb19141425073817218c4317862b057607ac0165071810241be43b883f92ae20fa836c7b30ffd41ae40b87cea0d323b44b0885ca0cf20b4458442b882a10aa832c7c50e55418e020812701c5418620a8432a0bf037c104820d0489417645a892d928e24b282cc7c70e55221682c8884906b20d44a0872aa0b71dac0d083789197232c82cc9551161415e326803d0865414e38b87bd0629413e09a815ca08b093c116860b10da2584482504388361bfc09a851aa083057481ec87910af24bc42b5035809210fa5bbc1870ea606d4469c77d119b21944878950917f124404f48818f62169a050c0b101bd027e0508013013d21fe3c287950ffd20c62108830906719a41b58069054120c635780bd0971128605882d9056d04f60bf8025027604a406f413b827a04ec1224003800600d47994009a08621fa001d03501e201ec079811301d600d401988d31d1220cc820841d006a00bc004800320a612fc26f8f271a92351435184a1119a20c444088bf208a40f476f8f1b04f601b45bb8209041a03548274b77806a137c6a48435173e2ddc82ac6e30a0d414e0179054a067180c371850a96bb0b147754833806a00cc7449041006a00bc82a841d006a00bc0048003097e137c2718f271e6235246a28f2f0d46128446688cf106220cc44088e720663b7c13d8b5d0412083406a8245204a01a409d902720a52d765b28b5d16d2120416f8508a0670024003800500020a4430d853120663cb282ac0e301621f661628ee88faf1f5c3f487d8a02f09fc1a49016a0a7066c0d15051832a0e740e9504f848a04ec016504d8c06141a461c8831206230a825c2d905e541263f386f112be411e4b08930917b2554465482d905a22f2822c0070002197c148504392aa247a81ac0351e6600d446981f7022600bc16290349dcf1a943518ee6a08300dc01a8f0ea07f065c12248e9906a23a281ec009000240ee32e8450a0731a1c490c831124140de41888bea06b037c0588ee8a067160c28d503192ae2202469c035006238f241cc83911a540be4048778a05b255443f502b824240a6485884b926e212a0cdc19b033e00b2813c19d033200b2812c193032200b2811c7b103d2169a810c0f1023d407e35f80cb09b1407603682a0a0370d1409f8312a03340641c7838117e14066608838517c9405e09f870f0625405611882370431404e0f281e90975403e119823904313c267cf833d1e090c6e807831b065e3bd277ecf0906660c6c1978efc9ee71fbc3f481e707913c267848327067a3bba784cf0906463dca808c38d071e2702807cf6f06463c0a806c06500d20912216c4150859) (ReplayFast.packedGroup 6 0x47760c281b4a3b707a410c51d9848a0dc4172486d909621b28ebc8f711b543660f390d8a3ab078c0b482169197232c21851c1901e096430790bd8d9603c4482890b1116212c49a90bd2382047288dc7eb0fe21f52299d11b0a66085a8e9c573013d47463d987d4a39f1d8c3ff51cd892e472e36884faa3931edc1e491c78e261ffa8e2c6d105ad470e13090d6a3830b1c37751bf8d0e46f64908876a3771eec1e551b981e21b2c427513da27a04728dbc0f1023946d63fb82e4a367201c30551b19046185281fc601207d46be47785548bd320642f451ad80fa047a8d5c25900fa46a630791330369469e06e81790429469640c85e522ad468e11c8880a34321f445d515180fa45428cfc88b1091467611f81d2a3371eac24b8592a29345240da5199a04e0dea8cbc0fd09f946563de85aaa327110c8c8c759031e15528c7d161023946360f985a89c970b34725518b8e661f3a8b1c5ed22c5462621a84e8a30f06541bd51858cd2460e030829ea2ab208c8aa51818db21be28bfc669053d45f60e8809ea2f7061c0da51798bc618528bbc1e90b5145d636484faa2e719cc2345171847204b28b7c7a30b2545b612e816f042945ae2539054a29b4534377516984c6179c30a516784da45962ef861491f707cc3de85a890cf41dc4ae46f390ce23ea376c6f30fbe1bb28b1c43509dd458642688aaa2bf22ac8a5c90d0c1d17a62f4914aa2bb212c08f515b8ca61a628acc0b301cd455e1368614a2ab09b48a9c5e10c294546090914f9096242c307514da27e183a8a5c2630c29452643288aaa28f125c2218fc488f7110c23d5145a1a2026a8a1c0eb023d4506305913f921a24e289ec8d9109144ee42d8870a24f23a445b51198f461642884c6e705ed43e6814811ea1c322ac486913aa1ab22e443750d3922e2412815c259019640ac30550d180ba017c12250c1906e21ba85dd02b226d24ee116891a909f0474377884f127542de36b8508a157010406f9097803a025a847c64d224d421606a802ca1071b5c37c507d81e6047a83cc8070b7e182a83bc90d0c1541d60a48719062904f6023813ca0bf011c82f50458bea4112832c40521c140ee127909ea043108485b4967900a42ea4b2c64720c9258e842908292c317fc88c44cb8996434a4afc4d121a1256e01b90d492b31ebc83e4957a21228724aad10b21f125362fe90c0886710542194947882a42aa4a0c5f7211d24f620b903a926f09cc83a490f8842425a481c03d20ed23e640a9078894309f4250440b87f2102a16bc3ff05ad0aae13b82aa894b106425248af84ae4082226c4170899114e20b845286c30ff41b0429384ea0a4a147c275051d0a4613a8290851b09d4146436387fa0d8a142c27305090c0e13c8302885f1054217451988361462227c417089d114620b845088ab105c22a45158836145228bc41b0a2d163e2fb858e8b2717dc2c944fb8bf613ea2c6c5f70b1921464578850827322bc09c48ad915e22b2447c8af111d219e4578866909f22bc427422d921e08b2470c90f11c1228e48788f8909b243c4264865921e2192008c8a3002121f6451887c908f228c42348459146211244ac8a3112920de481883691d7240c4754935926e24d246fc93711bd1c264a6870891df253447748c9929a2322497c95b12b123de4ad88f691af256c46b489792b6225a444c95b1111245e4b089169077258441d48f592c223d2476c96111d923664b088d89133258444c491d925e2502480c92f1201228649788a091ff251c47f48cf928e233a44fc957113d21ce4aa88729057255441548e392aa238a3f3c9670fcd246e4b287e69233258c3f3491792be1f9a384c93d0e11187e48c861e922b245c30f4913922a187a439c9130c3d21c648e861e90df246c30f422d90e208b2436c86f04592146439822c907721b4116413990a204e2008c83b002120de41b8010905f20bc008482b905600422c8c5f70b2115462fc85508aa717e42a945558bf2155227cc5fb09f113de2fd84f689fb17ec27e44a38832128a28dc41b0a35182e2fa860a8c0f17d430346098bea1822892c27d224944ee12d911ca22b100c88a48818bfe2202874c40121d143c63f990f0a1ff09f487f50eb880643aa89cc3a721b544de12c860ca18b204c840410b82164312852c4212149429e21090a6a15f1c6485750898842422282bc41520ad414e13f9052a137108484d5035883a40d2843c5ff210d408e2ee902285cb101c172450b8c06142a159c27d05650ade13e82b6856b09f415a443f883a10fa2d1c5ff0b4512f621084bc896f108425b44b5884212d280dc27f2035141630185048a07180c28145098c0614221bbc40506ed0dee202837a86fb10141be43cd88060f321e3c403078d0f1620183c4854309ec150429d84f60a72151c27b05450ae613e82b8861f09fc187431384fe0c4a291c4230a450a6e13d829a88d3107c234455f8c02157a1bac40506e90de62028378862f09fc18b431184fe0c4218ac27f06290aee13e82ba88d7107c2354467883e119a231c41f08c5119620f84648973108425c44bb884212ea208c401082116ae2ff85aa8b4f17fc2d345a58bfe16922d4c5ff0b51404e21090128c2b17f430a4e7b84fa39ea10ec27f0439416e202905a906709ec4195135836244ce4848861929a2182898c03d0861)) (q (ReplayFast.packedGroup 6 0xd046b54d338f360eda689c403080a344a694c2cb1a51344e38783470621343637d86f3256a0be46868d1d1af634cc01d8d5b25ae358c6898d6b850a1bfc09a841b1aa609d41fb887510f621e44718859123a146428d904f02b61ca43958753030e1e8c2dc81d90492200c3be8b7712a20154451822d1056029c2c94d13822600ec68e8d131aa5358e08982f91ab600ec6a98d631afe0d1c6b58d13850a21ec4218d77024e344a6bbc055035601fa6adc3190682358a692c6ff20b11bee37992d50c661bec68e8d5b1ab11bee2028403244e0c6401f86fb1a2b251443e82848df71014201922706324b5437d90171a2a34ac39587c90a72349268ac4050806489c18c92d50c4a18cc37d862d202e34543b78d5b1aee1cac15e87c90a7235726bbc03f1b420a1443d88b9086211b434c4d5b8806101c9654d15a56a101480b803f0806489c18c92d50c661bec3fa823b050a21ec45c90610e5212fc29c85a71b3e42242608d848de7100c2028d77007e1bcc80b92d5244e1bec18c8345126e21e448e8d971ada1dd439446f39a6a35dc01f84151aa6197c95a82751b4624dc43a887b10f2216445c891d1a2a415c4ad8d8711c604d437f904f02b621cc28c851b0e521cac124818709361e8c2db89410eea1bcc0da4d159a3e34549568d5a9a2b00fc49b887b117221649758d9d025e10540ae906112b607dc25f8d14a5d721ec45c8859082a354c32f8403080a04d40ae906112b607dc25f92eb062e345600b802501c2049c68a52eb8df61c3c9754da388061014203831906820c3c18880250c661c3c15d8d610582368a975c4151aa609d443a88730d4a368a94ac5830945354e3fe87ef1aa64a52974c08121ca1a126accd59058235f2973c65d0d094b9609a815aa5c70a148d0842ea5c318cc15d4d9d8806101495a83170e1e367296fc33705094b7601b8431215a020296dc5250b514b664588430918320d446052d7880e100417752d588061014969c13f062d4b460c39257119b23340d85291a5222f3294dc03f25360a12967c057010549f601d81ab24f946f6319874a8d0746f4341529b90ee248494d52cd8d6a21ca8f2c03f23ca0a126b1c403080a35fc9548d62a59702c415d52c98806101c963c6af017a0aea489c9130d0d4af68de86849aa74af46a9514b905621d4142489da29622728dfc645237e24da962c5fb01fa08b2952c13306524a92961c83710f54b0629a8614a57f1fd411d85270a6a169a95ec405080e4372226c65d089916562ca9088a577155c95cc06308d14ade245869aa52b101c2009294a56b100c202814982921c6418b52b3891e4ac6022843ea55f19542459034a55b100c20392a6a557056c8918728a5531c3c18843b38f260eca953c0b105654a960ad903d126d4a8e239865d2543015c229529f8076056c81e8284a53b14ec3ce529b88de197473652998cce11a294bc729123a21e294ac6f905e14a4e8149266a5232c7c1c38bd0a51f0fec3d28916a38f1c5c8e3528d9d523e641a08f02a517208c8ab52898ea61dda8e5c0fd23954a1e474861e92bb1f344ae9285921a181a433c8670f994a0e05b80ad09d148ae12c80f32456183a940c0db04be086246fc0f311e223b446f890509fa1f7c933527f806a193c19b927d810649ee8378284a4f319dc249527783e61ef42d3527581fe04040165273811e022401651f1903247c28b0d161081549c6137894ca4df1da41be526d8b5e125c7f1526b84b247a2934c4350a91499e12c860ea4cb061c3a98552a4c70be438e8354a4c3409c016830706f149561c59254a4bf0e2c0c2875506c149763408c54a4b706842af525984aa06d292bc7530ef149560c2924ca4a7396c2658fad09a23faa928c147028609125d9c5bb0b7a16bc5d94b5b8d7a2d6a927c17b0425493640591a984aa46a2925c3a703a5492620181e70489491e2e98614a3f3043436b91f8a48b079c1e5524383d212b42d452418bda037421e84eea3bb01f48ee520b856e1b6c905523f8dc6043c284523d8632489c77e5217a42e10ba850d0a105ad48ee0f390eaa47348940f9918d07951a7611c912507951a6e34d86210d3941e6079824b20f248de814811ca3c7203c12c91e2a46b05940b9802c90db21b408e514f84b2453c08f52338082037a918c055052548be03e81b4a45b010c04c522b89f648a646f890aa44f04fc18751a7884610842d2508583ce085a0c8c5ed046e064c0c8916d234e4212912c4af03e216a2911c01f02fd46be402824b0d76031c42748dda35e2372910c1ed0489487e2d482392099487602380de92272484489521b908e22ea90cc6fb10e5485e3439215924222ca807c21b201e086490a812ca363098c8d852158086022c8ef5149a292102a8e4c4032391484e02190d1005948468688096a41f2184906c8a70815482e357904ca41309bc4139164a40f39dc1648f32a40b151c3eb520383e60f22900c26d22a720648a951ff90361ecc2f587d4a31b0adc15986af231947f6075883aa3f723bc48451f988b614228fbc2a71dd20b2c7b351f5902e1f528f9ce7b09c947c62f28614a3df40a48db51ed91ee241a8bcc263104645e28f5c2630bce46c28f4c0f30239479e2f584eea3cb468421851e38d9203cc42751e191da241430747138e261db2851c0d72145477e0f181e50059) (ReplayFast.packedGroup 6 0x176498e531f8eaa0d7a98ec51d263707a42d353198fee1fcc38d9110a62f12f427253158c5e189c349531380d61192988c23704620852987c6a709794c363358466a613019c122530784be04041224dff9bfe4c1c98484731f654c1e9838e009bff4c349838dfea61b4c247d2530b88de3c6a7c2cfd708de3ff27bdcdaf1c3e0b346ea4ed98cbe0a42761cec306520d047c04ec39da20cac7514ea19d420cac1948ec29d433a841a08f7a9d4b3b647c283411d493b6619583291db14c2623a84711fa54c1e70e846f1c114c161a28216a607471c18a46038c060414122530184a606c292dc52924b526e62d9860a936f26dc4dc863aa5ff13042c18c5b0b964bf647f88e6a5f71b6c31d52f981e248dc89b52f78d76201437752f581e61b2427e45998176166425d527381620ae2910c7ed0fe61f3a4b0c26512c249cc2ff9220a5e7098420852f1a04a074a977c80b24ad4bb601d83411acd126620b882d10e612641fb51e1901609548f09264a5d711bc89852d58b622d5268cc1351a314b2e1a38312a56b1c3c3a55041807641041425295866a0a12918c0412461448e0209122a463018485751c580820184093809b0aee025a264c6a3099145ce012801701bd45c621a80e2a23b0cfc88e514b8082049c04d512380c2049c0e88096a23b080c3e48d66a217010404e50f385224386816883ca17702c415b50af824e025a462c8451189428612c90ba8e4b1f1439250818dfe1ca2836c02502fd416609f817ea06304dc1815017a42a10c2718c65f00aa0a42715c25b1026438420545139056144c439444b8a22112c4154dcb81e6453a264c58308321324468883911d221bc007851a9b6f04fc18a4da3a27e1bba62dc58318b53686387813f06920c526cfc01721e536763bb894b1231114602d866108a1359e37f8d67209d366e249857e9b2f0954405860b1b0f44343be4d8580b220aa6bfc18704aa201c89a860a9afb01544154835906a22da6bdcc9716fe16cc64a428b851622ea2a6c0bd0d5e12f2279c70f062913c62a7854d09e613c449d4d73803a037a6b8c0f701f620aa6b4c37d0769056e0ad8d67a2461caa6b2c0fd2389358e3a387ce9ac335642a44157a19a055a6aec813210203f436890a09ab744fc3784923923a248a6acc423215d355e1a082849a8b018c2324d3d8ea6061c40683930816229c43088ef129606d42aa84730ef934ee3de81f3079534e603691729a6344343bc4d29902e41b263dd2150d092de61179170887b016c148402f808a012c0178d291b6900be0228dd5059a00bc63d843d008a00545bc85351c5534be16c829e8993029426492949a530b346e24d1d857e379a687cd0f06560cb46da4d0f9b6e0d046e54c7b808a38c402282cd1bb931d6333846698db18cc15c48eb91d6224a635c7f70df1319e3d885a298b318ac14f4b7986821bfc09a8201209e214c471851b0b02160c15f8e171bce22e635784ba8de7073c0e0824487ef1974239805708a10ece3d987d086bb197c91842fda06220ba145c85b02b50a263a287d083f71dac92d41f99a8a1bcc68e81f91a520a2419182890ca200fc6a9840508020a1443a887b11c6216445c9061051607ec1ad82fd026605740ad81a50766356217ec4031a5d0a2e01f8651050a21ec45c906110b221d443e8289051614dc69c428b8e8e42d420a8407080204cc0ae82030a6e14a46cd870706060c041dd83e107a635741458c668513194401f8d3106760a1443d88591ac6080c29b8d6683f7100c11a823b080a10040fd41f986aa34ec69481f91aad07ee5bc8c6b18da085c2f783d518e907e6328803f082a354c20183f7080e10046ad8d3d1a1e04cc142887510f621f442c815d03ee080c0fd81f916f2367c1ae82fd18ee31641f6828918fa03d42f0885118f6244488e42fd83ee2de41dd82fd1ac1356e2018d651a5f4ab46ad8d2e9acb04cc3808651007e0a1443a887b10f242d442c891d0606240c1f0872a9ac7057409a85291ac9356629485371ae235cc2db8c5a9a77358c69883411ad134e669c84cd1a7534766a28d1d255a35626b6c64f0e020a1418090b510e935ae09384870131358e19583291a790a26328803f082a09d4144914a98b704dc383851a90e34b1448d428b9aa609d4201840705150bf66a982750806101c20082fd07a6316c145c28b051221c4415869f01460aea6abc2bd255a355a4a9c8ad12a5356e1dd8bce9a6b101420083ae8b2b13842ca4895860622544384d2b84a6102a691c80d0ef2254c456840a9a3720342054b79880610142008c6b18da0f4c5bc4d198b06146a379c6f31a89344e0fb80e69a1b40b414846f38de619443258d7c8de71bcc96b4ca9802e009407146fb803a038a379c6fb1a6a354c68981131a1a00fc3798335050a21ec43c8859108624746bb8d231952354c01f8113066a0a1443d88431aee22e442c9061097e0cd401f8127256a100c2028d191a3604d4387815d062e07dc693c017004a039a654d2b50806101420081271a3204d437f904f02b61ca4395838b07260f846544d23807e0cd4142887b10f2247442c92b5080a10046938d23026a056c0d28d5b1a561bfc88587289ab7069420284010f1e2552689cd0d0df61bcc01f92b51a6a35b46898d8706820a1443a88e3026a356c37f85f90a31344e6898d969ab7))) (q (q (ReplayFast.packedGroup 6 0x28fc53c839113592d265a48249172d502e406881119e533de2e085b919ed50263a192209fbb19249a94fbd8d4e12e2714c6811c523f742388fbca80f02bc0568244a80b012406f53998ea6110c9cc8554a8071aa415b5401817209129edd02527b600b29ffc20901cd4ff618290eb27f708dc1bc53f98026007407343cd84720f329fbc80327eb16ec30553f38bc64a2a9f8c01d08cd1eae2fa87ab137132562dd85b1192941162d981d920894fbe21192771569315e1c58c56a7db1aa415a53eb91e622aa9f4c4971fcd4f9e35d86bd19353d0624684e4913b09549d789091296202c0c2889d1e82495228fc5d90a3d4f963a387d0a7c726241c5897ea7c309fc1be5229888648a430753df8cc61a5a914d229232d4f760108466a7b7058c0e946e58c5a18cc37253d9871a2f82901c30d24054f5e1bc8377033a0a7a9eac3c726520f229e9c1ef056d112622490c0a7a317ac3e748938102210c44953cf808e05fa9e6c1e7060a0f229e5c5ed043534c63a38d30a79309ec13f8376a78f1aa485d53c58fe61fb43e853c38cc61a5297dc6df25f5162e2c584faa78344cc0d753bf803600a4073451f8a3e4c6a4a6c5df12993d067a093568e3309fc21187190c754ef610580e6a7770c241bc47dd87124d5a3bfcf2108e23c4a3bdc77f0fba1dea7e5ce071f9611d47d151d783d208528cdc1110489237605a82b68eb3466c8eb91cc831f03f40c784430eb223729d9d3b30afd4ee67ca8f8d08de3e229dbc13520814ed6293855ea76714740fd53b18bba45da466c8cd0ef14ebe405860ea75b11cc73a505b860a416a951cf6508ea3d62870c1a106f93a160648e7285133a34742847305113d06870913497d706140c38bea9df30e8c3ce4ea590163142746cea51d1a3be47a050d39d863cd4744832d1de9231602b92a3118a0202144c28921a54d36340934c9df30cb41a08ef891bb237427e53aba6163cc2834d069036949363ba924ca69309549a453a9829a15227c2cf851f6d4c2e9858f0ea74f06148d453a5830e4e829d1c30521d520fe0c2931e905f020441f882ea743110c9cfc7530aa94e7612a889ca737203c3074ea1901e181a746cea51d193a167508e848b5317442d45399845213f244ec89d24bd3c2e23a84731e1549ee6ea8f0f08ea3cc203fd27b00fd4e5e01f9060a1cb015c87292e69b8f371c70f53958276068a9c9c3bd04894e463aa838b0ef94d2640793490c1d4e3e40991a8a71b1d2421d8656a6e305141224603820a02bc059860326ee14127cfc7cb0f8e3e7a978c6290c4e4bc222ac66108a945b60d0837a9fc300fc1424e639cfa398c2378e689c5f387c7fd84731fa9343e4058d0e9bdb38bc7e184711fc1371e7da84711fa9343e12c860f2052046221ec661087932c67c48df308e23e32657cf591eba11c46f14c738bda45b25acc79b26e12d163cd869a8513343c6e383291bd906de3f987ed051106ce0db821f03652bee3b7869a95db15fc292855e9597332c657838716992b1e5658aed158a0e145634aed87160e445764acb95f62f841c18aca96832d145f08c7307162d025a2cb5907220e145a24b5999620e0c5ac538b9662303c1c38beea7130eb404f4ef3865a3a02742cf251d0a0cb4779538789ca038a9c2cb2702a62d929c1c80b1b0d4e0635d86bd19c53cae7868f2b1e2a130479d537f80da0a7a9bec7930771477635d86bd1861234e3aa88d323b94dee02a9352a6f3197c718800980121a12869cd0f1bb9231e6ea88c71e1d34c63f987ed21a51c8e3918d310c1d4dde035855b08d1438601990e0a1e719848798080a6eb0adc9b9c015003a02729b8c7930cad4dbe030805f06f94db64058f0184aa183a6b9c0131ae53bfe77f8f011b994dae3d18916a68700549a148c788e23c6a23dc44308f6155447688c69e0311c4780534d90124d326b8cd71127d4da61278d86a26b44d43075367888615529b2c13f06254d8e09d817ea6c317ac2f780e49f5311cc23a8fa8a1cb439404050d38bc21f3a3d5c7ab21a54d7e02a92dca6bb4944291535b8b6a125c7f5535982ea0d5a6c3cd870c1d4d5e3aa877c9e1b4d5c78884c71e194d5e26184cd1e514d4e01b9352a6ab12240318c74a6a70204856d0ad128d4d46886860ea69f138484d534d8eaa1bac3be934b929624ca9a4c90b126a1baa9a3cf0f09a238f29a2c0b101c54d0e00e8098a6830f2c92281ef01cd438602a8e3121c2020299fcc2d0d7e314a99ecc1307be2fd299dc18723514ce61698e30a66f018c23353359cf613a2999cc5326630fac607532f98f610ba996cc1307ea2d8a4a4c9490ef14cae00e82b6a65302e415b515184a24542392c6470e49349619f8d249adb0cac6b652a580764a9294dc643253549f619a927ca3bb09448ee52398f7a48e20c8c2310321408620390209373093c4dc52f984b24be2993c12724654a5601d9294a5d7190c9754d29880634a2962c3ff2589492e133924aa39b03f48e6519b83c2466a92dc651264d491e3b5925aa487098c92345db8bb6490a4afc41512bd256e20a895a929b09ac4a65139820a42da811c81b227117fe2ff9022a64f00fc2174f4b8cba197c7a551598092137c8ac500f84be403a871c063090e438a992c6530f1e124488953238cc619943ff4d2f8cd234ba959c65525654c8632a9034a63b) (ReplayFast.packedGroup 6 0x14522e1c5f70bea170aa6ac0b30059449e2fb85f90dfe449c21945c38f8a170a893d1270a29534e05680b3209911362fd85f908991c1e89385178bee17e409a851686031c1c18054d18d46128a8fdd39b23f61552a67c5d124e1533620287610ffd22e605e88b88ce701b433954cb8d1a1a2431d500d90461b5c30a8f0b846614226e7c019004e038a151d00d05451dfe6e78f0b0efd532656e807d163d19ce33984669b9f37646e7846f1ba13b1e31586230d313ade8e383108e2b3b5475b84c11d8d1c4638a87110ffd531e1a090408e1b12448be42a18cd20a82385c70d0e161ffa4a9c257101a254c2055089a1121eec35783caa98b05a40bc9120996f204c65b475d91562434933475b8eba1d6c31d54c3881608a44538861245d5306220923ea97f20841d492f2a97b1b24377516184ae4582a5dc7530ef952e61d5869a874b0e948c35161a2c2047a42dc85b02b94e7e0c3939ea96f043c37194ab20a948be128922ea58b203c9334ef388ae48fa771c80924ce2424485894b126a1ddc719c7e50de116261c990c4865b1b441ff85f7114e22ac45288ef258a245c2c48552810f38cc1968e38810b3bcc7714001810e000404254b58cde1ffaa59c68117bd52c625e84eaa95f09ec17254ab9cf60b928dad1b506f9019e0338464a6971a04365934b251124ce36488090d021bc4499893911de52aaa56d161023940f60ca81d282ab00ec142903d02a952ae4709398a953108420e84e4a7bb18c49ee54a7a94e31fc1f58c8ea94f0f8c1f88ccca94b05bc10b54a3813601740318508a6974d2c37854a188d2019c826549f80c6026aa4ec6ab0969526e1d392f2a9331cec3ce54978e7652562f787d6a9271fcc3f486f8a9231a2c347909ca8872024a21548f8bde472e3a387d6996f096c8af415f8d1a1a2484e41599aca472c470888c800b057c00281588dd7125c36488050d7216d43d186eb1272228c4708593044a13ea5c6cb8d196d523662785b916d9522e8128960a5db193c9764d77806635da692c6471a493cfe3288f3ea83f202ca0f45a98f6216a29ddc765277520fe1c5883ea4071ef490151978da2465aa44c035126d147e3da851ea7631ec49d8516d8ed645b29bfc67326fd176e3dc85da8a27106c28944f18bf613c224cc65d0931112e20b844a912b09e444a51d9880e4762a43c74706ad52167cb8e5509a23e2272fc6e30842397c7de54839016182aa40c6c120ba10aa9e0c255278151fe72a8f55057e3c0aa3ecdb3289151ee35384b49cbf009c72f547980c64c32a3bc06128ad51d62e188ff116951ce05d859d03e94b8e328803f25c551c629c83549f9f00f401f8e889d433fc47e784731c31368e4078da31d4119b6336829ca283203c8a086eea8df300c610838917cd392e6018c2107262c9a6d9cdb30582392a6d9cdb31c7913fe322847300ae13fa7abcb29180a0e1c5f44f07985e30141c48be89caf3c1c72b82bf1ead51b66078e2b189536966d282c7059a3722a35c3e916dd51a660683e916d9519e60183e916c9519612d824f16c5518e1278255162936c66d6846f1b6134f61298d3ca8c309ac8745117a04a445aa2dd45b076d517e5948c2f07263012a2ec35728b70d941aa4f3f8c92190c79f54598c8a192c3288fc2a8af19b414f54559e66130c7935453806e423aa28c6ff0e55513e14e9414836f1fcc3f687d1036e1cd4888544d982a1af460f53e58fe64f92a25c6db2112505a951cf891be611d47ca4da7a546378a6d2cda7058236926d9c2c71dd134766d98d1d1bb541c602a84fe85c30b84a0144ff806a41c414240e989fe03a2a16c27f28593d3602b80551e994f46325828497131d1c9e84b1b97122e4c1ee8cb2962f2c6c58b5445995e371c16088c697130fa41e88b88a76b4ed42bf4b49901e511258bcb171691512673b82c31ecd511e00c802701cd511635e914ca7cb1fb49f25443a7361a046ad48119022102aa20cea1227f44fc376515fa2be4312a1fc4711ccd50f612a9438a87705ec1ab5439901e4532a1bc73d0f394f4e2538504a6a344549e990ea977308c411f812c96372c5c129824d16352e365dc83d507da2e325dcccc507a62ed25c7cbb907aa0fb45c74bb997720f4c664472390161c8a929c80b26a24bba7d7cad31609396e2eb87ce8997396c92984cb09a6133c7d74e6b892e39aaa1ac05b052506ce03e81b2a86705ec10d53cb82f64f2a23dc07d0d021d4c0c3847aa4af05340d84ad3a4ae2b4c1f08afc924f174c8bb485b90b6249aa0fc80d283d495e1ea83ed15a1254e4a99256a8630cec768542f84b6183aa16c7fb0059361e40587531b0d3ede7db8fd708e23882a15c16d21d94fee18293fb0791115602d8454a853010404c542784b24e0a9b4c80b26d150961178614a847117c03750318e0240c28c5c7f30fda462aa10c2190a72084aa0fc80319b51fee3fe87fb02824dc265bcb97196e0f8466d4b8ba83e2ebc1ea8b8aa83f0fb41e98cc29f033e041918f34a83b1fcc3f685d71ac54b6e335846a8b574b6c2d54efb9d1e0cb477d541b8fa214dc3ea54198e1e0c4aa0bc1050a093a9e1958ea6a82b04040375413999633cc1c98b4c962f096c1278255162d32266478c8b0b623222a08c66b08c5503e7f684c11f8550367628ecf09863aba808d40d20222f841c989a6a81b)) (q (ReplayFast.packedGroup 6 0x1042acac9f107360ba450a9553140a09443648a212186284435d9438ab2309844e3558b93f2366c8d795812b1627c44fc839b235e366c4c285ad2aa656444eb89e305d2277cac9c6c925ee24e4486913721862772ac8c9f90736366c014863525e61fac3f493fb057251f4ac7c029003617b4071558d84b24502ac5d58b1342273413383a121d1562e01580230052107400d84210be255e4071908d13620e845295589a9ee38cc4d45587939a17c4071908d14a55606ac085ef138d56161f88a20ab032884abfc3f113dd46be4fc957f05d246ba4d5c9bb0ba226aa8d7c1f70052006c06f91af07ea2afa8d7c9852aa656048d7958387ba29a28d7c3e1235e2992ac0c423084217444c280c70496554c20e83f5154a2ad4079811d109223648ba849709d22a62abfc9f91b360ba42f089850b5a554c50880c7142a44dc485884b24d62812abec22f082155b679e83291f053f4e4cd898f0d02264c011841d0036107c7e98dff088602642b389949b3727e4ab68029003655f46cd5577aa22107420f84929b37366c72b821a957355dc55c880f157955de404880b156d395e29f87d69b370ba472b9271083a107c6cd83ad21ea15d43cd95769b37107c211957f02de05ec6cd81fb076955fe014801b2afa086a6cdd511083a107c0b790f51b35395e130802900360ba497988211cae55f6a5480e29caf00a431a90d7043650cc15c816f003600ac0118029083a108427684cb13622a6454a95170d76395aabdc1e7062d55e613090e8aaef37fc4fe51cf8d76281450e89a313e227f436491ceaaeb130c7f1556d8052006c06f956caae727340fd89d8a0f3031c83c55719e7a3bdc1908f0498cf10842118c66aadf1b24a1c556d883a108427684cb140155ae24b8a46a35f03cc36491aeaad355a42dc85bf155d55a64ee85b113b5293e20f84230eaa1d4c52781fb14e1559e0bd8548aacb552453955638bda2742ab0c2cf24d5557e8f58029083a006c210955d81be139a2d4ca6d131a00a400d84210bd216a44e880e114e60324735555b8ba65522712c5831c495566425890b2589554e3719552aaaf29843d195558ba229ca46fc44311be464aaa9c41f0842043c2855551846e08c410b554f84660b927b6c41f08421b5c2854b5d9eda2d7479d4f6d857a0b2c7b6554d854e467aaa5c6d70a0555260f491a6a33f49ac8cf8d64869343ac3d983490fa540ce0879032a60b0f2c1e287e9260a4bcaaa3c25d02da085aaa2c3e313f1550e1308216aa831ae48a0553f84ba49228ebc25d23ad54f67cc832f1e6954ee18283b8aa73155c2a455378cde1dac95c548b811e522aa4cc815293154d605d84bcaa67166c2a454798dae51e2a98c38d07062f92a97c185071649628cdd407233551661c88bd0a7270dc49c951bd86960ee279fc62323793c562618f8e9e2702d405b86b08e73516479f8f150c7e3c4a397c72f0e7218eaa96cc5107222f7a631c38318c554ae2038107017609123afc75f0ed60ed21d9c81b0765539e15b82b30d5a0f22268c4d11ce9479601e842e86071c0418150698c86197c997458f8ca2479227bc18720d24e7a224c6d725b503ee08294e681ef125c0ec8941019a163c3f187a70f52135c10384d90a2213ec27b8649007a03dc07d8448aa531af42de9140aa4f17c42775525890e48fa9d7c259275d44b68968004a1c31dac870552388ae5392a90c267207953c635585970975527605e86af056d4d362cb949ca59b191c37f92cd28a14aae061882a874b1d841d251cf87164d32719c82129e1316631686250d31180630091ce8c07471c18b45218dfe04d495541ed83da14842d2450784da02cc28387fd0dbe180a250c25f042d048616c8c590941046e08d8221024122a640488a71152252c49a8e330ef9547e1fe818510a1547611b83c8a3db16bc24b859286131d941bd837d06120ee22c9c60b23da164a90ad21512b5546e3d990bea6570a7414d862b265544fe89f9136a9ef2084a7b5077901e41daa8cc5f10fad500615980b52801356e4078d5b2589545e5ea8391185d483e2f19270936729b4535802c936326cc4d8802c96a7483c9ec8b52a41f0e3c1c98b3c8603094c9074137826e0c02268cfb309a23fea9cad3950489486e90d80ce99870fac1e88cc2aa2b1af435f8d0aaa2718ac3118694aa2318bc3138694aa1f18ac3118692a95f09f4a57550d880e208c36c87fea6e310140cc93712a171d841bc5509860e0dd2a83c6550cce120434c5505a3be084a17ec2fd0521540e32f8684aa03100c2028345061d456e3c7915a9593094c12b8ac88ebb202c3ae54ff8da2063a68ac64f1a2a5142a7ec6ff0a3553ee5988b6f02a62f7a436c1e904c6174c10b473f81e221b2398c73f0e6218ea370c4070dc21ffaa7cc66708c553b60f894eca9ab0104a6a5195a32a1422a7bc3a325e553d606084e6a9e707cc3de83c8a9e30eb486d54ef8cce4ae2a76c1ed005953ae36b93dea9d3097c85948d38716234aa12c5030a0a1fdc8cac23f0abd17460f991948b5320642e894250b511ed63da87b90c75539e36b904ca9cb041428454e385b24dfa95dc4872575538640e86f8a9bf018c241809ca93f0114241949ea9bb121c02181c70131536e08980e4a9b302cc07154d78682522228ac6ff0bee17e428a52fd8bee17e437f85c325fa) (ReplayFast.packedGroup 6 0x226c4a588ad01fa278c6d185d9156a03e44f1817b0632078453481d7155a49942c48a5f060a0d441cd95648b1326344058255071654bc9c89549036200cc3208d6683af07840ed880b0826107420f8421084607ec2b18a5f15160e2c41f952f272219fc33d95490e022254239847509363e8a07ec421084603f40ec81d7156a174453440fd93860954560880b01ea16b43058911115a241407cc9c3131a2b0412a85f501f228e42c485d281f30ffc41d80f101fa555a07ac9c3131a2b04405825512fa2a4430285f50826107420f84230a9205340bd89e326da2424483886111de21acac295832b16081c43881b1035e0e4c1c580310ba6297c51c81fb07fe2ab42bf904524ca11b407a80f101f21444417498d883e108c0c38185131921c6ac2841f0842108c55a93ef234e168c534823704721fc43cf87f307f60f4c2af850b0ba62ab455288711471562e4f1841d084216f42738a98ab07278cac282550182560c103558583aa07648d38ab4ab07278c2d993ef2b052a465488a20aa93202c20f84230ef24bbc3aa898c95232a4429b95489463107c2118a2503f628c2ab9c41f0846281c0fd89f0aad3107c21187530eaa55ca438c1870ea621c2aa4d585100e18142fa841f0842108c2df9569134227842e891a70b4609544e781d5046e08e43f8879f0fe60fec285855f13ae27640c3875310e227241f585d290e31b444384a918a6e107421095492b0a13945485585805218d41f585d3056e2d72abdc1e72a8555962c48158952316c42dd8a90aac7174c4d25557933e236c5525555883a107c0938dfea0ef41dc49c551d8d86140aa1ac1050a15299e3d287a314cd50861fc83ff0ba628ca942c6c90d96473e54f9553146528a607980f11451467e2f189d6a293178c4f050ad8bc6274a7f0c175074e0d326d1cda30bda17bc54c4da393aa17ac4f14d85874e430a633c6cb154129ee1fc83ff14f3174c5114a7785d6026a11ec23d0ffd29d63288fe0912319343808891026d0dde3b0837694e7079c1e240a7814e36121cac3fd07f20e52538c01111aa1292536c0f314da2914aa98a2294df201c8224a6d81e203f44c388db148929862e98a2a949f281c2218a04947f0c141bb83750fe2547251bc253101a4522516c6cb0d9228a65169553151927e6aa98a3693a342b404149b38cc250d24d6c7f10fa1263652f81fb155923de51089e712ce28523acc3fd07fe28922f3c5af0eb10bd60148635056e43620acc2f50bce29ec01580230052107400d842111b605648e789b291b7107c210941682b3179c53d815914e616a62eb8c6682b316a45378a750bce29ec2e98a290b5e125c8e6875911b6236453088f7120a1f6c4e890d9054a05623edc9410fb626e22d4c5e714f6480417ac5d305ea179c53d8023003600ac01485a9247626ca2d4c9ad0b5229d44c682590ba628a42108423019646dc8cf8849054e236453091cd2aa916a62d485e70bc229ea2d4c4bf0bce29ec6338a73149a561453785a914e9257612c811c8bcf25742f38a7507ea27442d685b12ac926b65268a6e92bb25741fa89d113f217b44d649f98bce29d440385d3145227e40608a3f2b16263251fc95d07ea274406d89ad8d7e29b24aec5e714ea201c1fa89d12aae29dcaa48a730b6225742e98a2907fe555c2f38a752af629dc1fa89d12a9229cc2d88da3149e29e42b28a71083a108c38e8549029a05bc0bd89ad147e0ccc6bf4da3900e17d4942891a94ef558c2f38a7514da368c53b83f513a25084aa48a732b0b1084526926d14dd50862f38a7514da16ec6d18a770ba628a4ac294210182293453791cd092e236c46b84d8a843179c53a85bb100e181c6d18a7707ea27442e98a29120a23648e68a6f1eda08e41199420ab1703c4ac3c259246f48dc305558587ea27442ec8a72aac70fd4ab14da38bce29d4ac285ad0ba628a43658da2ab0b179c53a83f513a2552453985b11fed179e1fa89d12b0a179ca54558587ea27442f183f513a2556c5398a6d0b6a46c453b95818d723fdaaabc42108461e94aab557b8ba628a420f84210d861b442818a6eaad73f7c2378fbea6b7107421093bf2119293620f84212a95174e2e98a4d26b60b9c53d83f513a14ec61c88a1ca6b7174c1738a4d0052107400d8421247629b4073908ca477107421091cf8bd61392526c5d305d6174c17391cf14f629dc35d955314de1084211923b0ba229cc52685ed14da1aec21093e8a47729ec1ef8a60a39f174c1738421276229ccaa98a6f05d629dc6cd8a6d0d7a4fa28d7c5d92a91366e20e842101b617c42764a4d884227e406d935b14d927e620e842109da132c53645d3aaa618e401589f91b3626148d7958106b2473c18982e9138e55ec5228a4b0ba624e45258a450d9200a431a801b25ee48ec52645d381e616b448688e1226e45d452485e70ba655ac521557b8c720d640158313003600a431a9585247748ec2f882b901c651f28e7c2e906b2561cabd89c7034a0d64aa9841d083e52fc87a9511142a288424991ceaaf7561c4c285ad2b16268c130863900560e9c0b6958f069a55ec109558baaa626844eb89e313be0e9cac9558785d2271c8118029083a006c20f84210be252fc07190f52a2242342498dff14f956068d789f91b362614014841d00361084ac0958b2b2a206cac3839b2b22)))) (q (q (q (ReplayFast.packedGroup 6 0x10849c382148b130fe41fd83ff0ba60564abd8a268b0f17e42fb8aa683b71e7c3d287a314ce4f340ed8a83132e2ac45598a590d02234a27dd55b0606098c20f8421042e075411c893b0a0a26d40c38a9a8607008c00d8099262a17ec18189af15122a1c540898f1506061c40187530d9203cc12887a308f6246c49d88f311c249942c384fa88f70fe41ff8a608607107420f842306061264221847b0b121b3403e899b0b1a2672366c41d083e108c4e089bf0b1b1a0471485831fb1162620f84231c1a160c705447b932e2ac44dd847b1565126631c86270c6a1074317841f084626dc555899515522a9c03e86811c4a38a2181c6390c4e18d431784210606110c4db8aab132a2aa41fbc07d0d023852181c41d083e10847e542d5883e1084526856f05aa0fdc4c0898f1326556c2f191eb0ac2265c4c8830313290fde2b78823149a107c21093f32516459c4eb89d313aa173c2b089db228e276216ac56f149a18e401580230c4e00a431a862f0036107c21082d5134226bc4da85612ab6178c8f589b7137626c4181c443092e16d47e442d5822629340118413083a006c20f8421084602642b082d5233e275c54d897714fe557caad817b00fa2a3454e85b51c26388c7068dc11c06127424d85110a1e1114223803d084e430216ac319083a108416a89d3215a556c8f58a8314fa125c2da8fad0b1e3ca216ac41f00fa0b542218e0885ab158421089d92ab6178c8f58aa7151e125c2da8e1284f301f40798251030e4e848ae88f083bb060c011841d0036107c210842313862b044f1955b02f6178c55a85490e3a15bc2b08a8b155a077455f8a4d27e647ac552899f01322a64221807d092e381a0eec75310121a043bb8951129e23cc49a93a5154a554c8458a388307001c0fb83f5157607740c18a98844f03cc07891ce83bb177ca5441db8842108c4d54183897e4d6a07ec39b01f30c141a840f5883e108c52a81fb1535001e07a83f501ea201c548802b004600a420e801b0846001c4d0817b0a9216b42f685d9136226ec3d180f9136a125c303890511b223d48e6916f134a08948ba89bf01fa0bac4bf40fd900e181c48388d7203d03e64e085f50c72189c31a862f083e1084aa989a507fe03f42b188db136e25fc3a982590c1603e448240fdaaa626941ff89c10c0a17d420f8421084615fc0fd86071352241448587551096245c361850b01d604144bf825901960472003c007143903e6a8e8916800f001c007c86112124db2003c25501ea201c54886050632104c20e841f0842108c07c81fb01fa07740bd85490afe16b42f685d908da182c4848905129623d4003874f0ea21d4c4bc8a8f154e003c3bd8721030649640d8803303b6214c42b882d10e622dc24d843125423e8a0edc15d209e076c88c400f883e108c0fd8753151e1f8412a88070c16241c49787710d7e1f32003c255100e182c484894b11de107c21181fb083a10843be8227000e003c13a827912f625e44ba81871afe4e7c92c815d10a6215c41688b707ee256c24b8f751e920d947c34227900e0954305890912961de4390871f0efa241447a88ef0826089c3f1865b030649640d8803305aa49945478aa722321634098849b2276057216ac0330cb604d48278853105a238c43985190d9a0fdc9cf41838826088c0c38183151e2a9c88c916f0a32126c9434227900e0954305890912961df43bc890511ea23bc48685f5044e126416a81b50456061c181449984aa201c30589050bea06c46bf822b06074dac5534227a4ca2a9c3d19119044e246a16ac0330e3e2424477890d082610742108135209e214c42b882d11c622dca7e851912b61e8c9cf891b00ae0fdc6ba849f1055077612a88070c0a107420f84232ad227640c39259036201c40a685490afe075e2d6860b1212252c93c877c81fb2a441bf943b138d03e607c838b13e103e612a88070bea104c20e841f084603f42a485ad0c162424482894b01f223d4a9781b5139a25c40c082230456061c0c185ed0bb2295c5298a590abe1e8c8b791190e9a245c24d81d70ef21df432d85190e424a1a07ec14d02f606c40c289cc81f3095440385f50632104c20e8423113603e40eb80fd030a1d5441f939124be06c43bc82790266190432f8055029a00cc827854910a616b481690b510e6182c76c81dd120a1b3c94740fd900e03e40eb88ef04aa0c64209841d084627344b8817b0a9216b42f685d90c16294c52c890711ae03f409a803302ba214c42b885911c622dc4a18519273e4bbca5d865d25d61c84966849909a9075e381871f0ef103f612a88070c16241447a841f0842108c0d88d7f0302088c52b916f0ac6157c24b8a510fee295403e850b020a262207cc89b11de095418c841d083e108c93280f9036206144e68a5702f6158c7588ebd08e2294207cc255100e17d4209841d0846053401985490b5a182c482891101fa04c40ae8853216a075c07c81e103be07744b88a571056158c03b8a5083bb1d5441f83030ef1075e2098421084617442ec89cf12da27340ee8d7d24bd03f647a85ad00661084211911901f217442ec89cf2ad22734947877d107e547c92f82d50cb604cc028829102ba216444140f9883a107c2118aa714b2158c9c88a8308e611d47d340f59522270c5608255101603d42d6860b12122414488886111de) (ReplayFast.packedGroup 6 0xe4c980814d0a9217841f489dc819b003c003814f0e8e061c3e687530a9610742108423069201644068253260205342a485e10bd6277454988db153e125c08a82eb156e4efc06686bd1cdd0456519832d08150166003874702b20bb4abb857f0bc21f5a007c007029e1d1c0c387530a96107420f84230c0a202c12a80590afe003c08a8349036205340eb854886930dfc1c9946102b10456038925906fe51844ab40fda266520a02cc605029e1f34140854b000e0164236857e80b309544058747030e17e420f842100b205349b691e1226a242448280fd06fe0e4c43088ef11ea07642d9903b0ba605640d7939f103643a411782330a721f4c1a4879f0fe625042858283208a13c408a899285070fec1ff8a2680b309543a381870bf2107421185490b5a520c02c80fd9212226c482898101fa054441d80f301e2275caa989c882a307540f089cf21d64e8c17c883f139903f61fc83ff0ba6272202cc255083a1d1c21185490b5a520c48488ef24ca144428789111016061c2fc81d900b24114a8f83f907f60ffc2e98159144e03f4512405984aa10743a384230a9216b4a41890911de4e7c2f587c1050625a402c93e30726056407e83dd1315016602c8255030e1d4c209870324a6361c0a8864104f235c4395428384aa520c48488ef273e0164485884b10161f0451480f3019240ec141925304f2361a141c1ab023509e632088c11279053e0c387cd0502001c2d4802b003629ec0bf89cb029e291c4c382791492202c5369044829f0a043e6801b005605fc4e58753030e092413c8a4923c2202c4b78a7b000e1f0420988db148a13ec381885f24a6361c0a8814f0bae1bfc3208a470e5635c48224279800e107421188190bc215242b7871d148209e48ab898684f309e45229553149a288c1418a4a8f9b0a0400387e1134e1f3400387e10bde217c2f48a4890bf061c20e84231016095492991350e3a4ea23f0c5ef083a108c3a395668f9b0dfcabc90108f4b1b2c36489a52aa626d2140c28113451dee4d78023083a006c20f91a52abe026498a8dfe8eef00ac01180290036033406389b1234a25fa367c3ef13410a060c383910ea60a040ac880d04a61b3c90646eb902e4742367c39110c2252c0d8833f0ef10d0e04c8dfe85030c64003863900560a0413085ef0d9e085caa881e7062a55e420485d322360d0a367c007050217bc72b4343a23e35a2141c80926950a060c3839106321d4c003802b003605fc36787030502092437589dc85031d4c1c881870632006c015817f0e0610242e980290c6a0adc3e0841d084606c442e885f10ca23b444b895124ca4e7c3bb85490e3a4b443bd88090f4a1074210834305060a0415e8e971d32130423784310b0651d21a1c41d08420d0c7438e8307de4bfa3d2c65d083a3acc745846f0c8600fc63d84308eef17843a8c3ef13b91c0e20e84231016095446681b10e3a21842a489090b5a520a375c029083a006c210856f0dd64694073908d13a91bae4e984090ba600a431a82b70046006c06f8981013201f46d28d1c8d9f054c4e346cd849209444c0432b9d023a541958e9e800f001c510467d94a21a0452e458d813a37fa2c4c41f0d961b4452591391489161e31c86270c6a18bc20f84230ea61d544db81fb135113ee9d889ee800f001cabf43f784aa4fda181d1870fd610420c1c6270c5e1a62003c0070ae6060c51042d58da248a20eec75326d1060e50880070ace05d4313862f100e077412e91af140e287450587530f4616c42bb869905aa27f40c18303120a181a181c9fd140e008c00d88d911da236c5028a4f2732465c36489e714ee285216ac9fd100e17d4011801b083e108404d898520a2499c4f8890507fa237c48b8a050d860fac2858159047e492a0eec3f5138d060e20e841f1bfd001e00381831421076e41292f28307060c20f842103ba0b540ed856f262a158418189e113a6277c34083f70b9e177c4ed89d5282e1bac4eb43f793be107421094a913aa1ae4a079008860715bc98a826d0606104c20e841f0842108caad817b0bc615242c494a9210a1c7453383f709f62a244b98a81150629f42da86b90e2a40247ef8fbf20023fac33c867d25d6143c24d90d489f7161c36686b9083a13ec7e18fbf0d0216d455944fb883e163427d46cd952e2a3c51686810ea636722c6c4210b6a130455986811fd913ee804846f1fbd0fdea54955b083a107c5438ab1152a16d435f956b2011076e2b7818303ba0b54011841d0036107c98a809903b637fc4e941db87ee008c00d80990ac2060c0ee82d5262a0c0c20e841f0846556c0bd85e30a92076c27d825304a205644cd898f132e482471485b5132113ee20e841f1bfe26ba1fbc56103ba060c16a8303083a108c8a489c113c226740bd825103b61522181c80510062af20edd55b0606107c210858d0472076c361850b154226d44c98a9b14fe2a8c365868100fa28bc5bb83930ba5076eaad81db0b12161c181871d09f61b341fb8d9d0d9e266c340898e8d9f03c436795530ba626d454d8d3d14fd1b3e51a868114551b364ce8aa301e227e227dd55b03b616340ea85890b0e13ec10d80c107ee27045448aab133a061c03e883b0933212408c43f78046006c04c93150c72189c31a862f08421d4c4db899515522a0424c83f68b1b098c014841d0036)) (q (ReplayFast.packedGroup 6 0x26846cd89b0822f202c2fa85a9083a107c21084231212241443081af1bfe01c408b89bb1352161c4df89b507fa1a043648ff11fca161448b41178b521084211952f14b2297433e8a551fe23f9408b858314a617ac7fa41af920a2364484894b101626bc5288a7f030a0e2c9c8925502a200cc44e88c5232d060e40585f50046107400d841f0132056c7e98dff120a09644d78a87150611ec5288a7f11b206143aa86c901e620ec2c5891682b74db49d7897e82a3095489a414f8ac603de066841d083e03dc0a7857f2a22124a0a7c00f019a001c91d8a8f0afe1244038800f01ee2aa40668a110c6a18bc3138639136e095400385a9154e107c210936d24aa242c425811701ea505c28291431329045e9b6890511b249b424b91750a6e3f94114924d1fd103de0668a110c6a18bc00786270c7226dc12a80070b522a9c4bc880b0826107420f842101ee48ec5268a8f153616bc93684970c1617bc7e28fab120a27642bf84910a7223d44a08fe51d8a1ea43d3864325d6197486a40f7819a284431a862f001e189c31c89b704aa001c405857f01ee16b430589091296202c20e841f092619dc9c8957281ef16a4553842124762934547926d1535033600780070b5218e401186270c6a18bc00d84210ae617842b08aa70ade2a044db80cd22aa29344ca80992abe2a6c03e8a8f092e3842066c00f000e15cc2b0856f15024c548a98023083a006c20f826d068501662f786ea801f001c2d4841f0842003c2b98059155e03dc91d8a4d15262a7c24b8fc50886033207bc007001e15cc02c8ab7250a2ae4a1085a9155e1d4c2fc8421084615dc54293150d023f947f88585209103362bb8a8480b301640038029083a006c210814f0bd65574003800f029e17ac07b880b019a045c9338909129609640d7871d24a64a241bf86812af205641e883e3147a1bac525414f9016045c933890b1096016400780070052006c071814f01ee056c0a8816f0435056e12c80c7236e056c1f485d282b70fbc5114151800e003c0a780f71016045c933890b109609644e5815b13a9053e405811724ce242c4258259001e001c3e085ef029e05441f78da302b70f8c06585d3236e27220a8c2591486272c06583e9236e29e20a7c80b24ce24444568747204605d40ac83d1218a0e241bf83e906a2273c18289cc822f01640078007022e17bc4c083e907de05648118986822f0164003800f01ee261c0a7898107b20f944c585d302b2099c08b414f80b2001c00780f7130e09741f185d302b2045c1eb898a822b0dfc97740f7883a108c3a381750a91033602c8007019a263c08a85eb275e242c4258259083a108407b8a2b29ea46da07bd3af122222b42e983d1218a298c1f483890f66274c07b93cd14a104564c793af1216212c12c85a9150600a400d842114fa038c06591b71456554c7358a7e819b15dc0074059801e15dc2b980cd150a033400385a9001e15cc5578115034a1f0420e841f0842108c0a7815114921d1c0ba93e50a9201642f58a9f1526110c24b8fc71f9a3ae47d1850f0a2200f4213815a82a30f944ee414f822a0334007800702b2408c2b9875114910456066800f0aee001c2b98a8503060542066c00f000e033408a814f07c627ba0d7c41d084605bc2f78548829f202c007857704ca1d4c00385a90ba605640c18117050605440a78a47139628f451185890f55053e0a783d7139d05460b785ef2aaa086a0a7c80b07b2093c51382d511b6299208bc639005618d49a890e907420c4a08ac0cd0aee290408a83ef13a504562bb80cd14821074211816f0bde152438e81150ba60bd41eb8a62822b096c1c7925281ef0f8c52040cd901616a420e84230e8e1f84811817527ca05642a4942f0bd615dc484890511de236402c8a0114160fa44eb89d3092e4e84221822909f1016620f84212869003e00385a90056008c014801b083e108414087cd001e269c4dd89a10e8e076406688d911ea04544de880b0b66093c02c890710d6235c08b93e5029e26c407b9435136903de4b5841301ed053e003841d0842108c2f58549029a53d481d4117934225fc063897f0b5226ec4d080591216212c12791b707d2558a08ac00f0f9a268400385a9137600ac0118029003617842b7877b136216dc900897f01c23a12066c0070b5226ec0ec87470056008c014841d0036108c482886900b226f42f08549029a15bc3bd89b10b6e03341239152819b1ddc1034059901626e2007c007001e16a4505400f800e053c3a381870f9a1d4c2fc841f0842003c02c80cd0d9a04541fc880d072606d427b885d10c222640eb88190bc234c43e9879f0f66246408b883b01d613d42858a6507a6275a08bc1d902a104563668747030e10742118159022a217442481af036a05341bf8549218617ac4ee89991526089c064811683af2774a10899903b2089c41d40cd80b2003c0038349019a05641359153142103360c38a3680b3003c0a787cd0a96001c03880cd10ba218445381d7069201644068d2a83af1b3408a880d0726102a08ac6cd0e8e061c2fc854b0b5200ac0118029083a108c2e981590802206c50885fd0bc209bc86185490fa60e6c3d9875903ea27d49ca81e123f90336038800f000e053c3a381870f9a107421180cd0d9a04540ac8a110bc2430c2a4837f24ad04563a3841d0846) (ReplayFast.packedGroup 6 0xa2613e828923c613e616282cb1dd10a2613e8288803300645064289818251f2137c8170df1026679882bd1ec900664f280190132040ca5787ed22cd026604c89e5104e006427c82f68133279400c856f013109a613f827d078a0f1c11c87f3295d026627c86290c6202642b88692813313ec13f827b04fa4594118823304de09a48da809927ba09fc4fd8dff0ae214ec29e83b705120d4c4f544f984f609f436c882305ca08cc8b2411f891613a200cc9e5003213e2013c23f05c9006608f84fb0c6e18a46e7802709720064846856f087d047e31b84fb004e12e41758103295e1fcc27e9447124e17a431b80270972280c504811f27d113f63f691570a6a423227cc9e509fa0b9c0818a6b295e1fcc27c827d288e17a49228cc289fb373c27c44fb821e1b8ca5744f984fa51f227bc231082113d6412841089e305ec1aa447b8f6223e2221c3372ae1109e13f817506a5108e36e82e4884320348b0441f8fe21facabe83c8883b110c46c88ed09fa1f949b340998032008404c4413800e2de406b91de865b1d540c288611136252c0d8883f0ef2053493142f58dc63ef216ac5571a710a0e1e483c5048f1ab485d422785b20bc20f0c7810f161ffa0c7ccf1174616e467441599a7254dc8c341578cbe1914343411f93fe284c35c8a1e822f00f409a8157086103d6022809a80530f9c5d74023800e1edc3dd94ca803706843b58aec800f001c2ba80f50052001c278815900360ea44f7401b848e03d412a811f2736242c49a84f10ba6056400d84230dce109a00dc247034a00a408f86e703c2001c3b780230c4e1074317801b083e045c1418697013a37bc6f88dcd253637e208bc11702b2091c07a811f101e00a40f0800707520e8c9d38a3a822f13c407ac0070aea001c17a8247034a0b52015c64d086100a6113811f000e18e431386350c5e0cb407a89bd07c6174c0ac89a5238225fc014824f134215942ba88db2b1226dc4d794ff136900a607a811f065a26f41f185d3134a47044bf880f0f4a00ac0118029003645345a486bb1362270c6cd86ce81eb047c1f185d3082609549cd89051116203c08b8229030a061c07a8a3105ae0b148a6411783c246a400381170aea108a08bc071023e09549cd890b126a1b9c20e841f0842505c0c781170de219dc24989fc88270cb4003857508f62a120c7c413031d11ee0d2846d05ab008c00d82d508270784003841d083e01c46ff879b082611c47c4434984b246e21a1c80f02a10b5604e818f83c2001c20e841f1bfe1e6c6f9411f88f6008c1a1801b142a27c40c789850506026c4fe8007023e268c16a8a1109e205641d68348823f07840c2922f04a2218c425811f20fa03ac7b68a04831f001c17589e70aea107c0038023083a006c4fe818f013a37fc3cd8348831f107c89c8a050da2001c2b6818f140d11ee003857908f513c60f08cb688f7001c2ba847b13fa001c1a1841f142a44e41758a0513e2279ca7f8565140d11ee21189a28687001c1a1839f0746089c141879b0036008c04e841d083e55146ff8a40884727f403e898486872854113847b000e13c4140911f2aa6107c21181fb068513c620f842303f608fc7b68343850643d40f0841f134626144fe8a4f068511ee0038575083e108c0fd913913fa293c209c1e1083e3e321a4c1e11be50d0e03e8df085ab15f400342479346089e2bc800683c3001c2bc89a3065a07841bf80070c7200ac31782d5062a089c3b082470ba64f5a123c24705ab0b543738413142209549cd890b126a0d0c1bf83490ba60564213d46111ed104e16a86e705060d0c0f0837f000e189c31787610826056434b89f506a20f5451042d586860dfc20982d51421104e204841285ab095420f842706b20a0c1a1815910262854ab989fd2272281416a82eb13cd109e213834902b1109e1a182ed1429104e003815907fb20841fdc26b08210d0e141834286a32054a1b4349870e27c21a1c02903c218d41a182bb0046006c0d28099083a107c4fa89fd13ce0a9c65743438046006c0d28099083e554c2e98387140a55cc4c289fd088601f4704432d8ae2001a190c32111210bd62b88a8483c307841c389f1000e1d840f0838d06fe27bc9fe83eb14410a0e2ba8006848f0e344f741e186fe001c2e9815910421044135824703c2261407889e6848f001c41084110462447c14041e186fe174c0ac81e1000e208497984230842174486189c70eb2091c0c28a11084610842e88a2114de282a123c24714b50a063b0837a848f001c52f8a5914de15940c38a56844f27c41c189ee83c3001c0ac88210ba600a431a87b3082208bc15b83ca83af00dc4e841af8aa6088c88c41838eaa0e243bc4117822e319c517415b84a620420a7c259275e032c8f740f58d921b2c07a95531461045e36486d1146903de13081e72609003e2f09270800f287400780070ace281a066c5eb0a91001e07b85630c4e18bc34c80cd083e03dc2108423284a001c08b923b0dce07ec508880b001e16a4011841d0036053c04c815b1bfe242448289af1506294453f8a7d129623641c58755273a4e4492a91cd0ef219049bc414f8046107400d841f022616344d781af26d9045e20f842301ee07ec0668a11001e001c2d48421029e4c54a1281830226202c2d4802b004600a400d811726da181c4dd85b30b5e))) (q (q (ReplayFast.packedGroup 6 0x1b9c57d400d8c8e1a8c20c85830dfe245430f88cf11d2003246fc5350a761f5c959848f01ea295451d8a53008a027431888df147a29142938a330c56100c17582b50fea08ec94585a712762d72522c48f01ea28ec52a8045013a06fc5224a55808a123c524809c94a714d452948df82de237a529c045091e02740e8853b147a28ec33286690c6218b424780f5008a027483285790d36295452986b90fae3b0c18884031489294e0128a5294ab0594529c3131df9294605d84ea949f12bc2d24a4d9c763c8c1638ee494973bac71f82c71e7528f629d8a3c949315e434d4a3d891e011404e81d11479291e2df85b117412916332863104ca04944eb82450ef6432c521c1ef148307ac0164a3d891e01149ac809c94770114247809d0af2289a51cc655091e53ac0228a3093b7276c9fc4a378eb204b251ac233233928ce2018c7d08020f446424171880a0654122416382c605c43134a31a9ca528a517c12b024a02f42a68007013a27240f98e7a945b0e74a15441f860a107a515d0ff09d128a623f82d4944f19542478698944b19449cb4a238c4e0b92510c2d92939287e034806504891b6e11c90a520261b6c2844a1d8c9a44c2481c903219a00aa50ac2090489284e02189f694231ecc3e94a0d92f238aa505c10f216d282605c8244940f1d8477c4a0584c244a2501d38119c21afc67a4a01897212dc35585a693ff091440889f6935340645e68be107122f424b4c9a912d123c64d488f093fb26a4908496b935225aa434c9a910d107864d481e093f326a475b49f793524d8a4fac9a92a5527ce4d4919a93e326a4a9f49ef93524e4a4f5c9a9272921fe4d4887e8de726a437949e793525002301c9a90c051b864d486e093cb26a49b849e393524c0a4f0c9a9280d1c464d487108e1726a438542a393520a8a4efc9a9228927764d494cc93b726a498349d993524c8a4ebc9a9219d27564d48d2893a726a48e349d1935249224e7c9a924a11bae4d486ea939b26a48ec49cb935247224e4c9a921a1271e4d4905e92b326a44ac49c5935243ba4e1c9a9217127064d4907e827726a409d413d935204f23ffc9a90ffd09164d48244937f26a4388935c937b010485749bb982e30545df8c1d17ee179c60d49b9935208249b149b7a0aa482a4dac9a911e2119a4bccbb312f1050e4d4949d020639ec96486af017a09f4096824505ba011486886b9005a02740a1848324ee539425e49b1872632da3abc50f0eae154a4d7c62d0c4a1a5a4d5c4750b1d26a66a482cb1b29269e3128694934b138c990449f89c640d2225c82d04ea114424f844a910b221421849a3804a0ae24d0c0132445267e01a8d14927724ec2df85b1170126761c592ce932b194419a8994933719a434b49998b622daa4cbc03d22590036a68800d29f926569cb91a114e9264e56d8ad70b622b624c8c5750aee0eda4c7c68116e10a2e82b803d0515263653a865123424e5a427c0f30d921aec427498b807646fa4c4cb5319a62d1c1c88c80930f05ecaa14985986216c46144983803a026a4c0c5770d3525fe0c3815092fb4b545a7497b84aa0e44929497992ee2ebc2d88ba892ef16cc2df8cf892eb24f464d46fb80261bea20ec2510839165e2cb953292e7201c8d5441f8736107c9fd83790fd213da4b8cefb06823a9a4b7ce370682390a4b6c3a928c125ae020921092d31004412871092c30bb44aa4957867206ac290494f8c9a13343e288350865250669d83168f23194c3c892b4927b325464b85b5194124ee5c185b9194124be3658870924f11a46ff48f7858e3d0a478c06b261123b639d88150d0d238640d8d6291bf097c06d85ed11b7204410a48d98fd21fcc01186f88b534f3418286cd0b51234e25d86ab0fa9233612e90fb0425177602b90c08a67098440d81e90bfe177429948c58a264b62461c10d005923062f587d6915b034406b86b8913b17640f4851091334dfc82a8672912f02bc9ff4895a4ee4d3c2e84891849e54a2441c7a30b62245c48291b289331fdc3f6879c883b03cc0c3807d083a1262438c5bb2a8121a633594b490cb230c21e4007800e522a397c0070e5d1cc6003873090c7001ca6a47b5800e1ed242fc00729d921760039504907f001ca624827800e428a408c00723bd057e003815e8eb7001c3ad47e1800e46623eec00729211f3600394ca8f77001c88b47ab800e50b20dbc007036d1e9e00393da8f4b001c97d477b800e25823bcc00726311dde003900e8eb3001c93a4751800e4982381c0072469064600381908dd7001c90946dd800e4442367c00721391b3600390268d73001c812419b800e066a016c007005918ee003863a810f021c7224693830e4e3a216c039085908f611d823c8d0f1ec472d467d8c8a4b7a31cc3a12a4118de322929484b7096c56445fd8bfa543231ac1992a1118be09f95008c4f001c16980192241181ea2594e48ba720343ee45a98fe20df22c6c6490d810a2600c827d23ee0a222c5cf330b130af47b34587820a41321a4c80f069116169b6857d87160cb4484428984fe09f4144911513e5144612e94a489fb3b8415e8f4689f709848ed4289943e09fc13e83f507be27cc53989c484d3099c874401993ca006414489f704d20f444f9428985ce260a00cc01913ca13f427d8a0313ee0ba41448a1289fb0f444f2826913e5) (ReplayFast.packedGroup 6 0x2f026abc68f0d1609f437b86f51a5e0db400e87670565341e35687fe95433b1c15a82b711ba00740968d2f04da2a84683857e95472a7c175812b024a2a8c04a81711d8e4ca2551c2eb09223b1c9ba4a9f9546355c6b482430d1e1a2c13e86f70dea0bac1328a9f025a1d9c89286330ad633e26b4c2ed1abf25841db8aec9aaf12445514aed9e0639541668f9695470baca4e80fb05da3b1c15b88dd002a007463a8d57177204b4136826512c20edc55186550d3210fc3328aec954713a48468c151f2e2a8c1668efe9aaf0bac76382b5056e07bc20188dd1aa3296c9b94d4f980632dc60e4d4d8a6a08526a5c785103a09f4956802310fe1ab49394d49817200b26a0cbd9179a2eeca7f8bd69a7f0acc55289e69a632fa46128bc129fe309a695c3bf0f1129964788a6504892a861dc8aa0998333041e88ccc9a5310140d0876b048a0f0c3ff4d1f963e2c941c78b329a3b2f8c59a839118a92a7e15a862b0d5a2a7c3ff4ac98a7a0d5a54fc2b513ce18cc0cb876c8eff1dfc54f82cd159134365948c2b185e26c46024d0783421dac182837c99f319943b64b9187a20fac5c84cc3998632d41ef8cd499e30fa41fa83dd197533a6037881099670ad4159862b27e1325664a8ccd07be32ca657c8170fa132561f583d1198131ee38589d306a9318e1f183ef07e22e6a543c717069d277e54389df066e3b424b4c40112d21c2c2a44b3b95ce01f46104b398eca0df255ec70b157928f651e8b390722318a59ccb39167531c611a824103a5319e05c82b898b720243be4c579016200c6834bb381b2034c3dd4baf8ca61c2c3a54897808e225a5d4c1ab1d9d1d9e20187ff13821d9a5bbc16b00591ac63f886b091d73e447b78f8f1f323e4c81888eb18b52d6e52d934295db4ed457684e696a7273c2914b4f81a2209a59cc38516711ac63588764829305242a44b3f93c2039a552c01d154912ae255904c940f20845034b37886a124a584c8f108d10a6e50f829a95fb158c23541558c8a055257dc7650ffd2b665e983ef16c92b265648db108ea50fa56bd3f903452b562df8d7e870f0e1c5f94ac99cb239842398daa8ecf1edc31d46018c021d9c31d4ac18b7e2dfa55fcb3f071631c255ec7110a911e36315878c95773ffc3ba8ffa957317ac2764ab78d7e2d6a55ad23f0a99119e434846695672acc75a8dc308e23b02559cab308ea11bc6dd4ab39b7211cc75647658ed21d9431d4ab1809245c2557c2b90c660c5a556c0e303462782555c6ab0ffd2aa69e08f00954f0abc31d478d8c661db23c1c7830f1a1ffa552c02503451e664e9901a8abb15740d147898f121e643ff4163846608fc0b181d2954736a472884711ca52a868b6857e89d714d42754a638072298a131c20f04c654e42bf4a9f9bda3ea4702846f1c1d2a762ab846495371d6c3ce4a9995fa0f7c582473d906242321a8c73d0fe20d4254bc0b105060aca151c0b30972039c31590a505452a5605793bc85470a1c6a982450d9a0a8a39ec73d152720543e84a918aca34e2547c239151b08cc10b4a8b8fe21fa43ce4a679516299c5c94a8b87d60fa45d34a89841e082c1224617806e015430b4a8793be3a2244ac0b10d5e39ec44a84bc950b516c1dc4a83974a0fa46654a81a65a0fa41f58b728c2f02049a9883d0c2e343253fc1a3048929f609a94c694f70d042c74a798e6e0d5a53bc65d14c529be35c89f094db191490a92e694d72b541fa8b0894d300cc88e4a6787ea3332532c55b08c9298e321932e8397072c0de89e094c3072c0de824494bf27449fc4a5d80aa197c9744a5b837e07341224a5993c2038a52bc13f0059295609481230489294e5298e430c7e3902529c6450c9639f2526c239047e052a522c7b5122928f65f08c57166d0e261c48be094771b449154a3381760912517c7f51e5e3c9c79685831945289e0a081a293bf0cd419c8f3492df1f2c3e48ffe8c3f193c01d8d56891f1bfc94b43a592de39fa161c9d30625050e8c383a50cca1a62003c5350c3e04ac003848f1392049c95984eb0286347c6d982c31abd237e52688df1cd20afc7b048df85820b34724448f84761954247893b11be1fc4332887f144d24ee37a93de91bf08ec24788df0fd21bdc43f869a91bf08ec30f8127000e007495987ff11be13ac48ac6ab0979237e11d87ff0b4213aa30fc48f013e074430f459f8b3e08f2392d2d713bd187e96b848f0e4a3b1c32a86990c3e1bd437b809f000e018402f805d003a4acc4ec88df05de0b9415c89f10f7a48cca5848dfa1b6027a3facf330f963cba392c48f0d4b15e404f461f891e292404f40238806008c3ff44af8dfe3462003c527095e14d446f8a3b0c6218ac24780f5008a027413292b31a96001a257c53511be187c6a6850d147618c4315848f01ea011404e82652566001e093812509d6001ca9a84ae8c3f1c9420b853511be0114959848f01ea28ec318853b0cb218ac093850d013a099425f84eb024a001c25e854d017612bc6a98d3f04ea353c3528d510dfe187a257c1bf0489001e42f85a7095e1fd400347258a6a237c02292b3091e03d451d86310a7619a432c9355097e35047928f1f1dba09d43928f191e46149c78e841b0dfe187c3528a2f1dc91c9676e82751e4a4acc25f8f231e3e00342938f1c8c3f191c3e2891510e624b449f86c10e4a)) (q (ReplayFast.packedGroup 6 0xc41bc86f905d64f1c27c4031a40e029402d83790df20bac3738113026e06f446f9403003a515c170863f006238ec7238b871b5900c631f82cd1ba200c476e42e19cce0b3479041bd8dce016c0528137022606f45298e751c7a27bc6d741bd859a2902018c03114b904de18e8660814b51f402d82eb06f21be4a4e87fd05c251f402d80a5024a0de437c86d30ffa0bac373858908da04da067c03f20d1029605283791b66016c09286f90da61ff4175856f026d029602d83790df21fdc06780a5253a51f402282eb024a04ac3fe9403037a15d49b940cf80b60bac1bc86f90ffa0bb418d80a528fa049409587fd0fee5274a018947017226fc12240a58dce016c17583790df21ff4052805b05d60de437c86d30daa0bb4067947d0fe609f439787d0819f1ff49f28d2928ee1fdc6a88847008a251ca4e947f019e1234832484785964d1c4234d51824a04ac3fe83b9011e06f46d948479aa25274a3f91e7108d3546274884715d934a6092846d026e51f21bcc05b0dce255c09383791faa38bc678c1131c3e3fec799864513dd006e00d857e86f3016c17582ed0fd61fbc40b881d1046255c093837909f119467b282c11e610de61bc81290246194495380b104fa04a40918a2f092601243d38d6893df00d487247a78d9a1ae41db4651a17618ac95380b104fa27bc5178493009219443d38a62970f00d452e4a6385963c0a517cc0307d6308a4f7c29d13de4f5a3d3c95513521e9c35c94148ca309f49eb89ef0fc10de6094812308da37fc024865104fa02c4a4e90bb254e0de4531862b0c4629544e8843f03e607ac271802d0596318ca0a829d276a149c1ce8a2e8ca319447ae82c11e3519465c382c10ca227725c3c9dd08e63d921bccdff009209f405890bb254e18ac5318a55077a07ac1bc944f0059298e23686b9033615fa52fc4ff1ff529066ea8f31006229024abc957240d290631f90e492af0b3c4ab41bd84fa02240de824513ce02e452042e1891a049417049bf808a017c0de848d0139251e4a38aec92af0b2c71e4947819e01142469065230618842754893a93a51f2423c37f019e461ca2f40a58636224c4a380a5293a36ca067d46f012a2552052c63f022613a48468e3d1e1e3c9c01c842f0d46029445888bb116a22f4423892d0946033c360858103ee16e42f98f2e928f0b3c73a489385961626a3e8e771faa3ed47fd949d21321974531431b8b120c6c79946899faa3ed42378ffa86370c6c330cb871baa19462398f30863704949d5947d293a0c6a09bc137056d1626a3e8589024a527418d811e8b1338bc18ec2cd063913ae275843e863b2e1c9d68dae863711b4170c137056e188c27592b0826f02e46a8411f85960b24731405b826e3ccc37a811f00b604dc6a587d8855300cc4ab41378596016c08f86f51a961622032c4df2641016e344848500ca3ccc032813700b635f42c4405b8d12122c02d42a38c3e3b3a02dc113023e1a242368065024e0bac09b82a3293a1a3c34584bf2272243c1548f4d006a09cc7da8fd51e9e36447b386510102275c02d883c8553047c03281271c3d0a8e1518f4d1f6a194496e42a3a126381209bc6890916047c09486f70dea0bac091812722720194344868f0d1611b408982a904f60a1c86e917f1aa60d64009804f003a0b841518a4513ae0db41b9876b0eca12b44df8661006a0c6c7c58f771f760c7444981368cc338146fd8deb1aea389a170c11f02520aa41438d5305d645fc50f801f003a437413d86f70dea0bb409180650d121a3c34582e10d62251c4eb42e1850e354c23692a71aae27bc170431b8ca24d4a170cfb506364b8a154c1130d1211b4032811f024e0b8202dd02d105a105c02d8661087a3574154921885c33ed47ea8f4f1c3e194402d935280cb33c403282eb26fd0196344848b19e20bac8bf806500d2004c1659139050e354c13d811f0252295417084bf05462a5478642e199e20b84175917f0d120b2c8c2804f08da044c7878fdd13b9251e3b387dd0f6a07d406d8cc285c333c4344811f05c210d452f42e199e2047c05882e10d1235f416582871aa611b4093812305d61bdc0948d2f21ba4a9c6948a1f06b2355c4f781f3137e3c3c6ea831b1dea3cb43248d71128d35f625f811f14bf048c17581291a5e4a9c0348a5e9aeb496c18e8d71a20a04da6b4c9d11ad133c6344848b19e135a621a80e699e31a24236811f022635a409389dd0fb20b043258cf11eb135a6175868908da047c089949d024e0b2c7878edf1baa3c9c02a84c31fb9357633084531366152c1ac8cf8858b0b1476d4d318c921f14a404cf1a6be3d12344c68917212e6e7ac8f0f05823ed25c8c4f90b1527766f182c11ba91a26763811f05d642ea08fd47d05d61bd437b811f293a03ec4ee82430d112e1e78d82cd1cc91a2613e868d0d121e1443f876715471ab415a49dda93a1a4437b86f5000e13a48468c15293a423427486910d1209f434687850ece0ad415986ad26e627742b68d30823f047ca3e4aa199e22e445c383df17352a7e202863b0eca274c9eb411f9546047c132812d224a15dc763411f95462de45dc8a9f080a0baca4e80fb04fa1bdc37a82ed15421a2c347811f09164234a2f8d5d04da04b44f391250ece1ab4576836907913576a4e811f09164234a2f82a5178330146158c251aba) (q (ReplayFast.packedGroup 6 0xbc2193c13b02820d5201cc327067a0c8c72780391ef10c9e5ca80391e2e0c9c7784b959c8a0c9c71c4029805233541f98b9480530f940144e638bbe13ba5cccb8f1731398686588689cb722e482a4d4986ce05046a4824491bf415446f4e59939213a272bd18105dd378e11b8de2903f207c9604e55808236cc071492f84aa24ba729c7f70d613946310912a9c9b2f845e6838b163d35fe01e912e828305046bf49ff84f60dac4ff4e49aa2e2ca21c0cb2107022c92042c0851dd9391e2eb88289c872aac25a4e4197a232dc5ee4e3fa8321c3c162c14502820b141884e3b97c252cc5e94e37982a30b43408c2e9c532aac25d4e2587062fc2353c6a70d56270ca89479d902a1e7253fc81b14fd3856372870a95571a9c5554e13864e0cf477a42eb85d628e26a2cd4525721b7c2c34d1f9a3e3846708839327b13846a2c8c109c1f0fd41f48c849c1b1ab435487829c07380ca4e4b3d967a303a54dc81515352bee2028afa83ff39cc0ff8eca9c1748fc39e4387870e304a704c3bd25c20c5a703c7610ea128ae31586230c6628aa6f3cb311bce303a702c62b0c461a5a701d23f106135a63568d69057137ee45c94f3258d37e62848df18fee1fcc38d87a4934f18b44d34def8d9650f26f6c98f16dd37ae3d285089bcf0e4c6284b3d8d023042349cc811926325c3498b3c9bc708c41094023903a008a6e7c337133d029e20b80a690bb0a2442e4903807a240a4bbc5bd12ed060e40681829afb1edc6be4c579012315a51cca39000d293e38792ca83e307c45274a2d832a28b2508c81b14211e461a387908bcf1c5c2f349c5891253ba143c287138919c633887fe94e3106453842fd84ea0bf23edc5b30fb51dde14487768ea34f243a841b7851206da4c5c65f13153736107820b12d536e67a586849b67005484b4111a50604426d8c11104891cf625f873c9b5b3c547cb4dab93be4a326d3c4e9097a320e2ea84ee930700544c14bad975a320c1f383ed1705369619e83271ded368ea0f8d9d900e33726cdc39316c53656315801d053d36466068c4d07262cba641cc8307e62e5a5d6cbb519b60f9465247e1a7921f821c4cbad18de0e246404bad9b22334c1f28bac9b230e3c1c28cac9aff05141224d7d861a0f1a65ac81d0f392e2e5c58cb4870f0e1c59a4cbd990e32f41ed8ce29aeb2f7462783f316d935c60fc8c7a829305241aa4d69877e0d52262cfe31e5e3ec473984c51319357e31986ad19f21ffa6aec25f0bb208626abc68703e9354e0af8cae9aa302e415d4cb5996a2e541f08cd49a9b2df463f83ed191d219e40388669a53386c7d884751fe933c670d81ab1d95180630087fe996713842a447fb8ff60c3a635c0bb096d2a560098a1f152a1f5a5e0ca1f053d2e1e347863a860f0c1c1dc4b7b81a2035c01641fb8afe14ac0fd4b6b8f6632ba53fc7b10ffd04b612f80db0259294e22486f88e631be436986d50e61291e11b8a2713d60d5224cc4990df1217e201885e948715fc3b593b49483502452049c59aa62712520d18b0db9270631586330eda27024f7c8691611272637c9083261d1e1e40e86f50f0e008a4dfc25f16f235324dac4731ba9063e0c78a47174e16cc6764961984630742df8b64928f09b4096485f813a290c52d442d90be1692164c2c9057a393201cc039243610b2423cc6316f60fac5c24827804a02ec1bc47fd8b5e16f45b544138512104c10b431b8b760c6a3f7d27b057a369a2f3c3c1028a0c5a0f5c3cb03d60b0c1e345ab8f7a16aa2c5c4050d9a00b4122814506f91626552824486f3272453f435d988616dc5b6431d8892124a18dc5c116d90bb65ea8bcf17ae2f745dd85e717b50bae02294de85c31d6c01142c588060912121ca81102e1be43f9941a837b14dc3e8407f806a01fa09bc7ef0ffa1be2004c65f00120d7207dc2cb0589016e07d8dda806300c402d858a81f70af46f3405b89f200c602d80fb0252048c33082eb00620bb495690bb254e256409b806b13a22a0209bc05b05d603ec956827d016242ec3158123241600c42358129104e19844ac82ed150103ee02d80fb103a1be484181bd05d600c4a249403003a4b6c2b4930c81f70c6ca3e826500620baca4e80fb026e090c170856b063904de175949d01f600c404a8137080632ca18dd47d05da211c1db837917720c6a1bcc2ed108e0edc202858900610c6e02d82ed05d600c49bf8661063610141bc82b504be2564550484780b61984175803126fe211c8b6837b177201ac22486f91046121c2bf46618fd631aa18ecb790486251c09641bda8fa06f436b803105d6500c00e930d25b615a433082eb037a1b4c46e812d04ca00c49f68bb90fee4dfc176831c908f25845764661837a00c42439478837b36cc33081bd00b61be4411881d102e1fac175803105da527407d8a2f08fe52741528bb926fe13a4846884706fe2f024a3c8f1224a237e315846a908f0dec7838bc08cc351f4018805b0df21fbc2c4c487026d0de618d89e6837b016c37c81bd28fa2ee4236805b0df220743f787eb05d600c49bf82ed293a03ec65982e104ca0c766af831b86f654ec1be42e196f204b44da862b224906f623687ef28fa04de0188063024a04ac175949d01f64cdc232862b014b0adc05c903f26e500c60528fd500b600c409380a51c5e1b9c67840a580b6) (ReplayFast.packedGroup 6 0x415445c8e7b29e6176493b955106f60872396c825102e1fac01880dd01aa1f842b185ed09ca035406e8289141a39ec7b9821d112a116c0168169061649a438e86351882304c62a895315d118d61f883eb17a10876295852906ae0872258c1530ac612c401881db190112c601880e51ae6294c59b42ada0ba16320a9c1530dee1bd425882ef090a282c68f89550c6a00c4144868b0d1e0ab418c846d15aa1ac4396945f148a258c70190a701ca0b940f4817b1519291679582cb0b1e3ed2396c4e51cf60b943139241154112c6174856302a60ca4242868f0d161bdc37a8ad508224bcc11990b7179612c4a3e46b18a7214dc1ab44b1846208bc01880e50e5a030414484b106ae0e1454f837b06ea1ac42568d5919651cb611982310a721cb44e344b1851214dc38584e50c7612c452284ad07962d74561899907be2fea5e5c6f715aa158c0a9895706521bdc37a90bb1abe38945e583f11a392f2e68e8bad87ea2d7a5c7c69310622e3a51dcbe117ae2eec5ee8add101628ea4ccc5bf13312b0e5e58c0115d230e4aa68c4e82a71a3c34586f70ac6054c56a82ef06521bdc37a8a0d05b62b0a56ac2890fba506a561ca0d15da0a245618ad50c762bec3db927295ab283415786af171e2a8466185ed09c92b0e058867700620a246af863b24e6274c385876713963bf41a7874d046e079c5f089c7162e507c3be8abd12a216b448694831759054e2b18329090a1a3c34586f70dea0ba42088233216e4bcc33b803105122bb450680e5293a42ec95384e51abe107c3b385ad0bd61d345618d751b2e2dc45f08c3f02a62b5462a4e83a1ce1a12399c7330e8618ea740c6092052257493580f1178539fe60e8c0316ca306c2d98e2a9c9b0d3c9698356870b0e147264e7d80da1f821c7cc0317a60e3c610438187024a426d6d4a129f12e3e6d68f8887c32e3c1f04cd1803e33423dfc6ad0f7d39de60f86bb184539d61778e578206251a339c6731cad39be0a083129cd7208c8c044f584ce13d2734c29505dd09f613e804701624ab435c89c69ccf199c58442b185620b92730c6e32066043ca554e5f81e243e2393c0b10e4e0d5a72bd16d08c64c4c337837a80d701ac0cd8a269cab1c747714e4f8dc6393a722ce45164d393e08782e49c8b2f9c1c58c2098eb35cc3338c750d32534c329921d06ad36568b6823f21521da41bd4d49a37618ea15ac2d91a920bbc20f82b51b2a0aca595c2e505dd2b0e5978ac3162a2cd483c8b2a9c731394a2f4e2585de107c9534dcd816624524eec72d2439016e4ee805a9a930b64995476d8ffe21a43b64cd1803a07d450f4ccf85de0bdc08182e491ef391447b8eec999b0ff41794b5596a21aec5aa4cc994c63e5a65cc141062d2e660fa88f0972b0ef40fa4b778162039a21bc43701b20132396c0b309c91c9e0238b768c331cb430c8726972752f482392f496a705f45bb4b21824604f2586d2f501e644f21c2cb0d16660e145904b0d872238921c0d53107012c060588a4785ba500a509d0770dd928367aa8f9705823c0a4ffc5b916190e0e1c18bd282af00d40ab80550cbe247c492902d10860a448e080808653100419449f58d9650e24c5c6670d2d0e0e593838317cd20060a083148f4b20849794793a3ba4cfa203c7a50a050f9e2f98b530a910f865cc8cb907c23372195c3e7199a0fcc5c9403980720ca620382ef972a0bba042c32b010a0ca41a08f528ecb39ec82a45fd9c6e02fa01cc0390af71d7404f45698a72455a1f3c3e707ca2e9a193ce6108d100e624380390eca1e4c1db837f237a0ee41a3803105de48fc45f848d0cc2524c8c0936f0bfa200440b8097008201c429b821b09de258c2bd832729e615a23b2c2f70ebb049c4ab4693980a32dc6154039807238e21e6c33d28610ab618287670fe21d9415783cd084500e601c82ad05dd16a637c90831f7915ee5808cd11b96333a156c575076e00e41568d9f1b660a2436c8957008248c472a92330c4e0b942d48dcd1cf62ac4272456984b6102c1e883eb198a33243ae8afe864f28341f48baa855b00e417b40bf9e6239d41668ffa8123262c76740398122022c0958125051202fc15683b9075e1d846a48569048a1b3405e82ad075e0244144812b024a022c05f83b90ec235242b482450d9a028c0d0857b024e044c243846d06fe01c4282832703ee21743bb91630a861cf401c86928ad308dc1be82d920e6460a193c08b017e0494095809105120ab41d78d491426434c1dc857b024e0dfc038824503424624349848d21190ab605f82890122022c0958125024e0c9c01680b9249e0ab2178c64f20150ab60958125017e02440458289064e00b424380bd024e0bc41db8d4906aa46245ca82ad091a14e470587d717150bc61448327005a02e4122839f0ad2291a05fc2890122022c0958125024e00c424382f1247e27d442e8811027600b405f8e4f075e27fc8b18d5d084612d2727c127011602444fa812b02f621724fac9f51c7315d41dc49f580620bc40928575076e27d43eb93e505ca14e4a2e49f58aea02440458289024a04ac193802d0062049c1788487091a124432b83b71c7248fc2b788291c9e02ec4fa836f06ce0dac721835505ca14e48438e5e9c9f02fc0f78aa09c7313a427789f506ce51c2640ce5705ed00a60148c8116fe0fb464d4b958062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e066bd85af0b7a2e02683d04d0a0a1b7c2344d05aada3b5a070ca8f01c103d603080f48e270424284440388060c3a255c02d021212aa337c66f0e253346668829e9a073abc76684751b7d12c610684b099f733ec2db8d0299b714dc29c83cc99b3080c1028e34860f26442bb830724dd2a3628486db1519330619d83231d4532ce3f19140995f11642494c75829223ec5c7458584aa161262bc8090ddd31061a294f297a32d4c63d4b61847208bc2b183e6879f0f3c5b04bcf943e0dac6d84bcb86ce0da41e0823d04892f0e1f68ba497770c947444b99966a2cb42d88b2e9187315c403880f1a15042608488c2972f0f346db87f886bb1ff41ae471b8a560d1438d4b8f9ac20d52595c6cb0d922f0a504d22720361c5e38b9244878309141e0880093f31b341be48a99152056a4e6d3eb273d268e92e8c52919b414c98d4823927a329239fc1e90b490f2e3d989f8828f051ca39431187fe1cfa0f5c1eb06221b944fc41eb879607ac11c86e51cdd1fe67098f808c03369479e83231f050c4e3f887f70ff21802162c2c506251cc691f901d1c9d1cae1ce839b00710f361e68f35067e3a22393c16f21d91aae355909a8bbf16ec2d78cd9072634122d5c20d14b10efe107820b13e5065e5e78b5f07a62f4209ec6ad077e268c3014029805215e409e4029832e16acabc8028829f053c5ea45ab832e04f40b7813d032e43dc4e686b10c690e2669d883103e616aa193c0550cbe3a0a121cb6301922b7a014c2ef102e00a48c04241864e007400f8b98846b08d466d83f5172d08d61f583e91769065e09e802909ea090a0c8c6bf0e5505b636787d082c746446044029827a15cc0b1813d005205bc466402982da058c0c882350bbe273437a813d032e09048c387f10a7214fc83589630051090609e86f5139a177c11a819102c605b40cb853912c62eea0cbc1d321f640f451a8c71032e399c284947d15da1cf41c4416d827a27342ef82350322058c0ba816c832702d4504416d8dea074c87d9051146a31c40cb8e670a1251f4576873d1e0d058e0c8803101ca04f40b78163027a1bd411a81910bbe27340e990fb207a28d463881971cce142459589a9171d058e0188289027a1bd437b8235032203944e6942b145a05b41208193032e058c6af92730e4e14dc8424191827a08d41448823032208d44e6873109d251f409e949d1cf60b6c57689a9221e0ef40b84731832204f437a89cd00621cc42198a35165510ce90e80b308651cc611a85df139a1bdc37a813d00624ab487e81d3207a065c6af927318b233e44ea8634832304f41448731032250aa398c7310d6213ba398c2350bbe273437a813d0e62058e177816305c91cc601886f70dea4ab487e81d320a2065c6af873097770e245764abd85823a6a543c9cb1a9108d64ab85df046a2a1c76386f50466273417782e524e62af45dd83bf195e18d25ddc22f21d618d255ec6f70dea456c5d7866513a92a1e37a89cd027a177c37b823305de0b940e28ec7046a1cc45438357069a194c8ad81430cce276470583bf266a3c1a543c2351d8e071411982ef05ca2bb4398d27306ae0d341df8730939b13d409e486581ba035435c482382de06440e947cd837618564f0921c8bbf15dc09e4499827e278a154c7750c820aa20a9c0b30b5104f60a9813d1cd6430c177415382a615c409e4153827a054c24c91790ade158401880e51d8e1bd419482ef0bbe42344b185992042184c7338e0a8bbf30bc6028b29182a34f4613449982a6126409e88230bbe18541198e630ade1bd476382ef05ca49cc31a911b13a9126609e81531046177c73184e523d600c437a85df0c2a08cc24c473193b2456a24cc0b30ade48741778c7506ae0b9491f85291129054e861813d82a604f440e849902a604f440e82890e611efe7cf8fa10f923e7227bc3bf0f7d0fce40e82890046278a1c1cadd15d20fcc5664377833e219209ec1530f0a1bd440e828906521ffc09e82ef07060ddc14089d3046e08c411f87cd0d5a27321c1c13d02a61bd4543838117762bb209ec153103a13dc0ed8153103a1bd419482890f0a008c3ff82e9154651f40a9881d0dea00c4144878500462a1c194841104661e3c4fc8efd0d222f2c1c182e901ca04f455e80e509c241342b28d40950f054c37a82890f0a008c40e83290ffe1e3c5438e4c89ef13dc1404bcb82a61bd414487850046207419487ff05d22a8ca3f81530dea2eee6a58a0c957b13945558abd0f9910ce29c84e4855b0ab42194865821a508a228c86508a10cae1958d4c975b4ab4683927295ab16ec4334ac38f8a330254fc0b70975054e0a98cc9153e15fc8b68955104a4bcc56a8e4506521be4561801d160b291ca3e4ad5865200c46b98955104a3914561d4931bfe420c2334a9f92ae1bdc664815300623b1c2bf916d070a255472292f305d235cc85d8a9f21be511254fc6f70dea00c4979841118ea3c2a0a7cbe117ba2b740a78bba95330fd461c4a45975a2f8a4a9cc4f196e304a31ac63518260f8c5f148f196da0fd462748df95320fac46f415382a6255a46fcb0507a22bfa396c7f10ce912c60b4820911e200b20a9c1530962124c41282ef0fda1fac39689551a3e45b46ca8a3f06f60b9473d819d11be49ca396c1530962205c41282ef1502124c3f580310e5a28349a28047171e) (ReplayFast.packedGroup 6 0x15d42b783b905d2209420681470d161a3c37a8149090a068c072814f0a9225a438b414f8772209417483b51a6a0c1ca69954b1c520da4869814e860f039410586fb1a6a0a244f9836f06ce1d9c86982ec8347041c2b185770aea15bc1dc82e9104a10340a3868b0d1e1bd40a48d35034617cc2a489631ab2434c11acb7f07ea326a0d1c2e9140a08d20a4c3b51a6a0a240a487b5026e1ffc57d836f13ce394c2568b4a828f041c2ba8577077210344128d350ade158c37c814704b627240d184e5060e1bec831831c860f1be412d8b048347209437c825b034617b472c8d7321560c7212dc01d1b660c720d1c8250df217cc0d1820b0df625ac18e41a3904a1be41748a050345051e08385750aee0ee441286f90daa420ca49840d05d20ed42b1814904b617549128c830a9248e4919814720ea25d4249425ba1061be41c480e503474fb4a3e41498bb2147c4114137a0f60da4a794107826e158c0d185ed020e1a2c347825a820f052417786d9020e04dc0d185ed292613944c893cd1cf6035414492410aea1e9c0bd8563271a096ca2e830714450c261e883eb1801096e0bd854906aa2e3c2ed87188347052408380c1026e05ec0fb856f0aea15dc2b1837f08da0a2465481a30fae1524286825b0d161a3c4c881f90dee1bd438885230f6a275c1b48693080625e44a982bb87d6303212dc563020e1bec2bb81490aea1cac2498449292604dc0d1899105de4f340bd85492aa251745c7830922ee1c5c73d954e8347052408380c1026e05ec2b785750aee0dfc2d685ef132207e41aa8367060a2a2407581a3283e31344098d9c8347068c606825b0816463c4bb41a3ab0e237a0a4c137073609840d185ed0291068e09b8261073620941748401020e05ec2ba85770ac60a245568ca90df6005402081a306aa05241df90830e5e1b5c3478bd107ce180a083c1370ade0dfc8b182bb078e12144c886f70dea0bbc505810712c61a4a083c37f0bb2041c8468692820f101472184b7096a0db408343c78576524c09b916313220bbc9e69181102e50cc2ec83c7117251f21e3d08d19850aee09b817b140a10041748261046b378c0dbc9e728f904de09b86f7046a039421981b6846b15dc09b88250aea1cac24988170fd21fac2b7837f036e14e41a284ef12c62e2ca7983c707921624a71823706fa15f411a41b7826e209440b83550da604dc4128990804f18ac14b926f0572009a09bc289026e14e42958345036e1a3c3bc82bb0d3b277407242bb8d1e1a2c2b785750aee158c1bf84ef12c61a4c144840105d20e6c20682bb13821d9c3f893d4857751f46a682ba836f1984a4986f90cae1c6c36e41378aea158c09b868b0d1e06dc34e8991051205b41aa86d3860a2a8234ec39b018207e48b9828906aa1bd43018d7107cf270431d41b7836e04dc2428c8323120f9c1778a0b0a9a51f21f3c1b705d20c364499188836f04dc2b185770aea15bc345868f036e0dfc3498289026e1a3c345816d0ac615dc2ba856f036e264420280e5090a258c84685f31c06165c17789d714160da458141b781ca0a2420082e9073610340b681b70f6a275c67c863324060aeca3e41b78be62e3a09bd181036e0bbc37c86d3210604dc2bb85630736103418690ab1ae6294c249430d8aee158c6d3918925062a9451941b7a3020bbc37c86d32302420c09b94930ade158c20681b716c20e249ea869d061a0f9a188c25106212d868c0839b0aee103409b85630df21b4c15d8b4b81ca51f2396c7d10e5a05b2556c6fb19520e6c2068aac96072c0c5504b4784b23a02581c389078a35f45b04147880a2f3c66885d50a92051c2724979996e16ec66e8cd723c22d2a2bece2b19aa2d1c669880704aa38aca418cad0afa2d1a4bbcb1107d62c0a423cc63108d100e7658f7d1f62240c7fc42c388060b0a2d5c0e5008e16aa4bac7f721c20df40ce844890471c5c2a4475b87de0fc45b9414982f642140a4431f9d120c7c77a46718ce2208a397c68b195d1b86397875b0dc124f65c08b828ce325d449e85af19450c6e18d8d5f16e516264bb897917562ed42da8bb0853b0a7433690cb0ce10aee15d8d51016a16226b0c5bb0b822e0a6afc5bd189d29361728a4d14450cce7848333065e3cf26aec4591bd5210e05b8dea8d1b24dc32292bc8107210c005808285c31a3417049db93b61bea006c4c7001929b62378a6c937308ec4dc484f900a213a56dd23d1b5525de4bb8ada94ff02e4704439f873e381a52bc1e91ab9230e30288c28563100453f4107820e0ac2171c6a905c5132e2d684ca91bb09fc52b40a591ba0292131c25d04c50cb61c5832c910717dc4414d4d8d52357a170c81d05c1104e12f841292d320944b449b9845e26e2469c0b311a534c62668d309a97311c2d98c4c9a93291c09e4b378dc612ae59b84aa9a7b247430c4b3788b61c4a525cfb125c63cba164c2c9149527f606a80dd0512082425889fd166d211e70788469a3b00548364cbb87c60f5c1f88cba82d305e40b4802c99b345cc9e741ff99b207fa38bc21703c607a4291430f827e4d9438b830e9a17408c17b413d827a1ffa5abce5b1c9d0b8e17188dc812716bc5ab408d8126023401643138fd60c4a67bccf7066654f267dcd1f1c8133dea9e833d1e052b6e67b8cfa95a73ebc5698aff07a62b6a395c72b076d)) (q (ReplayFast.packedGroup 6 0x5d4042857703a607740368dff15b107761d0830283a70bbc14a8175039214e429f88472206461a043c16504ca15cc2bb903d06fe159c31c8085010e34e40ee4087810e059431c82ef032a255c2028a55024609942b98577207a0dfc2b389e1010a074c0eecdff1a9d074e23482350c5649bc1de82b8810f059431c82ef032a255c091826520a215dc2b38085052a4fe4a0a8235108e17ac0ca87d722361394294837d112a129c043416592ae049c0b241bb88e23aea0c7c2bd05963d6a0b9c73b118105961448957010a099401885670aee15cc2bc816502ea05cc5d98a3518e243ec34d93f91a4e1ac453c834d06ae0c5c10e874724ee42242c48d0714ca37fc5018ff682e707041328957010a03040b2817503f227841d380310aee52e41bf85790ae6159c09182ef14aa05cc6ff818f0e8e299a0c7c1dd14ce175c73f4173846a291c0b985370a521cdc3a3830d105209041e1876c82e70d540ee8d69028219bc1de87ff1c8e07d20b2c28903a605cc0b287590a7e14e40dd81c90af215cc2bb808504ca00c434d81fd0652091411d90e9031e2df41fa8c8e831f2b6c19981f3031d08ee2bb823b18fe0fa45be423b8a7e072467b41d38af215cc2bb828912ae021413280310d36074c5d98d2703fa0c8c173823a864743ec4d4832b163643aca0c838883fb49ec95189a9065e43a452241d383a615e42b985770ace2f4c1bf83cd19b61c740a78c1d18422d9460c81fd24a5074e0e085790aee02144ab85730ace099406081f906fe00c434d8a55064638ec0e98be0864749ec1e6833b064605c4751431d8a6e434a183c3071ac20f1a183cc9b1582325a11dc03113f608ec5d98c14858f39bc37282c2857f0ca452d425b982a08ee5df8b65183e0c1c60e42359a720b94727941083d7193441a41dd8a922e3c2ce8c7482e308ec11c817083a72f745af81dd17b105c60a08a4e82230a549378402810b021408880d101b6035c0b781eb04ca15dc81a812725e1044613281eb010a0254047808902de14d414488da812b05bc0e98535262102161d28127074a049404a808502e207ac29d817506a64ac4314826502220ca452d8141063a51f20b8c3a5024a02141d28095256218a4018823503d614ec29a85730af214f40888dab1c7605247fa4111837e4afc3bd4087880a05c40a0831c810b149c29e83a5037e15e42b385350ae610ec047808903d614ec132812506520914042842706a60504528802c810b021409281bf04ca0ca41228031012a08d40478089034a13ac05d808714624f4c91f940324421eac1df825b02223a32043c125037e099419482450176021c186854c810f02540188dab077d021619481250062025411a808f011209940ac8d4508d218b43188e6f10be39ec1df8085057e23dc04382c712e10e961d2804904ca07ac0e982370062456429a85770ae615e429e85270d36169414486b9176602c404c8e3706ba2d721d2c26503d62ee40e9c53d03a5096e682844304b507ae1d28127074a023c04481eb02de099442e440b865209121d2c1eb02de09941d280db081609fc45685770a6a40d43128123086727c410b823b03c620041ce8316881707ac1d280db02de14ec13285350aee15cc81a8623042e22741aa90d30fae079c338927316b90e960f5816f137d0afe15f82c10749100e231941487cf01b423194110c560ae452643c98c8a190431f8f42878f2e142de8ca487834fe4216438386522cfa0a4cb81029235ea0f5c1c903d50c7605c8b94861b49dc73d82b90f72168a0f5c0310aee2d1418e81d1038215e42b3853b04ca0e0c20083a105ce103c186812322b227840f589b7079a0efe71d8098861b42cc1e6830c87070c7429a853b07050e261e68e4087071f5c42341eb848a0c3486982ed0bce07aa18ec577074e15e42b9856706fe00c4a33946928ca32dc6048c11167a361a186cd4117a50c1e365889085e30a149e882f085db09140a08a7e846b195411a4111831e268c0888dec84b73c147b88f9b254a3aaa11ac98b147106de6608bbb1de9053e765833b1e5d052e60d85b316c9052649e85b71941051e0f290130f1a38a2084c23f02960422088c5b90b7e310a083c111051214e40838817028e1f3a083c1110aea15dc0838289077234d41da8825081a0524345868f0dea053c24c83690ecd053e08385770aea0ee4088856f0a720a24174814f09de13940238495293a02cc06f8a7302d247e451d83d707e230020d1c3d707e22bfa0a7c107022215dc2ba856f077210340a486f50d1e1a2c2428289076a20941748d35029e16ac44b82831952011c1b787130ffe1ed43fc82ec829f041c08885770aea15bc29c83b9081a052437a83b5104a258c0a790d7026e16243008234829f044429c81070aee15d41dc840d05d234d40a79015036d053e68e82b328f905260888107051215dc295857507720ed417488251a6a14e42b186f90cae096c3bc8367029213bc4fe921c82931be4a0185ab28f90446088881705121f440a3c7dd292504462ba85770ac6041c1dc82e9104a10340a3868b0d1e1bd40a4814f022215244b484ef0e2e45cc2914111829e041c2bb85750ade0ee41748825081a051c24283b51a6a16b42f6830d018235cc270954b0222068c8698383168e2f720d1c6f513a60da41b383c113ad053e08385630aee) (ReplayFast.packedGroup 6 0xa2145c339051500068378000898b00cc1a08d148903199c2408696895b1e6c95b448980c2452a0e2c2eb0e1902760e2809c88cf167466c409d80da1f3204dc09b00da02720e5c1cb1b650de6a4f8a38869f287c150434b97ea32dc5fd434386764102196ca8d21350cae3f589ac85930ee49d183b6857b00c488982b1813e00a2124c4ad190d005e1448017003e32a446d4245961601f45a841ef8ab227ba0d8c6551335063e795818f16ba0af416584c11ec5067e10c81e50af905ae11c81e7065505465e582c4823f00f43268d66822300c40834101900e04444b94079900e0954307890911de4e7c4a5886123c21d4c080933b1b0e25fc977872300f21904973813510b50446114914e8203061c91740fd84a61d4c1c98d2281770e4c454408b84a201f4406839329864582025c95701fa012c05d82890116010c1bf81230062307c407806d164e05341358401027627dc4dc8b7b14aa067c4bf8c1881770a240458539008609ac200806d020204ec05d89f68203010c07f810111ba040c11c8123022103f602182e701fa08e407f810102462374088d4e728f903f6045806d008609ac200813b13ee012c29c9271183a0a2405dc575076a1ddc5bd8603137206744ed408b82f60b9c1a583a9073614e4025814d06fe01b4018840f01162c9c60f8bbf16ca2f9c61083ff0d9609240c2875510120cb49388c1d0bea03f448c89610f3e1f4a045c17b06960d141d4839b0a720534135840106fe49c404580c1024604ec2b180bb048a0754088803124e205f4036811f162a093c84f85b30b7e2cb459a941d22060ac208fc03124e205f45f58150817701b4018817d05ce060411b8283023e05445b683dd17f5022e144839b0a72010c0d8856304d61004036816b0a7a1d6451b84e706f2022c05d8b52836314e41cd817b0ac614f4173831904d6100403681b103de34fca3e41ef86962844620858883630b24a4e84c482fb05f44078ea482fb312c4048c4c82232db41ee8bfb03de23c440d811081fb095407e81b0823f2c541ee8b22809714e4938811f08da010c135840100da00c4173817d0d3615fc29e8dff0ab615649bf834302d60a240258759048a08743f74343808609ac200806d076a438413f813f20b21d6450a8a3682fb047c236804304d6100403683a907461e6c29e85651bfe05f4010801f134228dc00e84b082fb09ac200806d08ca041485989f7041227aa08fc12721c60bac29e811f2755012e1358289146d010e207856900da053400980470096010c207834f00622d141a182e7002a09ac200817d21661ac4233434386fe0e8c2b285710d2611943bf806d00622c9c60f8be7183a06141a1434f8912010c02382e7002a004c13590b3069e2bf2369c54d0ffd0d3e315834e8d631534a3e469384d642ca0bec17d097307ec1da44898086012c249804705ce0054018879b2a260d3e15b947c85d70bac24489c50062159434d42eb8062124470286b10d361e3c5a2806d26e60bac093869305de48fc25c908d15da3d5c35c947d069e0c1415c46b9980a2ca41c68bd48d6300c42488e0500da4dcc33782eb024e369a349c03109221a6c5a283fc8cdf049c91f8893282d19ae3a386868c733ed47d584c71f61189626695748c07011c03680db02fd1806814811a8be70ae415b862713e1176e2f8821a8b83074401c45a5802e007c04d45a3974e142c5ce4109847204222d0c3b71a560c5a2c2c80b0b09058e0b18be489db39ec276455b8ab615fa2cec06d1641162e5ae87f90ce115f614481688a9b1ab415b450b8b8216d45d044ffa02a435c4f344f78a7a124a256cc6f1922324ca7f8c5e88931f949c144438caa10fa1e5c815278a0f2c549443b9e9e387c8388f328867079c953442789c61f5a20bc0b12415101606d821384be2de410940e98cd603a2201ce211ffa11cc7eb43e79e6a3ffc1668e78878f39cc1668f2e87870d9c0478244877f545467f86bb19f90ef60368031156e01b40188b54801b09cc32e800c874b274c27b87fe8713105c02b882e86b709dc0064333a78a1cb2195cc6705c90c8e43484688643515478743139a962dc2181d10d18b50b1e1638c14847b0d6c19041478a1602ec0a3823c858f30bc6168c2712663092132cded16c909063b2873084773fd470d8fd109fe3cba0fec1fd047908760588a4705ce103c123823c83fb0f0c5d641f9806a522417841f59faa387c52f8f3283a73da41608f3482eb02ec25c41718f1e1a6a0a3c5a1097502e605c8141077a2aba088c3b31aad023e05c83bd18da2002044c3130abd02160a082c680db0214047808900da05bc132812710b90216036895701a2035c0b7808505121eea042c95702460214060806d02de07e42bc85730aee034406d80d704ca159c01881c1168a1bcc54489f103d2104c088839d074e2e3c177852902e21d1c414814720aa0f9c6ff8c94822301b40b785670af2255c06d8085018207e409181c115121bcc0f4841302220e84207814701a227c417382b3006215dc5a2857303d21fbc5e989bb209a1fcc85f8cbd14063cac19d8714822307044ab81230af215dc03680db04ca05bc2b383b105de0a54a0a8b570222118c316843280db255c093806c82cb4f842c540878fd61fc40de911a80db15e40188981051205941328087032a255c20289e10e06))) (q (q (ReplayFast.packedGroup 6 0xca41068209051203540b48a1f02de05ec02384ab166e04349e384290455056611f853d0a7213941228329041a082414480d502d2287c02384b123aa1bac25f816f02f614fc2958159061e48fc389810d293a1fcc4e39245033a1fec6f88b590f4a0e04506430f912a0c3c93b851f0b4e2e5c3f98a23069e2e6c4c687f4861f4c3c48a887f0f1237fc3d294a682b308fc29e853909ca0914194820d04120a2406a8169143e011c25891d50dd605bc0bd853f0a5615fc0fd8377033622542af81590fe21d8c5cb8b5d263651146444245865208341048289047e035402384b10a724754375853d0a5615c42b7927122d217a48d887e90fda4c6c38982452a1e4c5a122c17b1bfe529a11fc04701c605bc2239343016614e4144852b0df610b419485ab268a05ec106853f0a7a525411f91b10b160c3c2ce8371005108fe29f9495008e038c0598539051214ac37d842d268a0ca42d5817b047e15840d0830f0b1508fe223804701c602cc19485ab047e4d1437d8539041a05bc0bd82090a7a27ac23c82450ae20ee422242458a7e525402380e302de111c9a180b30a720a2429586fb085a05ec29e846519ee19c47fb8e1b1f6218949f3824514051196223816f0afe14e437d820d065208242d5823f13d611e402380e30166341c232853f292a4d0c29e879b1bfe28ba23cd4f724e215fa223c04701c602cc29c82890a561bec216817b0a7e15bca4a8047268a111c67b84778ce22d72223c04701c64d1410683290b3a162a222ca0d031e2622214c2890652011c1da86cd05e6189c4e342338b7e27fa086c289065208cc11f80ad021a05a430a43959eaa23ac1dd8f6e83471f5c0d187bf158e2d0451e83f117c22afc97c87cb0691068e1a781a307ae31941eb8cc52382331a1a7cca518c22be48e08ca6812725f42dd80928527366c5b8422b83f24bcc0ed87ed14460bca0fcc2f705de1b6417241df82660576101803d02ba433483041af997606bc64283d118f906be1ef83eb18ed063616d82ee8317062c62785b51855062e2d78984800b00145e9415983ce0c3c1e241518a060b8c282411fa7ca31ea08cc9d302a104562798daa818752fc5ef40a79aca222c49892f680f7049ca3e4005800a15cc5ee4005814e2f8c2f7807b03ee0694149800510ae21e45ea869302b2149c29d8f370c3e400a053c07b03ee0694149800510ae21e45ea806d15ba096434986091216212c48288f5121223bc0b7846d0af22f842b38bd90ea6154c0d7822917b617648eb8159018214ec2939321023207e479b407b80f615e45f0407b8526180c09a81f7034a001442988e300f6154428c407b97aa01b456e86930526180c4f689e900f606341118229101604d40fb81a5000a21644a1885304b21824485884b120a23d4484894b014e10a441580c3093a04648b78475023e4a22053c54f03021d4c40586091212252c464847708f219fc038818b28a20454393407b8ea6202c14981350a1a07dc0d2800510ae22dc42a889f10a62f540368add04b21a4c304890b1096241c46b8909129623bc48885f513da27a42aa8447045617fc5ed81df019640ac26b811d00f6029a115c1f7034a0a4c002885311c608ac821851a84572f8c5ea806d15ba09643498609121223bc3a98555088a111c4058293026a07dc0d2800510ae22dc42a889f10a6241c46b894b122217d44f689e90a1e077c28d872110e6126c35a84d483bf10a4975882b0efa03b40ef839510a1062e304890911de241447a81af0a1e1e8c46482230456153c2c9888308ee126c32d887282b307dc0d28293000a215c43c885317aa15cc5ee869302de09740ac818b0a521a5c7dc418b83ee0694002885710f23f0430f8f1082b3159c5ec857917c21d4c0368add04b21824484894b11de27b44f4842914ea05640c5854882b3202c5ec846d0e3a4a24977846f06fe46445e6903d02b23c7a149cbd500da2b742b98bdd04b21a4c3048909129623bc0b7846d0af2159c1498be117b21c7429b853b10164a249778eb308de11d41bf8ebf232237040ac8bcc852705bc0368add0ae615e42b38bdd17c22f6440593af0ea62424477894b05260d3c1bf81d10efa19dc559844123222f341d08e40869f0a4c5ea806d15ba15cc5ee857917c24ebc48488ef0ace2f643a9880b0d260d3c038902a869f05bc12e846d0e4e40f463890fb030215542208ab30d360d3c014429397aa01b456e857317ba15e45f093af1212252c47788c910161a4c2b38bd902de097421285351d163b5c1498eab0eea11f47698071255e0252149c75308da0dfc0e8877d1b8219ec239948900ea464475f88751a7240b41498e928d2f05bc5ea86930d2e14dc29d8eb28d2f1c742868bd500da2b7412c86930c12241c46b8909129624142fa81a503ee27b44f48005026a214c42a88e3113e146c39d85ff17c22f6c40585510a324a2497787530cf619fc1ca88730f52126c48b86a109a91546287856717b1146e0fb81a5000a214c09a8bd500da2b74349825917c6146c38285508a37238c28d87a30aa31afc433418b8a1a154c2a882290316063423892ab1a1d1a4e2d78603913a2f6a161c7eb06d20b0a2cec9e101620d9c504457da0ae0ce469e88b6800318dc0d580008ad311b45a2455b90662954036836521ba179c16f82e713860eda273c69b2226) (ReplayFast.packedGroup 6 0x19f2396c7f329e24132395c25729591c8e020820b0e4906d603e82511212242c430884b036a08a425e44378eba10da0f0c6ad03c11c8635d91408ceb446c33a85508bcb14ec2f242f1926e0bc22f2c5e50fad1c6e6088cb71899157e0939063015a02bc15f8db286530ca42af47198652298238bc32919710436194810c8e2b0ca45ad47138652209a08fc329023d072e19481ca8ab70ca42ad41ef865207ba1e5c32907950c8e194832287870ca41e14119865204622d0c3290b4102e619480b8811f0ca404743a586520e92388c32917811c361948d48827b0ca409e429d86520a7224cc32909311c2e1948a888e0b0ca452c470386521db2379c32910011bbe1948e668dd70ca471444b9865212e2353c3290d4d1b961948aaa8dc30ca472140a58652029236ec32915291b4e1948c7a8da30ca453246b586522c22358c3290f050a6e194829a8d430ca44ed469d8652295234bc32912d5078619481e08d270ca4379468d8652279a33fc32913c518be19489e08c4f0ca43854625865240fa30ac32913b1183e19489d68c070ca44e945d58652273a2dfc32912b104ee194813a8b4f0ca43ff458b8652205c3d889d88b0b018c8a5451b88fe1392132cc1d1186308c60f8c21145e1614570825904ca098428d8bf70b4e1834484890b113624d473b92f707e252f42c587e50fc62f4c60b8867083e043c38e877517ce27440c0817b06be0be41aa45a783ce09842d685b1042e306c295927684cb308c1fa82648b0b30740368b2704aa28bc60f8c231186183c485893505ce162a28dc3df184513b693984ec897b09448d643b1852e0bba1b3c32910fd0b8e36c89cb0d1e1a2c55384bc8327064c17186a905ba0d1685d895685c70ca43cb8345138612643d98329068a04fc161851b093204dc1d24193868a04fc16185a703260d142c2840f0761064e19483670786064c89282db05c61bdca8945a7881a070c1dc43f386521bd41f94585a036146c37a89a68893510c34084488a9b1ccc3eb40858e6a1d1431d4045808a021228ec46d124d13fe3128fe709823fda0a8d23f293a054224bc4df29b1120e4ea8bac8903195424041bd865206f2223c44705e511e616f917e88c71d04a1d4433865211e218fc32f063d10060638b6e85c70ca417186d287ff18dc43c891d066a1dd43e2861886d31dd4768430186024c02041c34101050c76321921685db06ac28f42c5806201b459841bb807a06ea15bc47520d108864d18c22822310d408841eb849a346a0ded063024e072a04bc75d012d06ee0f5802a82831f2476a40ff881a42cc01240a7837636fa04dce7b293a53cc55a408580c6120c04d404380aa00dc23a8a5d0d7a4d4a012c0430ade1d742008b9104d60a24012840f05ce010c15b862b00622d140259271010a1584214894d08c600c40898dff289a07d2012c06d002a00949b980b1146d021618c831d00da00c404280ff05c615343c487ff06d20ed2042c3c30109010e0de814117220a94025840f05ce09ac03680310802029c11082ed07fe010c0db8e15058a44947068f3e858b0f0c16243ff8d762f8a176c3a907361aec59a8c550b0a2fca110c2e717220a940a081bd0442029e5958c33178a029c627422180960b9c59582a504d601b4200880f0dde24e4498890d11160bb4110860d0b5a13fc21982168443088412a82d716390bb6a3185a6837b0b9c5c8840f0b7e255c12381bc82832e44152840f05ce09ac0188401186a2f1c6258d65111a2434451814118a616fc2eb85ef0bd631145b78c2d092e1f6a0a0c031186a0a945e38d65111e1b442fd8c4b100e255c0188bc707fe52740368123278e091c95387ff0e9a1f9c3d18c4529e604dc2e888fb0bb20504176851d0baa2b5a2dfc40f05ce1f54a8d8aa3172116ae9bf917f09250c3e7678abd1d1105fe1878e8900663752021c7f9079a0a2420782e704d601b40188401027e010c3ac817f12ae157c04245a7965650e22ced48f18a9162e4b38bbe8abf034410486cd14a9154636787d48a9f192c471893f0a9d020e01d861f253e020c43d454f8d7e514228fd29f001601fa261cfe5098e3fd47f284c30a6a3eca0c8c3410c8e1bfc82188e3127e064228dc62f0f310276194809c83bb099c0ee427d80da09f2287c26d103d14362a6918c85871fdc161450585d6027a279c2eb117d135e02380df09ab08341948a1488cf0ca42334263841a098a25ec289150d12e612f8b4e89630ca430a449b8cce36b20b6c28902d911f63d985ef11f111e60c982b688cb12ec42184b488c33cc44da8f1a88bb01b41d74447a8c20bba222c8150dc22a6a214c53524e10de619792e2869f1fc43f58b88861f00d401d8dbe847f415436f850308ba11842c3823e848b4a4c4ae423f8cce0bcc529882505dd08d62f68a8e812b097404a41a385d60de20b4c65f0d1905662e7857e821b1e3c5d740679a72393c0338234820f14f429c869d0a7e52541228329041a0824144823f01aa05a450f8047096214e48ea86eb02de05ec29f853d0a560434014810709ca12e440e879b21060c3c37c410d848a0ca41068209051208fc06a8169143e011c258853923aa1bac0b7817b0a7e14f429580c109ca05642ba8493021a22541878a230346544c25e41a3851249dc46685a70fe227e41da81a2861f1fcc98d930e821b)) (q (ReplayFast.packedGroup 6 0x3b4409a8342817b149c7f940458a6a01140d88f32808b011429d82cb1e6a14d41658f2f0a4e02f41658f2d08fe40d431e853d02fe447474440bd83e214d429e85270a7608d41e3823307ce191c37f82cd1e6251f4a7180bd1dbe3c9c32f84c8817b02f418688b886e723cc28a42358a4e39c41668f2c846738d473c81c51c7907c623f86550cce110c34c80130aca4a620d8c53b1ffe3fdc293853d1fe60714767414b9d3a3a2c1608ed480cb012424b40078916001c032865529d60dcc24d85652a0d03de32386190e521f1437f8fee800f118c4d287d7000e195481a804901ee06c434d83670fd2052c06d8a8103db00941fd414b85e60bdca5f859681ef26943eb8655206a019402480310dee08d421481ed03e203dc05081e7130d03de47d80310fae03dc0a541f1874e4d620a5c8f116ba016c0a5823300fa2e620f6c2e9006226943eb8655206a019495385df0d32316430a90cb03da07c41ab8355073625020f8c53102f607c490e45df87522b2211ac289046a1a641b388d906130c2499e423585de1bdc01886690c2a165c06a817b046a35a40fc41418f8e05022cbd1730142288a281ce1705823782231c65512750dcea758502853b0b2c79a429b853607a414e42b189d242345b340959fee1f1c7fc4093966a0e4c609402386fe1bdc01192f312aa024c8b682b109e600a42458094856300c434786550561024e33480230dee0dfc23192f312aa1bd42f380930d32194c32a83730ed6416c2d390c924864ecc0bd859711310dce8bc857e81271a3c01186f708c615bc1bf848b25e619a44aa828902f6024c11893bb0c760dcc0bd945c86e70dfc97982b512aa14dc1a683730dca063c71c409386fe05ec9798d9112aa0bbc14a82b5051217dc29b85e70436085c0f4881116ba037404985df28bd17de0bd837f25e651744aa446380461bdc1bf92f31a3d06be245802880471bdc37a85f70512008c231837f035e4bcc17741af8bce0ba40d7446386fe118a2fbc6f50fe20d9a2fac5f506561e722fac2891aa5179ea4b85e68be7082c06b80d10d9a1a722f3c5ef23960dfcabc8d1e8b93004c00e8e690fc1067e12f91d505122dec0cf821a8b8f205c84845c58cbe19f20afc15f06cd170e5b78b69159a2db412c956e8107190404145a5803a39f22acc601275d13fe2dd8c42873f0a541cf42459016091222ad34308aa48b402e84d6899b193c03f43a5899a3cba04ac28922f215fc04a872710ca40d215ec8e3095d071601d81c48467264c1198b0f0b662c420e2c61f10f6216443a88e30682345482185b9209d050e27f8638821712443c78c590ca6042c3a5853b038a0af4294915b0ace073499281430cca1b5401885a50a7e14dc1a6831724ee1bdc2f383a50e4a0104a3e43d9a196183a085c4910a760714329878f057a4c940a1915b1d8e14fc29b80310e8e205c30a826913520f6410d810b05dd0f6601883d88a9f096472f93ae8a8f193483043d995da28341e7c0b12465065e0cb83cf16c60f645fa43cf87ca0f3a27ec347078638fa07dc11309f9010e07d80430ca113f65cd87ef00b64b7402a80fb09f915162ac8702850f0a1c14f43b185b60aca18ac53b005109fe3a18545102e17bc8e8827f23964aa213fc5ef0a8a205c8e88da1151e5544387827f2236154418a873b0a8e1bcc12e83b90761151e1a383b187620dea2a2c5ef05ee0c56387826110361044a8d834723aa0c522a1cc5d19162bc48e08c8c8a5f0b749f64311a3a22eb20c8c191062108b60c8822c8a2f064441d45158322246a267c191122d11be21a8ab888ab017c916444d829e292a085c0412296260c2d2809f00be042c2f98d728233046486942018ca6189c31d4191840211542428191040b199c8ad4201889a08040c88d8d08de34dc26785148403145c68b82051b020804020806303a235aa28bcd6f1b1a06446a3846f1a6e18dc43a88e30a2e1452226c44d1af1134e23a864303560cc41018996899f1c1c4ad4455840a3602227c0ad015e1c52102c1910a2a0814226c53b032108166bc82050a2e11bc69b420591ca40dc102872f08aa06442268d8d264a14fc696444d889e11bc688420591ca40dc2278d17089a239481b8455032235549928d8c840306442698d370a8a364c10084251b16133c690895f116e240410244d38322134c28ac5291b11134e69082010a2e23a445b895f1b2508066bc8d21032215040c885471a6e362c6c9820109a617dc2fa85c5032223f447185170a5e3622102c5f70bea08143e585c888df14fc0c8444d88de113497544d580be017426a41918322364c6cc854f1af2170c6c4851511c624fc2a18d251a6d170e0c8854f0a5a35e22a7c1911b32364c6a385f9007e1454893833d0a9d06466cc8d931b1606446bc84cd0b86240445b8a251a8d06466c58d931b32171c69b85f71a8e1cd40c885fa8e6b4bf42fdc5271b11171e2fd8d210092362c6c98d990f8a17dc2fa85311b124bf428a84bf098e239c6c188ff0166344c2e345fb859e364a2fcc5251b1111562fd85f908a900ae326802b211e22cc30d9038899f34846c584cf1af11136833844c8e5f11bc226444f8bf617e402b8471089d179e67c85e70b4d1a5608284b929d11a0e9f38c990d7e329a261c6530f1e1a520b0c4c31ff5005e12e806d02c2005a33ec7750d06) (q (ReplayFast.packedGroup 6 0xf9e1f48b7086270f9c5b8831307d23042189c3e700622cec6108ae704a220949048c4d036a04043048c550d0e0c4a1f3c0311676308457391eb189a0404a8c8c54878f0f5c1ef859d17c10f0612e816f0bda0f0460883d1210a2ffa1e0c16f0bda2094a4d957b17c20f5c5ff43a398aa30441f68b70872b05f462692671216212c1ca807d22a212f406082291552053410d80cb0bda38da1cacb3116661a04593438996622b9403e8c1e86ef53245e9406b81a2035c082826b1a76274453986070d9a01aa03ac07501de45821b6c7610e8232d21adc05724fd0d0e520826e828b086c0a241bf816250120c5c1bf039a0b6c15f89d118ce188c356818a867f12440d742eb8c9e192c7ff42e585ee206c88d90f104362a3c18882e484b71d1c278420d80820f3c26a820c843b1a2c5c341ff85d61a920fdc1b90386102a0d4c06d001a00e20d0c75d216505962cc86eb153e2a94205414583fe2d9a07fc7610fc103ee10e887280f706d4933404381ba0132006c06d001a0b9c012949d020a105c4db937301fd003603d8031168a03fc1738025020a05140b2804b001a161c18780fb22b2010a07dc40500ee03ea006c04b01fe01b401886c30fe6016c18781a1080a491400687ef164e307c60a8bf703522d241ef8c1d0bd2308a0d0c04b01fe0c3c36182e7004a04140a28165081e01b40188043001a138c5ae915721e2080c4b088f10eb629145b78b1509f20ea44c793488087016c036811317361ce43f781a100864e1402a858f1dc1068602d8113034103ee39c80fa83432e6c39c87ef25b905969bf866d0a11051603d8289074600c434d839b28fa051493885350be61fbc56c4145804a0b9ca3e812305120e8c018869b04d60e841cd81fb0afe06843af90e106ee18bc34e814516f6059406c80490fde096a0fdd37f07420d941b583a30736290c2bf924703f6434c6ff8bd2865b07440a080250071083614490fd0162082410688dd005a2a5c16d813a861b12a420342c1891e187a14dc10b02e107c633381f080571dd401540218026008400f93f9146d08ee17781db1ae508d65ab82d90e6108cea6091fa843b1d3c3d0871f1006133c4a4406980d234bc4198a0c83e312149bb41b1921e31ac25b947b1e26102a0c5c3670c2a1a6208cc4bb29e2166c186902081c3049c34b40ab831630a427f8c4880ef046403b80ab028214d40d880e0828312348be40e18a6a012405593450512046402281410a7a03840378811042e09840fc4141801a02ac03b8119009214ec29e85770aea2a141308704815701dc08c853b008a00c403681270252003429a87d70a7a15bc2ba819f0942554405581e7282a2a14173829b07360d940a040778a7601dc564853d19ee04640fb8045091a14d40939035292a149c31e862303e208748e98670843b4c6c39f87f3065907c67978ecb276e3fba03bcac90a7a33dc957800d00ee14d42b7852703a61f5c33841d39d963e4c7f78e1b1fea0aa47fc4119823203920a5c48d089d04660a5853d024e14ec08c414b81ca049c0a5856f0019052e18c853500ee4abc0228113047616240a4c53b0fad04661e6800d0ade14d403b92af008a04620a0c535008a4abc00684f70ade01dc8698119028201dc293800d0512011421c80490a6a4abc27b80e11bf2429c86985770aea15bc0a4814b022604a420986dd0ce208ea0a5c535008a4abc00684f70aee15d42b790d300921bec1448811042e098467d4149aaa2434c070837500de0e1420993450729050603b800d008a14d495785750aee15bc0a0840d0771050602484f701c2050454283b506da0dac317840b0706434c144804910222ac410e86dd08ed050602484f701c20a240a0955119d2085a0a0c4f721a604660a480e5022608ea070c123015a0382073c319023236aa03bc53500ed02ae207882880ef0114055852726361cfc3f980770d5502ae024944727f24564293842c80ef5394032400d8a7614f429a8527001a01dc0fb90350c7a3fbc7658f2f14fa3fe203bd0350c46011429d853d0a6a149c00687d703ee05049578049151e554405580310252280c4e8927300ed02ae0fb93450e0a01dc1308a032926074c9228ac280ef3a8423084030f8a4bb4187400d8a6a14ec3eb9159206a18a4293853500920f040248b77028240d431e85270a6a14f429d92af008a01dc0f880ab1c46003471682331bad02ae5bb81f1029607c45bb80ab01ce0b047b540e7826a00cc0f88b7701ce0b047af40e784e6039c05194db071102ae0198f371e7a3ce47948eeb1dce3c7c20d81350dfe197405582770bb901de0a085270a6a14f429d92af009201147508b7700ee003411a8dd71bb237746e98dc91ba219741ad423584660b046f4423384660b046f2423386821bfc4b2893f11c63464281400d9da236d46e08dbd1b8600346dd407796ee039407380a308c2100c187803504e6106c09a8341077a01dc96182f0828314f429d92af008a0504072811303ea3b3c79983411ffd05060a08535036314f4aa84141a06a18f429385350a7a14ec9578045036207dc0a08fdb200a389c23987d70282400480387c9184506c602481b101c907c60f885a30b7216dc67141f199be142c67641b182520e0a0a0c1b102820cf419f8e8e828307c47478dc50282267a0f8d3b71e7629a46ed41b19e86) (ReplayFast.packedGroup 6 0x18d2104c14d10d9037606e831b0b5a49c454040dd8412087c06e835d28d201641f78bdc81bb20642d6915701b909063408c4481bb087c2db85ad0482533c2d6821f0b6e15bc17b824107d22b7c60182430ae615845928c09083a03746034241a4e20fa4605421f84122db42d6821f240249c4013856f16ca2b342b98b1501162d8a10fc2090ae22db2104c5ad0b7a1ff43d88209162a09548fa8b6f273624244a588f9004e1f5c38e874716be0e4481787e5169108262d687fd0f6247d42de82090aee2d92104c5bd16de16b43fe806d159a11ec0138ded1caa1f5a0e1c40f00710686a30826b034200920dcc06d038606e4258418980ee124a08ec8f3109a154c114821f0239060e1c58c3117d20f7c20f8bf882c71d7473a40c5820e05ec108820902de4a040cf86a1033a11741da8575001901d61d3806d018a2b7c062816f04ba01d489480c103ce0e741d583a706fe15cc0138c0d10164ebc1228559121203ac477894b0c4a2f949ab847302c503160b7825d00ea42142d6839d07560dfc2b9806d1c562b8c013816f04ba42142d68e2b225203042b98bed04ae346c453894b113620340c1871d06aa0be498f82290e5501d61bf857300da090403a8cb715c501d612082d7073a0e9c1bf82571a36229c4a5889b11de32dc406857300ea0b7c2e9867b0696283c0c480c508e646442b38c3a818b1d5412b8d1b11562134453889b084222bc08d822901da031417e836085bf32dc1e88caa84830b5c1ce83a706fe09045f2806d15be1d542b98c0d1016499ca13890908e623bc2b3816284830e9c2b98c0d05ae0e741d3806d15be202c2a78dcb177a090460342d78756009a0c4c2fb03124c7a15bc70f0e2d00160db8004854f17243a8429b9026368a14cc81709050a0e698861d129d08e63ba8f34843b00dc15b41938fe2064a10ac1272155059e3108166827704ec01c41ff89220a6a0fdc69103fd02d605a83b083df004c2d241cb824e072a05cc2390171023e11c808e836b00349c4419b85120cca0a3c239028d02de05b871283271fac0f741678c5a357205cc22f0171023e117808e82af0c141ba413b801a027a088d2bd0c6d040638b835481bb1ec436b921f20d612cc14487330b160d0a013c10116e2009c1fa8c54804f009c626800f01b904060138c4d241e03760138c4d020217a45b8881918220f941e98be117fe1ecc6b180dd0203044460840dd804e1784626402781ba315401383f516e1037606e802716e20fa41f78c1117c21d1c1d940dd804e2dc41ee8bfe80b31ec42eb88e0804f0404628802701ba304402c81108203037437382f701ba3044080811187d63152080c06d01ba18140c940dd81ba30bc09d8c510d7a040403682e7166637bc5e441018202315440d80dd185e04ec62886bd142e2b9c84882590196044462391410c1a428489f87e30d8e1b144828907121623d446b884b09b613644ae84751cda190c01b849d044a03bc48f85130b21040606e8c2f0276314450d8a17100e1afc1f883df17c22ffc20f8bf102ae0e9c1bf8b3304aa061443881010fca1f8c36386c50d9624244858ad51792226c49a871d05ce0d7c37683c915ce1c0403d891282af0f7c5ff83f117c2107c5f881e701ba30bc2dd86bf100e04ec628826108221fa47b9924505f2055c03682e7166624bc5e44157854a314457382f3019640ac89b913f2b1a0b6c48489070fca102c44d888911ae060416884db06c611d40ab40dd81ba314409dc02703b5037609d8c552af2037406d804b0bb5037609d8c550be2446cabc881b101e1b9c13082f302ce07940f380dd28fa05de16e82b90f5e169a06ec2f30be2446c50c80dd0412204417282df0532169c36787432a31059e50c8219042e037406a883f029a0dfc50c840b03f6066c599897f187d04ee0da8bc905ce2b9c09d817718e6079c0b3417784b2286406080dd01aa213c61b810f14de059e1ef8bfe827706d45e482e715ce0964407826114322ccc0b380c101ba213c8a88c3718421b8c08784ab20aa04ec0f184e1042d059e0da8bc905ce2b9c12c86bb0dce09843028a19042a1c8489f83f10d861b241ef8be1186e2ffc894816702ee12ac1ca8c20842b2b9c12c86bb04c216b42d88c4703d20854295956f0e7e129c61b41b58d760f7c4b38bff1272079c48681b515ce01b49408b330b5a095430641b58d960d24ac680c10b5a470a02cd579182218140da82f707a201645ff41b5aaf201b40c9c5e70e3504462de85af16e2311c2998c11291e0f8c5f040278c0a0dfc38d803115ce009c6178259104a0ba45e480cb01e246dc424884b1116242c0808c552122311c2d7860b0fbe0b5c15282a721b22ffa080c80727e9009e0c98a1905de009c0f383c102020ee41db8111068e4f347b982e32925009e1e0819305de1b641bf8c11218a22ac426803115ce286408083b9076e10d408893cb068e1cdc3a485ed0182035401384e524d618ec2548c368327064c1e38bfe8327064c1e08100832706d42f681e705d22094abd91c305064f1c0c986f8836b079c4128a19248a46ec3f987b7043a1be2080c37f16660c4c59980311676027c610837f15ce09441f391eb189a32dc60881b50202182462a85ad05d242fc7bd824700b50f9e5998c2107ce30440188ae716e22cec9048c4d020231543a383ef17c1))))) (q (q (q (ReplayFast.packedGroup 6 0x1552064c3a1075a099c2b381c1104a0ba45c8868d138210ca061c8631e81027e37d8573285102162798491149101ee05882b328061e1ca70406b818a43f2025c08518a60fd40428c532662012c57280c300d6312c0428c53100e0324598807b183e027c013856300f230f2061c0c3166203262bb80d08187030c04f8027010a314c1c580c917dd03460258ae500d6312c60f808518a6201c933890911de030c1798567187a03245f791912326110491f8c348193107c08440c3810a314c1f88bde813f021462983f516de314c1f880c32665021602582f7010a05cc61680050096032404285751c66027c1c48e1a8193012c2f785eb01ca02145b780d115ca30b40648e330aea012c04f83891b5d03465b783e9181d02160428b3101ae30b42f580f917be03440b7825d210a0f5c5fe40d1810a2cc406880f98096342a06bc04b010a2cc46858bdf010a2cc406b83ef16dd035e5ef800502de17bc0a74085804e01ac625804b15ca06940428c2d000a4ebc484886101ae54b407c8c1f013e0e240d98e1b0bde53ea07cc0f90ac630f207cc0d72a5a012c572806b1896009c0d2817d04b225fc92994fb0e3a525206bc06b004e02143e0831901ae0dfc07c804b15ca312c6168005034a05f41c4902a81af0c640258027034a1f0406b80f9013e0e246f940f980962b940358c4b275e2424477825908da158c61e925323c2361c9cf864128a2248c97340d780962b940358c4b004e02149d7890710d630b400281a504b2179c6f38b6f00b20324622855903b206ac1034085810a02ee2f591ca810b0a2402581a5010a02ec068c0f916dd02ee21a85eb05ee0bcc130881b291e55e41da91ff23aa43c4a4a90bf0cfe1d0c3d786cf09da431a042c06b189605f460f81a500962b9403d91510bce1002035c0850bc601ac5b74085a4e20212035c06b010b012c17b406b801e01aa025c04b16de0214035c3f518a5012e4ab80bb181e012c1738bc72186312c16283fd004e0fec3f4808518a6036c06880d7024630b41fb83df120a2ff44459341054a482c6b28c34809702ec607875d00960214629806d05120b9c20781ed080a084c082841700d604261ef8bfc810b02ec607881b010a2dbc29995790bde0684006819f03da036c22d8606810b02ec607808501f30fbc5ef40bba8d604246168005081201b407c80bb2716047c2f1946c823f03e4629840907aa087c0f38bfc821303e4629825f01b617b41ea90d717f903e603685e90bce042205dc0bb17fa0f5462940bb881202ec013847d023e049429c853701f218d2092c1e70812087a05dc1e7081201b43b783eb18a617bc164911b088e02ec0cf411f86fe15c4084ccb71895037612989cd1a3502169f2828928c225b440d81a1004a0374006839b02465394a91811f02ce1c0c3d786cf090a11fc042865681bb012ca3040bb8026007414a87e0816f1b24407922a814b071c22a404da7560b2c344401b9bfe049c23681a9009a4eac344801b0ede4ee419780bf059a02dc72e404d88da37fc0d480a50ae2013205bd29b1cc902963378dfe809b37fc093801b2402398c0268031077e1a22026ce630ac209b4036803108da0b1c73185611bfe11b44b184d1211a18440ac85370dc212d425b8f850c56188c05b877503620dbca42401ba772006c0268dff02560494036846d0afe4dcc4aa82e728c251f401380a524161cf451581831651006e036846d0062006c4b184ef0bf902ae0e59232809b01b41c2402383a204ea00cc04d021100162d684bf01ba008c00295791036098488d82410032031410c81e50dd6481426540198b5a037401180052af2090440d84bf0436234c03b911b21e20c440c740178aba102a002c0dd00460bbc002810304be01b401882d3003216b488d819f21e2004c00e801701560a5466789f923960f0a055d497076d005e2d6800501ba067c00e8023223601b42f382ef097e02ac2e48017046a01dc25b8f8909823e3a00bc00501ba008c03685e715d9001606e802305de16b417b88170db200142f380172236086ca19901513aa126405d83af15d902ee05d837c802f12fc0838ca905de0bdc36c911b0532005c2f38a8f03f202ec1d78a0c817716fc1698019052e153200bc2ef05ee1b6440b911b0b4e1eb44ea825b02f6521c18b8a8f06ca07e2002c0dd00460bbc17b86d9102e12fc2d6816f04ba005c842800504b6551ca198603062e07948318a2c800b16b401180dd04ba05bc84284bf002e0bbc17b86d9102e19fc2bb8004815717fc05585c705ed02ae0f4852b0941022e12090c2804716b4045927101ba022c01185bb017612fc2d680ab097e07a44c38bdd04c20f6c27d821717f605e49a28d3a8117008c2dd82bb01760bdc8bc80dc804702ec2d68ae9004649c46098571004e15cc59a808b0ade308a120c26103d213ec0628216804702ec2d680dd097e02ac01181e904c213ec083821680472ba46278c132212314c44e8241166a304c1bf839300460e341c3802706da2f8a120c2591026457a05dc4bf017602ac06e85ad03d2087c52b80d105ce14345c840bb8b5a49c403680310ade15c4013824118a62cd460982210175090606e8571004e16b42b79271006216d412b82430482306a12bc571004e49c4036803104ae311459680bb1815095e938824383d2087e12f821702f6) (ReplayFast.packedGroup 6 0x14f476740338122387c01d80cf02ce020c0198f4e812300ec06f8f97019e059c33b8031091a14ec07a814f157636ac0488f4e8077037c7cb80cf02ce191401886e708da053c767803b017a387c29d80f51ffe17147a740bd819e053c05e8ece81bf033c06f814f1d9e059c0a08e1f017b077c05e8f4e81bf033c0b381411c3e04447a7803301bd044606781670282387c04180df829e3b3a067c0cf02220dfc4ab842500620a240b480290082018c243844f285200b4a6e80df034a04bc76781f7066a05520b4c0cf03ca0442067c1ed1f2e3ccc0b481e5019d05a623684750046387a067cf4f12ae00fc37380cf02d212fc18c81bd0212387c0198ece83db3ccc01f842502a219dc373804d1faa04447cb81ed202e36e20f6c9570dce448c5368e1e82233f5432e84251e66255c33b804d007e054401886e7022229dc76784bf008e4d145c841e5a9c62e42041c1511e66020c29d8ffe8107363c373861f14f621dc0b3892125ce3f540418a291fe5077e038867708da38bc23a82d502ce3fcc29a853b1fee07147ff40bd806611d40b385350a763fdc7ff81c5017900ce01986e7067605a20a8c64502a1070640e929c83530a4c58a419588e20d6a0a0c48d035205020abc15728250566725806d05ee055ea378e4b071e0dfc5c8819500620ad48c381570ed2198476381590572260c01441a7863e3aa419d83251ddd020e32081350dfe0d04a6b84c501060b0443a88771006069c3b888e3124253f428c86850f46155432d83728373109485886490c8600647fd41b39966219a0d8c5bd0d7a284a0d0c6bb189d067e35d8952831f1af468641838b0252344cc85b316e50606340802682fb42c400c873882eb33dc5f141638bca01dc0b1417382de179a093c127041905c65c8806b12ad05ae5c8934512ad02564b7809482b3195434c41518c7e3cca0a7c53d02cd052e16c8b90828f209452386f8828b007c1134143809a124c570405b829648ca017cf311e6a3cb478182a91d11007e3cd87a501ae00641ab8dab148a38cc3cd83fd104215d4282801f05d2006406b83571b560ddc70287d10f66016c9398f7a803f20843cd84110462035c00c802f0502542c3b08669053e007c0a1835707e5050e3cd8ccc805f38cc3cd85750a0a0ff401790dd00520bca09dc0c5279d035e06b83a912ae0ff408340d78f3638cc3d2846712ad00be3cd86551c660ff400c81a3091624ec29e80d71b560d5c75483770276127c017413b803237f43d28df70f92080c3eb8b84821b1abc211410b8d961142074c2f501d1025e1a28b90803b007400a809681c7012407140eb806236cc27284e9137a017c02e870b2465026e12891e881131b240ac40198a520224242853b1722006429b84e509de054444a408983fe194c3c7853b09ce456c00c8b911d8e1a6c29b80890f22081404d84e48113198c33289d509d900660868019006205c200cc019021a456c33186310f1e3b1c29b853f043655440758669040a14ec329810b213614a4044873f027639442f4827f0afe06dc59c81430a2205ac124413b8ca6456c31882050f1e3b1c29b853f2aa214a40448747027615fc8bc869a827719944f883d90d3503ae29b80ea8217456c318862d0a6e08143298deb01d714fc5474019821a456c33186310f1e3b1c31685370cca081429d8653028a14a4728853f02e6042c37b814f0f2204ec806954b232a48fc6f581471bf615fc0758019078a3f840608b8d07c20914569413b8f1e0434763813b1062426ca3e413b8a6e04ea0b9c78f021a1a6a0a2c10d22b618c43c78ec70c5a14dc102853b0ca614fc2948145080e37ac8d18464828b3b1c0a28175110211920a2c14301ca051209dc0e50275053e086915b0cd2053a086c53702e60434245852912c605f4245810d12c605cc242814301ca02cc36d80e3008e550a0bec48509160bbc072923f028602cc36d8a0082f32ea470f417380620434242848b0f1e194c9e195130a6e53944b1909b0285059e0bc8fb4821b1214086923f0f1e194c144816702e64f0ca7282f282b32024378410d8f1e1244242810d02b205f429f817f172211b4324842f11762114458902d03020ad41658edf004e375478d899d136506062bb8e4882fb05640868491090a122c2368fa51c023c3c02b864b24fa14fc7574159821a122c2368fb506f23cca086c16714c6122c29f853702f205f42bb937d081e1e3c14481730ca611b4248853f220e14dc245815902f205f4294817f0c9210bc45b89011162130c32c93c3090a04343e082cb105a05fc6ea8e891e363cbc7938edf1e5a4a84101844b0b9505f63248319068e0b2c7448f2f03be3bd20b9c48b0dce1bd437b868b04021a7c0b9817985963c3a0b9c6490a7e1244236817f085e22d4496858d0a6e0b2c3fa4167891611b47da853f1e663b3c92d88bb10fa3ccc19d8a7482b31a9c29b853f21360512017c5411b52059c26e81591b52195401784ea82cf195421f802f02b314b46fa41498a6a0522080c39b0201053e085831481f3184c07c413b8a7614fc8468144825716ec8154125900e16ec91b411f8a4e3cb2084c0c50372119a07cc40d04e1035e1bf853d06ce0d5c6d580f90af20ddc06b40f986fe14f46d583570af20ddc1c087a500b606fc7bd40d79ef6016c0588049048e0b6407f40d18302)) (q (ReplayFast.packedGroup 6 0x26604c809580da0252053c6bd0d762ca48d28b34813301b458a946107ea2cd204acb1507d22c92017c099005e195429e8cc90eba00c4089848b0032266c0bf89df014e02546ea8edf1aee210442b852725ca3cb204ac019091600c432a899b13be029c3ae80a91c4214d404a8e1a8153122c01886551336006408980a91ea20154175807e8153044c327851e814f1d740898dbf1d123a44768805509990266664853d005e026474480191da21d746df853500f633c429387c51b9e3b2204cc0190eba06ac6ea8e210a6a33c404ac527038a3862048c2cb1d11020e03685e701b60ef2017c75d0a6a14f4664853b0a4e074c0178e1d1c3e36fc71083ff1ba900be29e8cc913be1d740bf8113005e0bac1788879123a0bb47678ecd1da21dd407b407b8eba05e203ac6b301f5011e02383290d9a0e0a032c03108da019434d8075025201d4091875d0aca01943b093c900ea11b403d80470652225c5bb86ef288901ee3ae807b0aca01943b093c900ea0064236876f010615242f993f925323edc04887c102ce32c42be80a68123019400c807b00ea1d849e480830a9217cc048408393ca01ec2b280650ec24f2403a879508da00c44d7852311da020c140819d16f602465b383f51861020e00c806d0cd2020c34e871100d20dc417383530d71020e0f4859f27f211e203dc08308da00f43ae85651a7201ea041c03d00ca1d7414081f100f71af46e3407580ca1d745dc828100620514a3e406588da006c0328a9100ca00c4236875d00361d840f793c90ede19cc08292a306b245b4140851d1a0e2ee40cc86210c56196436f80b3005a011c93d87391a064a5419a887510f240b44508397073210240d582ef199e0b4c08c8e7b051e111451f86831bbd0196236801b0ce61d74951806d00ca15fc8b6845f04f61a54036803126fe0b9ca2f8de7162e06a46c8818103610196236801b0ce604143ae826d128e01943f587f10ed6064c8ab832304160082032c01b08da19cc082875d128e141c95180310096060403280051a52184439685a701d20582032c06d2186517a030c56500cd01163ae8e1f0596375201ec031009500ce089843a805304540d3400981720d52003c009007a255c014803100322e440b880b1079a00cc071800709c6109c04a8be2806700a4018817100c205fc4ab8019079a2e4405886f70dea0a243738167008a0ba416d806505720b845b5807505963cd474487c700f600cc0dd861d0dfe0ab47968595064101ee23688c703e22a0413189d080eb059c5c88f331ffe3b3c53d863515021b4c1aa830b00ea0c142d040659722011417480190dee18ac31182af02da0c22022c16700c2255c00c8029006205c45c88289012e527403d869f1d8e11b40228321281a0b2c53d8ffe808b42c40b3817f0dce10bc45d88b510fa24b402d86c105960112030cb9112ae00a401881a3037a02ac03082ef293a03240754061808202c414482e905b600e438c8a6f041647ca02dcf3305463ffa019c0831e5d00a64ab80330062018400c8b9119ee00a409383cf03f60d5c0ed917919f500a602d8061003200a40d789a500ee109c003809502e90186019805b0012198404c8f95160202c4a70814700c200a44aa80490fc10186018804101bd00ce02d800912ae2e4401e8b0109ea00c437b82ef031a09f40198031005206bc87d89a50a2206fa02dc95700122e4401e82d9006208ec697403d9ff60b2c7984033879e0cfc0c5400980120b2c019400992ae00247448031020d002633b805b00c2033c0b38009097e00f405e8dd4808b1f1c79a403d8062072c055820f04162e440708147031a1c62004c03100c206f437d80f51baa016c0678167007a105402280c102a21b9c76f827500aa297400493792a060c9c10e818505a606444928321293a04c441b80a91dd1018602d80610a6a059a030c061008a05443738065097e47944598921238a024207ac121172102b605682be80cb0104018816a80c319dc78180f502ce018403284bf064220940a940f580b6033e271807680cb19dc6ea86e7008a05340bf81511e0606ac1938edf292600c42128061097e0c8407280b30b5228849228817061101866ea804502a206ac02d81d700160a2c29b8f3480b73cbc0328167019e3c0c02d84d31ba9016e373867702a201140328167007a10c445989210122524c02d806105d22094143405b8cee011403281670082033c02d8f2d02a219840188c81103a3c0c06f81a50662440206fcd1f12aa36cc15340cf8cee016c796804500ca059c0a88033074a524c01880bd1baa072c0de80ab09ca07dc98d8117139206940e140bd8cee1b9c10e8edf017a1be4412814b05dd02f601986d9278e1f62048d5031dbd016e797852900b50196797853b00b70114019815100621b9c79a87c50106059c0328f270d46131c02d86c11e5a0af449440839e6a053401e83cd0505016e3e286a3098e34c436081671256248497395031e3628a476f4045806619dc0a880310dce016c0418dd524f611d4032814f1e4e3a2402285350a761a8c25f8f2f1e6a1f14360892911c612bc08f408380b611b42c2405b806619dc330949300620134230806500e2552c19680770a7614d402d8f0303823cd4797906b23d61f143ba8d01162634240ed829b1b9500ee29b83a480673ccc06781670066) (ReplayFast.packedGroup 6 0xa24016405380022b72028c0011599011e0008afe808b0004575403f80022b8201ec00115e900de0008af2806b0004567403380022ba2018c00115a100be93986a9175900ae0c18c491332310a012c28902bd006e1fa8b64801f13946e684ee800b001400d91cb001e009200dc01b001f002c002800f19ea523ca8d8c8d07ae32fa007c00b04c200141f88c8d02f642141ef8cbe801b0dfc2f3817321ed002e00082f6800b00040028ceb001a33d43d1800b19de201c2d68b0704b2003c670802b23da164c672849520aa31a407880208057002c6778259044a00860658124801f17b45d2800d07ea33d2006c5eb0bde2e942d6800b19de14dc00680e512ad00360078ccb001a5182007c06d081238ac1f283d306fe2b2c6468cbf06564ff2005c02119ea17840108cf51032455c583857119e6003c5d2800b199600842b9815703d6229c4a588ef10c222945a6824d000a33ac0ec940b07f21584673818701fa0f9406e917b0eae52ec28b807301e609e2010c00b19962f0c007c00b199617a4010400ba41e2e941fa800f19e900160158ccb0016001467a85e9174a20641f2866b191900ae0058005299e33d2002c02b0016158467385cf000a15c4017808b199500be5a68cf31006061c1c98209060100ae2b9800a8037001467a400b8036332c0058cf50a660164012cba507de3232005c0050036332c0058cef03ee07a42ec889d04824bcc4c38b4d0f4a1fa46468cf3263a0e4403c8ce68037006c010c3eb19e9006e2048cef0bae1ec447c8cf313622d3444e8a8280170004583400587ea2e92000c001003600143ae8dd5001600dc0a7817e8017002c000879b05de0b4c002814b1dbe00840008f330eba002c1bf803d24f6143c0a4819e804300143ae8dd500161dbc000803102260154040883d205a38c421e8291051a3cc478d861b06b20064240845d1e6a059c18c945280170004005801b84d60b9c012875d2166041420b8b90801700f40138001000a3ccc005837f0eba01b417786bd0d76040c6028c13025a469458b8c0d0892300c00d806d0016009c01e8001000a3ccc35e8c050d76304c8d28c0d06fe1d741778103025a2c5c22482d31baa044c30b814b1dbd002e000837f196e002c002803d00da3ccc0538b2e803710d40b3400b84a61024002800106fe00f43ae806d02b63ccc17788ab0206002c0c7812d28d1002e0028f33007a1aec35e803100161a6c7988221234a38da005c40905de1d7472b82d3000200140368f33007a1af46ea83b707f2044c236800b02ce3f7430b805100a63b7c116836b03aa1a72005c03102c610d43c94005859600144ab831900160cec767400b82120002002c0051ff619143ae8e1f006a255c089828503ea21d4816800b1356059a005c0010eba387c03b847f09be003444c82ef26723d3a002c001006212b401e800b0d7a255c0b380010eba006417580311ffe00140fb80c51d9e0d045a2846d0066240c2ad8f7e800b000400c8fff0eba002c4ab8129097e0bac010800505ce00348bf846d067a00ca002c001001601b417782d3000a3fdc00d8d330eba387c7a7805500320d64146902d10ea14e402d401b8eba00040058957025212fc010944700323ffc0b3803f06fe01a42ad82a10c5e3dfc1ac80471d9e04cc6b6400b92ae059c005800100324b8c18c81090799002e00080310ad100060178167001600fc0008cc9007a14e4295853f003600147fc8fef066e560468a401b801600bc0b38cf71319002e3ae800100163cc4017927b02ce375401b8cc90a7e3cd467b802a80171d746ea802f02ce044c00c8f350c9a002c00d917f26fe013c46392dc80371d746ea8edf00aa002c177802f02ce006479a864d000200c408992dd08da035c34d400b80323cd4000802f02ce332401882d300363b7c022848503e21a6c295876f0f2a1e141408f2d001608f416e813d1de901163ae8dd500aa00bc0b380370226231c8798f1a80370b64005c02f02ce1d7400c8f350c9a375401b80010062044c29c852b1e5e3cb400285471162238c005935308da231c030869a8017006479a86ff0016015c28c8f1b0a961214033400180ca006c1738001199200f403d8083008a2efc03f81ad13ea482460e408380ca12fc3ae802f02ce33240418d031d1200644ef898c81070004017816719921d740d589951ba901fe0008cc9008a06ac048407b80ca12fc3ae801b05ce000401781671992044c236804502fa01ec0d58fdd26f6013c2d58e9080cb006c1738001199200c403d84470f25006e000802f199200f400d808300fe01b460a80651ead020e2ba801b0002332401e806d28be01fe35e807a803701fc0008cc900da006c21b80831c2225544ab80d3069e0a9a041c575003701fc000802f1992006c04180190f025262041c8c100fd006e8d2806d0062384434d81590afe1d1c00d8557019901fe0008cc9006201ec3c9875d05de040c0968cc9000201ec01e806d12ae1aec06980d901260e1c60983a3071a03fc1cf8be2800301b4000807f166a518404a407f80da00041fa8b148003255c3ae807f00da00f466485e7166a1aec01781670226036c5948ffb1c3e3ccc002847500023fdc1088ece80ff00bc0b38cc90eba044c00c828912ae048c67b80990106387c7998fff02fa065403f8fd5009e199c24284b908d1))) (q (q (ReplayFast.packedGroup 6 0x93c0108448806f000c35e803d006e00440058be10d0254642f8911b02de006410d90f10ca203a440d8310807b2f74008800b17c21a0412c80cf00430dfc13480e8800700f42bb8bdd0042000c02d82592ade3274a1c87e5238231845a1803d1de6327c0c382328007000c2d680e9217e546c3d7895724e62e4201ec0030b5a004400587d7003204447fd401180422f8a001c0210006002c5f1400380062f7401e8111227d000e0018bd517ba0084001803d04b2203c89b90bd2b1a1f943f186c30d9200444078c61193a326c8b58ef3247e043c6518c9f088241348fd84950446164a01ec0030042016c01b80118bd63fda001c02117ba014c4078259226e563489f80cb205624244828907122242f43f287e30d921b1c362958711ea222446b8225045203b4077800309b2136c20c84750c8601140248591094a29c446a8839007a21bc17f80110e11012646288cb09490116139827705a1004632184750832011443e803d29120b4413b83bb0022012425288d1117a247445880f9143a04e2024c5910a2624fc07c404591aa251425280f90b2100f6443887d05565224168402197ba203c35d803d00a609640748045226e563489f81b3120e42f41ef86c50c82222446b8bd5019603dc01084db01da000c23a804913560b42024c885055501163e085ad060e19c413081e909f6026410b403d8d762f741fa87c100920f7c074805d006a0184130803d04aa15dc02a403da73655bc4fa9439121200f402287e511de48fc0878ef308822744068805680931f04024805280bb1aec024846d097e10d40b392e31e65012635d8a4517ba03a402f804917c2017408887c91dc501263d281b50091017e35d80e907be2f740b7805d0b5a16c4288957b03d231e202ec5ed1fed013e00e857a8093034c70f4039803e040a016c5e124e203a200ec073091a059c0168049097e1244038846d037215dc2ba856f0856009c45b891d003a14e42f585370a4a037c02785ad0096068435d803900650076040801d091a00b40248f4109de01e4020923100be017405080e900ca030cabd810d09da025201cc04b101e428406080c71b962da4a938c38805b074401c840d0102070c02484bf091a11b40b389571722036401680e116024b8c0fe8319058606da039d52500c9013e7cb8fff1fe62aec19c90808093157c4ab403b825e35fa016c02d0a5200b400c806d0e72059c03984870a7e3f3c236803b085e22dc48088b1105a3cc474480491e36197438e8f2d026a15dc29b89bd1e5e013c22987f5040605742e6897b022d00ee016806d1e6600ec0b3407380ee109401680711a86030424485850af63b7c78d8075000a01cc0428e891e620124404803f0216046c424884d1272315c0118f030ee6156426781cd183a1f0c04f91f1184501de036816680eb006402640738a7e00b2024c02d00da059c0a68fcf0cee013478d865d1e6600ec18e402d805a01240b3402d9e6a02640428f310c82012c7448041084a3f3c039846d26161a040558063005a442c0d281d1039a36ac2908f2d25762a742ea8501047d01ce03980991d123cd450e88b7123a22c44168425082a021479886410096350c06080dd101219e43ba877103a2448c79986571dbe1ba413a807500460f340dd9451137a070c24386fd009e066c78d851508a60474019407381323a2479a8a1d116e247479983cd0f8e1862036c53b0093012414e8ffe809314f403b84e3009201cc5ae8f2f1d9601b40fb80eb0a4e3fba039c0731d120b2c767407380e6149c0e282cb1fe501ce03b84df097e3ccc79387c50d46149c79684af0b06239c46788ff0946172c051809280df01bc039411998461aec002410b8d92042a003c1810095001600380048097001c02540cd800e033205ec0070179045600382648227001c3c94111800e38ea084c007134d01fe003807e820f001c5a24105800e544a081c0070d3504060038bb6815f001c66340ad842a4c9c05780ac81fb1b4c08040fb8d623cfa067cd5b27361f94181402580d2255a005c73b004a033c2fa800b06a1033e01283a901d100962ba8025019e002e00f800a819f1cec3eb85350e7603ec50383cb292e1f5c5498a8b019e15e429c857b102a1a1c3d7832b118215940b290d301a642545ea40fb8e762a4ca4b87b3032d009639d93c5004a09ba061c4ef0122020c06140f98c9a514207bc8070255033e0e780ce81eb05bc87b4065800e0192062c623018902760b7809c81e315142d340eb8c9e29f2062c633018902a610780a881d3001c00540e5aab2257200dc01b1845038e0bb82b2810b001c042409383ee024a06fc0df1d99037606e8f3081bf0da475440dd84723c0a06dc7f9079a04fc09d40b3a1e202ca046c28901190006000936080d7000403540d9800205c206bc0010285034e000837681870a24061409f8002027a067c00101f1033600085428193000453540c585120c32052c001014902f600085c281670a2433a40ab8002113a054c0010e45029e14485508143000426b40998002041a04ac0010455024e0009404812300048b9408b80021bea041c0011ae502060008d9e80ff0004825407b80024d1203cc28910c501ce144881080db0004050406980020392032c00105e501860008aee80b7000457c405980022bc202bc00115ed01560008ac4805b) (ReplayFast.packedGroup 5 0x8e074840f0c4e1c741bf800b0ede01440788e61009200148178951109a2c9c60b809b007d007e005876f00a203a4861857f22da007c04c800924e6008401a82b70c6609840488316803f002c3b78aed017e001c722400d801a071c2bd400d85b6003415f804e801b08dc117802300a2008405c837b0fd61044074400b804e002c4ab800d014a01040148021006a006405680ab00da1e2c3c087a5009a007c177806300ce15b48854029836a1702006c957004e0034005401f80a203fc386400d81d201b400f809900121fbc939852f016a078400b400b804e002ca4b80e9297e0032005c0270016006a006c00d184500861a681a70005005e01a840f081a039c07e80028023098404c8009000600d4014853723a9002604c80330aee005c00880092af609842f685370116008420f8355144e274401e8b908043036c00140178ac600ca008c009006e55ea004c0330ade0194041809100d200cc0048045006a15dc206840f002100260198069004212fc236806d001200ac29b844c801300d4207840d00ca020c04883cd1722000c058803d05ba35a420f83a70b4e002400b403380ca00cc0f3957b0bda00e482a85d9211100e601080332af617b405481e704c200e4907806d01822e4401e86d1009a035c0258113182e478c60e405180fe2e42019c069006645ac0568039004201b482a84e124e2006c0158d288067014c22080210182012c0198b7300a22da440286bb172500ce02a83f500650156025824b161a2a62029c0ad004201b4060923f00920464611800501920fd41f88b9f0006478c4278ba304a2361458c40498092041c6ff404980ea00d2022c5290ba2138493b403d85b6019201bc537006b36ac1ab800280431ecc00090be802334ec3de81f316020b6c2d38137002d00361f8800381d2000c93885e3000600b452240038096014c0068b1f17ba00440058021258a24244778be100061af45ea803717ae2f649cf8441247e00d201bc01100162f845ee80030d7a2f54962890b126a212c05b926b01121254060846f02210086010800d00061af45ee92c51216212c58f807d17aa00dcab08bd6806f00dc7798bd2806f033422b8035818a025a010c0530022002c5f0800317ba0b3c2ac400d8022002c5f08bdd006a003401e8559006a2f74001800d007a03940778021034a1af435b81d7006d00f60638b5e806f01dc4ab400d8042000c35e800d0aee321a006c03500222f74a8c871d001a002c5f081111dc5003600885f10a22078c0b785db01aa546438e8bdd006a09640058be1011a15ac006925317b100d6010857700b10086008800b17c22f7401e8037006a)) (q (ReplayFast.packedGroup 4 0x181435d83f5017a004c005801507ea4704002800707be2dd200ac00500260fd41ef80308027004c00a83dd008d00560058005002a004c8e080c701ca03cc61c800707ba319200ac10107ba02ba009c00516e5002e005856f07ea313c00f8011800a02ec012400b8ade2db4002c957000a005c001806500120264130800b00222e4416d82dd01620ae407386ad01f50016032800508da002404c806d03ee0c64a5f8013003204140848355006a42c4939839b17360c3c01d83168027004c5c88065000a0074004809904c2014416d8e7b00f617b410b95510a3601ba009c065000a00740048007013201b4009801500862e4415c862b0ac611ac0c44017881e0042006c00500c9002e074881b1722255c0588009010e038a003c051296d0016005876f02062e44006801700420dfc003800500161dbc07490c304d2046460e8115003651042d680f4800f00841bf8017001a0b6c00580e904ce001c04e806d001243ec6ff92730c4a18ac35a4007817e1dbc0034021802e014407481dd01d2005c16d80210d260e9c0e4808f036e000a010c0e9002e0b6c1338aed013a002401082b70069007e1f78002802f255c03680b105b6003400f806b01820b74005876f00a203a4207840d0012005c01782b909fa1d343f880230736438479f802d0afd) (q (ReplayFast.packedGroup 1 0x2007c00b0e8614ec29b80191036001402890bf014e02cc3d8845912ae003c03440018fae1f4446080010a6a4d341f782b08017012c009800b000a) (ReplayFast.packedGroup 0 0x74800d000200244ab400180160044007800b103600140018065000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30076 : (runProg 6 (evenMask 217) (s30076,get4 s30076 0) p30076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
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
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h30 h40 h82 h84 h86 h88 h94 h104 h106 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3264,(R Z7838 u118 118),(R u1 Z3 1)⟩,⟨Z689,(R (R Z4220 u20 20) u84 84),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5257 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6841 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z164 u20 20),Z3500,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u22 Z881 22),Z4568,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1847,Z5533,Z1847,Z1847⟩,⟨Z2664,(R Z7038 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u79 Z331 79),Z3746,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1259,Z4850,Z1259,Z1259⟩,⟨Z2016,Z5837,Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z7229 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,Z3980,Z512,Z512⟩,⟨Z1395,Z5110,Z1395,Z1395⟩,⟨Z2295,(R (R Z6575 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u108 Z3100 108),(R (R Z7617 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u127 Z3297 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z728 15),(R (R Z4252 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5275 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3585,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z967 u84 84),Z4640,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,Z5577,Z1894,Z1894⟩,⟨(R u49 Z2701 49),Z7098,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3794,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1292,(R (R Z4924 u20 20) u84 84),Z1292,Z1292⟩,⟨(R u106 Z2116 106),(R (R Z6075 u40 40) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2976,(R Z7262 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z557 79),Z4052,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1426,Z5152,Z1426,Z1426⟩,⟨Z2341,Z6706,Z2341,Z2341⟩,⟨(R u63 Z3125 63),(R Z7687 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3355,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z752 79),Z4384,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R (R Z5302 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z6914 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z247,Z3647,Z247,Z247⟩,⟨(R u22 Z1083 22),Z4732,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1929,Z5671,Z1929,Z1929⟩,⟨Z2774,Z7142,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1308,Z4976,Z1308,Z1308⟩,⟨(R u106 Z2179 106),(R Z6198 u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3007 106),(R Z7291 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u108 Z601 108),Z4116,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1492,(R (R Z5213 u20 20) u84 84),Z1492,Z1492⟩,⟨Z2368,Z6744,Z2368,Z2368⟩,⟨Z3177,Z7765,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z787 79),Z4472,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1810,Z5430,Z1810,Z1810⟩,⟨(R u49 Z2610 49),Z6998,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z295,Z3686,Z295,Z295⟩,⟨Z1168,(R (R Z4774 u20 20) u84 84),Z1168,Z1168⟩,⟨Z1959,Z5758,Z1959,Z1959⟩,⟨(R u127 Z2850 127),(R (R Z7186 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z486,Z3881,Z486,Z486⟩,⟨Z1366,(R (R Z5061 u20 20) u84 84),Z1366,Z1366⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6346,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3051 127),(R Z7459 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4184,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u30 Z1510 30),(R (R Z5233 u20 20) u84 84),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u106 Z2386 106),Z6785,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3237 63),(R Z7794 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3269 63),(R Z7849 u118 118),(R u1 Z7 1)⟩,⟨Z702,(R (R Z4234 u20 20) u84 84),Z702,Z702⟩,⟨Z1606,(R (R Z5262 u20 20) u84 84),Z1606,Z1606⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6849 u40 40) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩⟩,⟨⟨Z172,Z3528,Z172,Z172⟩,⟨Z934,Z4584,Z934,Z934⟩,⟨Z1854,Z5546,Z1854,Z1854⟩,⟨Z2678,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z341 79),Z3760,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1265,Z4867,Z1265,Z1265⟩,⟨(R Z2028 u104 104),Z5871,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2935,(R Z7237 u82 82),Z2935,Z2935⟩⟩,⟨⟨(R u15 Z524 15),Z4000,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1401,Z5128,Z1401,Z1401⟩,⟨Z2314,(R (R Z6631 u40 40) u104 104),Z2314,Z2314⟩,⟨(R u108 Z3107 108),(R (R Z7645 u40 40) u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3316,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z735 15),Z4328,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1725,(R (R Z5280 u20 20) u84 84),Z1725,Z1725⟩,⟨(R u113 Z2529 113),Z6878,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3617,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u22 Z1027 22),Z4684,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1900,Z5587,Z1900,Z1900⟩,⟨(R u113 Z2739 113),(R (R Z7111 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3810,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1296,(R (R Z4928 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6094 u118 118),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z2989 u42 42),(R Z7268 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z576,Z4072,Z576,Z576⟩,⟨Z1433,Z5160,Z1433,Z1433⟩,⟨Z2345,Z6719,Z2345,Z2345⟩,⟨(R u63 Z3138 63),(R Z7739 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z759 15),Z4408,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1782,(R (R Z5306 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2547 49),Z6937,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z262,Z3654,Z262,Z262⟩,⟨(R u30 (R u22 Z1093 22) 30),Z4747,(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨Z1933,Z5707,Z1933,Z1933⟩,⟨(R u63 Z2814 63),(R (R Z7152 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1324,Z5008,Z1324,Z1324⟩,⟨(R u106 Z2187 106),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3011 106),Z7354,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u108 Z607 108),Z4132,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1496 u94 94),(R (R Z5220 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2372,(R Z6749 u82 82),Z2372,Z2372⟩,⟨(R u30 Z3196 30),Z7772,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z791 79),Z4512,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1815,Z5470,Z1815,Z1815⟩,⟨(R u113 Z2624 113),(R Z7007 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3703,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u88 Z1217 88),(R (R Z4783 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5779,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2860,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u106 Z492 106),Z3894,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1371,(R (R Z5065 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u108 Z2276 108),Z6446,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3062 127),(R (R Z7473 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4197 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u30 (R u22 Z1514 22) 30),(R (R Z5238 u20 20) u84 84),(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨Z2390,Z6792,Z2390,Z2390⟩,⟨(R u127 Z3248 127),(R (R Z7802 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3273 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z715,(R (R Z4240 u20 20) u84 84),Z715,Z715⟩,⟨(R Z1655 u94 94),(R (R Z5266 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u108 Z2492 108),(R (R Z6856 u40 40) u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨Z180,Z3553,Z180,Z180⟩,⟨(R Z940 u20 20),Z4604,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 Z1864 108),Z5551,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2690,(R (R Z7061 u40 40) u104 104),Z2690,Z2690⟩⟩,⟨⟨Z349,Z3764,Z349,Z349⟩,⟨Z1283,Z4900,Z1283,Z1283⟩,⟨Z2096,Z5959,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R Z7253 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4016,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1410,Z5137,Z1410,Z1410⟩,⟨Z2318,(R (R (R Z6646 u40 40) u104 104) u118 118),Z2318,Z2318⟩,⟨Z3112,(R (R Z7667 u40 40) u104 104),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z743 79),Z4348,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1736 u42 42),(R (R Z5284 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2533 113),(R Z6883 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3632,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1065,Z4700,Z1065,Z1065⟩,⟨Z1907,Z5650,Z1907,Z1907⟩,⟨(R Z2750 u118 118),Z7131,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3826,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1300 30),(R (R Z4934 u20 20) u84 84),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u106 Z2171 106),Z6118,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2994 106),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z588 u44 44),Z4086,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1442 u84 84),Z5183,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2351,Z6728,Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3410,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u15 Z763 15),Z4432,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1788,(R (R Z5310 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u49 Z2551 49),Z6972,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z275,Z3666,Z275,Z275⟩,⟨(R (R u22 Z1099 22) u24 24),Z4756,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z1943,Z5721,Z1943,Z1943⟩,⟨(R u63 Z2826 63),(R (R Z7157 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z470,Z3863,Z470,Z470⟩,⟨(R Z1337 u94 94),Z5026,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2210 u44 44),(R Z6230 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3023 63),(R (R Z7382 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4148,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u30 (R u22 Z1502 22) 30),(R (R Z5224 u20 20) u84 84),(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨Z2377,(R Z6755 u82 82),Z2377,Z2377⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7778 u40 40) u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z141,Z141⟩,⟨Z810,Z4532,Z810,Z810⟩,⟨Z1822,Z5517,Z1822,Z1822⟩,⟨(R u113 Z2635 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3721,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4816,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1989,Z5785,Z1989,Z1989⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7217 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z499,Z3922,Z499,Z499⟩,⟨Z1381,(R (R Z5071 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6470,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3073,Z7574,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4204 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u30 (R u22 Z1518 22) 30),(R (R Z5245 u20 20) u84 84),(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨Z2394,Z6820,Z2394,Z2394⟩,⟨(R u127 Z3253 127),(R (R Z7820 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3293 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z721 u94 94),(R (R Z4246 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5271 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2511 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z189,Z3572,Z189,Z189⟩,⟨Z962,Z4620,Z962,Z962⟩,⟨Z1874,Z5556,Z1874,Z1874⟩,⟨(R Z2697 u84 84),Z7074,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z375 u40 40),Z3771,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1288,Z4911,Z1288,Z1288⟩,⟨(R Z2107 u42 42),Z6006,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2958 113),(R Z7257 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4036,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1418 u20 20),Z5146,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2330,(R (R Z6651 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u108 Z3116 108),(R (R Z7672 u40 40) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3326,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z748 79),Z4368,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1752 106),(R (R Z5291 u20 20) u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2537 113),(R Z6904 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3639,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),Z4716,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1920,Z5661,Z1920,Z1920⟩,⟨Z2767,Z7137,Z2767,Z2767⟩⟩,⟨⟨Z429,Z3831,Z429,Z429⟩,⟨Z1304,Z4953,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6154,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3002,(R Z7287 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z594,Z4100,Z594,Z594⟩,⟨(R Z1446 u84 84),Z5192,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2358,Z6738,Z2358,Z2358⟩,⟨(R u127 Z3164 127),Z7755,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3418,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u15 Z767 15),Z4452,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1797,Z5419,Z1797,Z1797⟩,⟨Z2594,Z6992,Z2594,Z2594⟩⟩,⟨⟨Z286,Z3680,Z286,Z286⟩,⟨(R u88 Z1156 88),Z4764,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1948 u40 40),Z5746,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2841 127),Z7171,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z482 u42 42),Z3874,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1341,Z5054,Z1341,Z1341⟩,⟨(R u108 Z2223 108),Z6310,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3037 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4168,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u30 Z1506 30),(R (R Z5229 u20 20) u84 84),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u106 Z2381 106),(R Z6761 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R (R Z3229 u94 94) u118 118),Z7784,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z152,Z3493,Z152,Z152⟩,⟨(R u49 (R u1 Z831 1) 49),Z4548,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5527,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2652,(R (R Z7021 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u15 Z317 15),Z3739,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1235,Z4825,Z1235,Z1235⟩,⟨(R Z1999 u40 40),Z5810,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7224 u82 82),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u106 Z503 106),Z3950,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1390,Z5102,Z1390,Z1390⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z6543 u40 40) u104 104),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3094 u44 44),Z7596,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u30 Z677 30),(R (R Z4212 u20 20) u84 84),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5249 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6826,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7829 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3265 63),Z7839,(R u1 Z4 1)⟩,⟨(R u30 Z690 30),(R (R Z4222 u20 20) u84 84),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5258 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6844,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R Z165 u20 20),Z3505,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u22 Z882 22),Z4572,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1848,Z5538,Z1848,Z1848⟩,⟨(R Z2669 u20 20),(R Z7043 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u79 Z334 79),Z3756,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1260,Z4855,Z1260,Z1260⟩,⟨(R Z2024 u104 104),Z5865,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2926 49),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z3982 u20 20) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1397,Z5111,Z1397,Z1397⟩,⟨Z2300,(R (R Z6603 u40 40) u104 104),Z2300,Z2300⟩,⟨Z3101,Z7629,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3298 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z731 15),Z4316,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5276 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),Z6870,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨Z969,Z4644,Z969,Z969⟩,⟨Z1896,Z5580,Z1896,Z1896⟩,⟨(R u49 Z2706 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3797,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u30 Z1293 30),(R (R Z4925 u20 20) u84 84),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2135,Z6078,Z2135,Z2135⟩,⟨Z2978,(R (R Z7263 u82 82) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z562,(R (R Z4056 u20 20) u84 84),Z562,Z562⟩,⟨Z1427,Z5153,Z1427,Z1427⟩,⟨Z2342,(R Z6710 u118 118),Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z7733,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z754 79),Z4388,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1770,(R (R Z5303 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R (R Z6915 u82 82) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z251,Z3649,Z251,Z251⟩,⟨(R u30 (R u22 Z1084 22) 30),(R (R Z4734 u20 20) u84 84),(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨Z1930,Z5679,Z1930,Z1930⟩,⟨Z2806,Z7144,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),Z3848,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1312,Z4978,Z1312,Z1312⟩,⟨(R u106 Z2180 106),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3008 106),(R (R Z7292 u82 82) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z603,Z4120,Z603,Z603⟩,⟨Z1493,(R (R Z5214 u20 20) u84 84),Z1493,Z1493⟩,⟨(R Z2369 u42 42),Z6745,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u30 Z3186 30),(R Z7766 u118 118),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3436,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z788 79),Z4476,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1812,Z5441,Z1812,Z1812⟩,⟨(R u113 Z2621 113),(R Z6999 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3697,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1171,(R (R Z4780 u20 20) u84 84),Z1171,Z1171⟩,⟨Z1968,Z5760,Z1968,Z1968⟩,⟨(R u127 Z2852 127),(R Z7189 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z488,Z3883,Z488,Z488⟩,⟨Z1367,(R (R Z5062 u20 20) u84 84),Z1367,Z1367⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6410,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3056 127),(R Z7466 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4188,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u30 (R u22 Z1511 22) 30),(R (R Z5234 u20 20) u84 84),(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u106 Z2387 106),(R (R Z6786 u40 40) u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3238 63),(R (R Z7799 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3270 63),(R Z7852 u118 118),(R u1 Z9 1)⟩,⟨Z706,(R (R Z4236 u20 20) u84 84),Z706,Z706⟩,⟨(R Z1631 u24 24),(R (R Z5263 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2477 u44 44),Z6850,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨Z174,Z3536,Z174,Z174⟩,⟨Z935,Z4588,Z935,Z935⟩,⟨(R u108 Z1858 108),Z5547,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2679,(R Z7049 u82 82),Z2679,Z2679⟩⟩,⟨⟨(R u79 Z343 79),Z3761,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1267,Z4873,Z1267,Z1267⟩,⟨Z2029,Z5872,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z7248 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z525 15),Z4004,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1404,Z5129,Z1404,Z1404⟩,⟨Z2315,(R (R Z6639 u40 40) u104 104),Z2315,Z2315⟩,⟨(R u108 Z3109 108),(R Z7650 u118 118),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z736 15),Z4332,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1733 u42 42),(R (R Z5281 u20 20) u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2530 113),(R Z6879 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3618,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1049,Z4688,Z1049,Z1049⟩,⟨Z1901,Z5594,Z1901,Z1901⟩,⟨(R u113 Z2743 113),Z7114,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3811,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1297,(R (R Z4929 u20 20) u84 84),Z1297,Z1297⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6098,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z2990 u42 42),(R (R Z7270 u82 82) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z579,Z4076,Z579,Z579⟩,⟨Z1436,Z5161,Z1436,Z1436⟩,⟨Z2347,Z6721,Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z760 15),Z4412,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1783,(R (R Z5307 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2548 49),(R (R Z6939 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3661,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u30 (R u22 Z1094 22) 30),Z4749,(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z1934,Z5714,Z1934,Z1934⟩,⟨(R u63 Z2815 63),(R (R Z7154 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,⟨Z1330,Z5011,Z1330,Z1330⟩,⟨Z2189,(R Z6210 u82 82),Z2189,Z2189⟩,⟨Z3013,(R (R Z7363 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨Z608,Z4136,Z608,Z608⟩,⟨(R Z1497 u94 94),(R (R Z5221 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2373 u42 42),(R Z6751 u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u30 Z3197 30),Z7773,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z792 79),Z4518,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,Z5509,Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z300,Z3704,Z300,Z300⟩,⟨(R u88 Z1218 88),Z4799,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5780,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2880 u40 40),(R Z7198 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u106 Z495 106),Z3898,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1375,(R (R Z5068 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 Z2277 108),Z6454,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3063 127),Z7475,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4198 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u30 (R u22 Z1515 22) 30),(R (R Z5241 u20 20) u84 84),(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u106 Z2391 106),(R Z6816 u118 118),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3249 127),(R Z7813 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3274 63),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u94 94),(R (R Z4242 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1659,(R (R Z5267 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u108 Z2493 108),Z6859,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨Z182,Z3560,Z182,Z182⟩,⟨(R Z941 u20 20),Z4608,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1867 u104 104),Z5553,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2694,Z7064,Z2694,Z2694⟩⟩,⟨⟨Z353,Z3765,Z353,Z353⟩,⟨Z1285,Z4903,Z1285,Z1285⟩,⟨Z2102,Z5990,Z2102,Z2102⟩,⟨(R u113 Z2953 113),(R Z7254 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z543 79),Z4020,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1413,Z5138,Z1413,Z1413⟩,⟨Z2319,(R (R (R Z6647 u40 40) u104 104) u118 118),Z2319,Z2319⟩,⟨(R u108 Z3113 108),(R (R Z7669 u40 40) u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z744 79),Z4356,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1737 u42 42),(R (R Z5288 u20 20) u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2534 113),(R Z6884 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3633,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),Z4704,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1911,Z5653,Z1911,Z1911⟩,⟨Z2755,Z7133,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z414 1),Z3828,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1301 30),(R (R Z4935 u20 20) u84 84),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u106 Z2172 106),Z6130,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2997 106),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z589 u44 44),Z4088,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1443,Z5186,Z1443,Z1443⟩,⟨Z2352,(R Z6729 u118 118),Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3412,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u15 Z764 15),Z4436,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1789,(R (R Z5311 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2569 113),Z6973,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z277,Z3668,Z277,Z277⟩,⟨Z1129,Z4757,Z1129,Z1129⟩,⟨Z1944,Z5723,Z1944,Z1944⟩,⟨(R u127 Z2834 127),Z7167,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z471,Z3864,Z471,Z471⟩,⟨(R Z1338 u82 82),Z5027,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2212 u44 44),(R (R Z6266 u40 40) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),Z7422,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z612,Z4152,Z612,Z612⟩,⟨(R u30 Z1503 30),(R (R Z5225 u20 20) u84 84),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2378,(R Z6756 u82 82),Z2378,Z2378⟩,⟨(R Z3226 u94 94),(R (R Z7779 u40 40) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨Z146,Z3467,Z146,Z146⟩,⟨(R u49 (R u1 Z821 1) 49),Z4536,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,Z5518,Z1828,Z1828⟩,⟨(R u113 Z2636 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3722,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4817,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1990,Z5786,Z1990,Z1990⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7218 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z500 106),Z3934,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1382,(R (R Z5072 u20 20) u84 84),Z1382,Z1382⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6478,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3080,Z7577,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4206 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u30 Z1519 30),(R (R Z5246 u20 20) u84 84),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2398,(R (R Z6822 u40 40) u104 104),Z2398,Z2398⟩,⟨(R u127 Z3254 127),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3294 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z722 u94 94),(R (R Z4247 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5272 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R (R Z6865 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3575,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),Z4628,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1879,Z5558,Z1879,Z1879⟩,⟨(R Z2698 u84 84),(R (R Z7075 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3773,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1289 30),Z4917,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R Z2108 u42 42),Z6026,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2961,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z551 79),Z4040,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1421,Z5147,Z1421,Z1421⟩,⟨Z2338,Z6658,Z2338,Z2338⟩,⟨(R u108 Z3117 108),Z7682,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z749 79),Z4372,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1755 106),(R (R Z5299 u20 20) u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2540 113),(R Z6908 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3641,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1075,Z4720,Z1075,Z1075⟩,⟨Z1922,Z5662,Z1922,Z1922⟩,⟨(R u22 Z2768 22),(R (R Z7138 u40 40) u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1305 30),Z4964,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6162 u118 118),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u106 Z3003 106),(R (R Z7288 u82 82) u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u108 Z595 108),Z4104,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u30 Z1452 30),(R (R Z5208 u20 20) u84 84),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2362,Z6739,Z2362,Z2362⟩,⟨(R u127 Z3165 127),(R Z7757 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3420,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u15 Z768 15),Z4456,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1798,Z5420,Z1798,Z1798⟩,⟨(R u49 Z2595 49),Z6993,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z288,Z3682,Z288,Z288⟩,⟨(R u88 Z1158 88),Z4767,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1950 u40 40),Z5749,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2846 127),(R Z7173 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z483 u42 42),Z3875,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1343,Z5055,Z1343,Z1343⟩,⟨(R u108 Z2224 108),(R (R Z6322 u40 40) u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3045 127),(R Z7451 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4172,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u30 Z1507 30),(R (R Z5230 u20 20) u84 84),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2383,(R (R Z6762 u82 82) u118 118),Z2383,Z2383⟩,⟨(R u63 Z3232 63),(R Z7785 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z154,Z3495,Z154,Z154⟩,⟨(R u113 (R u65 Z853 65) 113),Z4552,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5528,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2655,(R Z7032 u118 118),Z2655,Z2655⟩⟩,⟨⟨(R u15 Z318 15),Z3741,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1247,Z4836,Z1247,Z1247⟩,⟨(R Z2001 u40 40),Z5813,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,(R (R Z7225 u82 82) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u106 Z504 106),Z3954,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1392,Z5104,Z1392,Z1392⟩,⟨(R u108 Z2285 108),Z6546,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3095 u44 44),Z7604,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u30 Z683 30),(R (R Z4214 u20 20) u84 84),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5254 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6827 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3266 63),(R Z7840 u118 118),(R u1 Z5 1)⟩,⟨(R u30 Z691 30),(R (R Z4224 u20 20) u84 84),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5259 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2454,(R Z6846 u118 118),Z2454,Z2454⟩⟩,⟨⟨(R Z166 u20 20),Z3517,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z888 u20 20),Z4576,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 Z1852 108),Z5541,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2670 u20 20),(R Z7044 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u79 Z335 79),Z3758,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1262,Z4858,Z1262,Z1262⟩,⟨(R Z2025 u104 104),Z5868,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2929 49),(R Z7234 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z3984 u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1398,Z5114,Z1398,Z1398⟩,⟨Z2312,Z6626,Z2312,Z2312⟩,⟨(R u108 Z3105 108),Z7631,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3299 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z732 15),Z4320,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R (R Z5277 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2527 113),Z6871,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3614,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1023,Z4648,Z1023,Z1023⟩,⟨Z1897,Z5583,Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z7104,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3799,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u30 Z1294 30),(R (R Z4926 u20 20) u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6086,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z2986 u42 42),(R Z7264 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z565,Z4064,Z565,Z565⟩,⟨Z1430,Z5154,Z1430,Z1430⟩,⟨Z2343,(R Z6714 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R (R Z7734 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z757 79),Z4392,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1773,(R (R Z5304 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u49 Z2545 49),(R Z6916 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3651,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u30 (R u22 Z1085 22) 30),Z4737,(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨Z1931,Z5704,Z1931,Z1931⟩,⟨(R u63 Z2808 63),(R (R Z7145 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3849,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,Z4988,Z1317,Z1317⟩,⟨(R u106 Z2181 106),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3009,(R (R Z7300 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4122 u20 20) u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1494 u94 94),(R (R Z5218 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2370 u42 42),(R Z6746 u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3194,(R (R Z7769 u40 40) u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z789 79),Z4484,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1813,Z5453,Z1813,Z1813⟩,⟨(R u113 Z2622 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3699,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1181,(R (R Z4781 u20 20) u84 84),Z1181,Z1181⟩,⟨(R (R Z1971 u104 104) u118 118),Z5765,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2855,(R Z7193 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u106 Z489 106),Z3885,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1369,(R (R Z5063 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6426,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3057 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4194 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u30 Z1512 30),(R (R Z5236 u20 20) u84 84),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2388,Z6789,Z2388,Z2388⟩,⟨(R u63 Z3241 63),(R (R Z7800 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3271 63),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z708,(R (R Z4238 u20 20) u84 84),Z708,Z708⟩,⟨(R u88 Z1649 88),(R (R Z5264 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2478 u40 40),Z6852,(R Z2478 u40 40),(R Z2478 u40 40)⟩⟩,⟨⟨Z176,Z3542,Z176,Z176⟩,⟨(R Z938 u20 20),Z4592,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1859 108),Z5548,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2684,(R Z7050 u82 82),Z2684,Z2684⟩⟩,⟨⟨(R u79 Z344 79),Z3762,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1268,Z4894,Z1268,Z1268⟩,⟨Z2083,Z5915,Z2083,Z2083⟩,⟨(R u113 Z2943 113),(R Z7249 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4008,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1406,Z5134,Z1406,Z1406⟩,⟨Z2316,(R (R Z6643 u40 40) u104 104),Z2316,Z2316⟩,⟨Z3110,(R (R Z7653 u40 40) u104 104),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z741 15),Z4336,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1734 u42 42),(R (R Z5282 u20 20) u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2531 113),Z6880,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,Z4692,Z1063,Z1063⟩,⟨Z1905,Z5599,Z1905,Z1905⟩,⟨(R u113 Z2744 113),Z7128,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3813,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1298,(R (R Z4932 u20 20) u84 84),Z1298,Z1298⟩,⟨(R u106 Z2167 106),Z6107,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2991 u42 42),(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z582,Z4080,Z582,Z582⟩,⟨Z1439,Z5163,Z1439,Z1439⟩,⟨Z2348,Z6722,Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z7744,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3397,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z761 15),Z4420,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1786,(R (R Z5308 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u49 Z2549 49),Z6942,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3663,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1095 22),(R (R Z4751 u20 20) u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1941,Z5716,Z1941,Z1941⟩,⟨(R u63 Z2820 63),(R (R Z7155 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨(R (R Z1335 u82 82) u94 94),Z5018,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2203,(R Z6218 u82 82),Z2203,Z2203⟩,⟨Z3018,(R Z7368 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z609 108),Z4140,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1499,(R (R Z5222 u20 20) u84 84),Z1499,Z1499⟩,⟨(R Z2374 u42 42),(R Z6752 u82 82),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3198,Z7775,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z793 79),Z4520,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨(R u113 Z2633 113),Z7012,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3716,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 Z1228 88),Z4813,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1975 u118 118),Z5782,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7201 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z497,Z3902,Z497,Z497⟩,⟨Z1376,(R (R Z5069 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u108 Z2278 108),(R (R Z6466 u40 40) u104 104),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3068,(R Z7484 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4199 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u30 Z1516 30),(R (R Z5243 u20 20) u84 84),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u106 Z2392 106),Z6817,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3250 127),(R Z7815 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3291 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z719,(R (R Z4244 u20 20) u84 84),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5268 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2504 u104 104),Z6860,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z185,Z3561,Z185,Z185⟩,⟨Z960,Z4612,Z960,Z960⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R Z2695 u84 84),Z7069,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z354,Z3767,Z354,Z354⟩,⟨Z1286,(R (R Z4904 u20 20) u84 84),Z1286,Z1286⟩,⟨(R Z2104 u42 42),(R (R Z6002 u40 40) u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2955 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4028,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1415 u20 20),Z5139,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2326,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2326,Z2326⟩,⟨(R u108 Z3114 108),(R (R Z7670 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z745 79),Z4360,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u106 Z1749 106),(R (R Z5289 u20 20) u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2535 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3635,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),Z4708,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1918,Z5654,Z1918,Z1918⟩,⟨Z2761,Z7134,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z415 1),Z3829,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1302,(R (R Z4936 u20 20) u84 84),Z1302,Z1302⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z6142 u40 40) u104 104),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2998,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z590 u44 44),Z4092,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1444 u84 84),Z5189,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2356,(R Z6731 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3162 127),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3413,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z765 15),Z4440,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1791,(R (R Z5312 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2570 113),(R (R Z6975 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z282,Z3670,Z282,Z282⟩,⟨Z1148,Z4758,Z1148,Z1148⟩,⟨(R Z1945 u40 40),Z5724,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2837 127),(R Z7168 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,⟨(R (R Z1339 u82 82) u94 94),Z5028,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2214 u44 44),(R (R Z6267 u40 40) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R (R Z7427 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,⟨(R u30 Z1504 30),(R (R Z5226 u20 20) u84 84),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u106 Z2379 106),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R (R Z7780 u40 40) u104 104) u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z148,Z3488,Z148,Z148⟩,⟨(R u49 (R u1 Z827 1) 49),Z4540,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,Z5520,Z1834,Z1834⟩,⟨Z2645,(R (R Z7019 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z314 15),Z3733,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4818,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1996,Z5787,Z1996,Z1996⟩,⟨(R u88 Z2892 88),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z501 106),Z3938,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1388,Z5090,Z1388,Z1388⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6537,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3086,Z7589,Z3086,Z3086⟩⟩,⟨⟨Z669,(R (R Z4208 u20 20) u84 84),Z669,Z669⟩,⟨(R u30 (R u22 Z1520 22) 30),(R (R Z5247 u20 20) u84 84),(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6823,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7827 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3295 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z723 u94 94),(R (R Z4248 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5273 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),(R (R Z6866 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3578,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z965 u84 84),Z4632,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1880,Z5565,Z1880,Z1880⟩,⟨(R Z2699 u84 84),Z7078,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3774,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1290,(R (R Z4922 u20 20) u84 84),Z1290,Z1290⟩,⟨(R u106 Z2110 106),Z6062,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2965,(R Z7259 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z555 79),Z4044,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1423,Z5148,Z1423,Z1423⟩,⟨Z2339,Z6670,Z2339,Z2339⟩,⟨Z3119,(R Z7683 u118 118),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z750 79),Z4376,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1756 106),(R (R Z5300 u20 20) u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2541,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z239 65),Z3642,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 (R u22 Z1081 22) 30),Z4724,(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨Z1923,Z5663,Z1923,Z1923⟩,⟨(R u22 Z2769 22),Z7139,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3837,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1306 30),Z4970,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6166,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3004,(R Z7289 u82 82),Z3004,Z3004⟩⟩,⟨⟨Z599,Z4108,Z599,Z599⟩,⟨Z1490,(R (R Z5211 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2363,Z6740,Z2363,Z2363⟩,⟨(R u127 Z3166 127),Z7763,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z785 79),Z4460,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1808,Z5421,Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z291,Z3683,Z291,Z291⟩,⟨(R u88 Z1159 88),(R (R Z4770 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1955,Z5752,Z1955,Z1955⟩,⟨(R u127 Z2847 127),(R Z7179 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3878,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1355,(R (R Z5058 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u108 Z2225 108),Z6334,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3049 127),(R (R Z7454 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4176,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u30 (R u22 Z1508 22) 30),(R (R Z5231 u20 20) u84 84),(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨Z2384,(R Z6763 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3233 63),Z7791,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z159,Z3496,Z159,Z159⟩,⟨(R u113 (R u65 Z856 65) 113),Z4556,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5531,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2658,(R Z7034 u118 118),Z2658,Z2658⟩⟩,⟨⟨(R u15 Z320 15),Z3742,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1248,Z4838,Z1248,Z1248⟩,⟨(R Z2002 u40 40),Z5814,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2917 49),(R Z7226 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3970,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1393,Z5105,Z1393,Z1393⟩,⟨(R u108 Z2287 108),(R Z6562 u118 118),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3096 u44 44),(R (R Z7614 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z4216 u20 20) u84 84),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5255 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6828,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7831 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3267 63),(R Z7842 u118 118),(R u1 Z6 1)⟩,⟨Z693,(R (R Z4232 u20 20) u84 84),Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5260 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6848,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩⟩,⟨⟨(R Z167 u20 20),Z3525,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z917,Z4580,Z917,Z917⟩,⟨(R u108 Z1853 108),Z5542,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2671 u20 20),(R Z7045 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1264,Z4865,Z1264,Z1264⟩,⟨(R Z2027 u104 104),Z5870,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7236 u82 82) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3996,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1400,Z5127,Z1400,Z1400⟩,⟨Z2313,(R (R Z6630 u40 40) u104 104),Z2313,Z2313⟩,⟨Z3106,Z7644,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3300 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z733 15),Z4324,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1724,(R (R Z5279 u20 20) u84 84),Z1724,Z1724⟩,⟨(R u113 Z2528 113),(R Z6872 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3616,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u22 Z1025 22),Z4676,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1899,Z5585,Z1899,Z1899⟩,⟨(R u113 Z2738 113),(R Z7105 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3800,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u30 Z1295 30),(R (R Z4927 u20 20) u84 84),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6090,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z2988 u42 42),(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z567,Z4068,Z567,Z567⟩,⟨Z1432,Z5156,Z1432,Z1432⟩,⟨Z2344,Z6716,Z2344,Z2344⟩,⟨(R u63 Z3136 63),Z7735,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3380,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z758,Z4404,Z758,Z758⟩,⟨Z1774,(R (R Z5305 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u49 Z2546 49),Z6923,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3652,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1086 22),Z4738,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1932,Z5706,Z1932,Z1932⟩,⟨(R u63 Z2811 63),(R Z7150 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1318,Z5003,Z1318,Z1318⟩,⟨(R u106 Z2182 106),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3010 106),(R Z7305 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4124 u20 20) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1495 u94 94),(R (R Z5219 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2371 u42 42),Z6747,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u30 Z3195 30),Z7770,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u79 Z790 79),Z4496,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1814,Z5463,Z1814,Z1814⟩,⟨(R u113 Z2623 113),Z7006,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3701,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u88 Z1216 88),(R (R Z4782 u20 20) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z1972 u104 104),Z5776,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2859,(R Z7194 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z491,Z3886,Z491,Z491⟩,⟨Z1370,(R (R Z5064 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6434,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4196 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u30 Z1513 30),(R (R Z5237 u20 20) u84 84),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2389,(R Z6791 u118 118),Z2389,Z2389⟩,⟨(R u63 Z3247 63),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3272 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z712,(R (R Z4239 u20 20) u84 84),Z712,Z712⟩,⟨(R u88 Z1650 88),(R (R Z5265 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6854 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩⟩,⟨⟨Z178,Z3543,Z178,Z178⟩,⟨(R Z939 u20 20),Z4600,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1860,Z5550,Z1860,Z1860⟩,⟨Z2685,(R (R Z7051 u82 82) u118 118),Z2685,Z2685⟩⟩,⟨⟨(R u79 Z346 79),Z3763,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1282,Z4897,Z1282,Z1282⟩,⟨Z2095,Z5951,Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4012,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1407,Z5136,Z1407,Z1407⟩,⟨Z2317,(R (R (R Z6645 u40 40) u104 104) u118 118),Z2317,Z2317⟩,⟨(R u108 Z3111 108),(R (R Z7660 u40 40) u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨(R u79 Z742 79),Z4340,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1735,(R (R Z5283 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2532 113),(R Z6881 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3620,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,Z4696,Z1064,Z1064⟩,⟨Z1906,Z5614,Z1906,Z1906⟩,⟨(R u113 Z2745 113),(R (R Z7130 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,Z3823,Z406,Z406⟩,⟨(R u30 Z1299 30),(R (R Z4933 u20 20) u84 84),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u106 Z2170 106),Z6110,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2992,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z587 u44 44),Z4084,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1441 u84 84),Z5164,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2350,(R (R Z6724 u40 40) u104 104),Z2350,Z2350⟩,⟨(R u127 Z3152 127),(R Z7746 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z88,Z3399,Z88,Z88⟩,⟨(R u15 Z762 15),Z4428,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1787,(R (R Z5309 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u49 Z2550 49),Z6970,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z269,Z3665,Z269,Z269⟩,⟨(R u30 (R u22 Z1096 22) 30),Z4754,(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨Z1942,Z5717,Z1942,Z1942⟩,⟨(R u63 Z2821 63),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z460,Z3862,Z460,Z460⟩,⟨(R (R Z1336 u82 82) u94 94),Z5024,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2204,(R (R Z6226 u82 82) u118 118),Z2204,Z2204⟩,⟨(R u63 Z3019 63),(R (R (R Z7381 u40 40) u104 104) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4144,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1501 30),(R (R Z5223 u20 20) u84 84),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u106 Z2375 106),(R Z6754 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3224 u118 118),(R (R Z7776 u40 40) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z139,Z3464,Z139,Z139⟩,⟨(R u79 Z794 79),Z4524,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1821,Z5512,Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R Z7014 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3719,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4814,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5783,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7215 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z498 106),Z3918,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1377,(R (R Z5070 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z6467 u40 40) u104 104),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3071,(R (R Z7571 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4200 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u30 (R u22 Z1517 22) 30),(R (R Z5244 u20 20) u84 84),(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u106 Z2393 106),Z6819,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3252 127),(R (R Z7819 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3292 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u94 94),(R (R Z4245 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5269 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2509 49),(R Z6861 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3564,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z961,Z4616,Z961,Z961⟩,⟨Z1873,Z5555,Z1873,Z1873⟩,⟨(R Z2696 u84 84),Z7072,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z374 u24 24),Z3769,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1287,Z4910,Z1287,Z1287⟩,⟨(R Z2105 u42 42),(R (R Z6003 u40 40) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2956 113),(R Z7256 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4032,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1416 u20 20),Z5144,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2329,(R (R Z6650 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3115,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z747 79),Z4364,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1751,(R (R Z5290 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u113 Z2536 113),(R Z6899 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3637,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),Z4712,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1919,Z5659,Z1919,Z1919⟩,⟨(R u22 Z2766 22),(R Z7135 u118 118),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1303,Z4952,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z6143 u40 40) u104 104),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3001 106),(R Z7279 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z591 u44 44),Z4098,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1445 u84 84),Z5191,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2357,Z6735,Z2357,Z2357⟩,⟨(R u127 Z3163 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3417,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z766 15),Z4448,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1796,Z5418,Z1796,Z1796⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6980 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z284,Z3672,Z284,Z284⟩,⟨(R Z1153 u24 24),Z4763,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1946 u40 40),Z5742,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2840 127),Z7169,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3868,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5050,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u108 Z2217 108),Z6298,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3030 63),(R Z7432 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4160,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u30 (R u22 Z1505 22) 30),(R (R Z5227 u20 20) u84 84),(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R u106 Z2380 106),(R Z6760 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7781 u40 40) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z150,Z3489,Z150,Z150⟩,⟨(R u49 (R u1 Z830 1) 49),Z4544,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5521,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2647,(R (R (R Z7020 u40 40) u104 104) u118 118),Z2647,Z2647⟩⟩,⟨⟨(R u15 Z315 15),Z3735,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4820,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z1998 u40 40),Z5807,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u88 Z2903 88),(R Z7223 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z502,Z3942,Z502,Z502⟩,⟨Z1389,Z5092,Z1389,Z1389⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z6542 u40 40) u104 104),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R Z3092 u44 44),(R Z7595 u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z671,(R (R Z4210 u20 20) u84 84),Z671,Z671⟩,⟨Z1553,(R (R Z5248 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6825,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R (R Z7828 u40 40) u104 104) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3296 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z727 15),(R (R Z4250 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5274 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3582,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z966 u84 84),Z4636,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1886,Z5576,Z1886,Z1886⟩,⟨Z2700,Z7081,Z2700,Z2700⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3793,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1291,(R (R Z4923 u20 20) u84 84),Z1291,Z1291⟩,⟨(R u106 Z2115 106),(R (R Z6074 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2966,(R Z7261 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z556 79),Z4048,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1424,Z5149,Z1424,Z1424⟩,⟨Z2340,Z6698,Z2340,Z2340⟩,⟨Z3124,Z7684,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z751 79),Z4380,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1761,(R (R Z5301 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u49 Z2542 49),(R Z6913 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z244,Z3644,Z244,Z244⟩,⟨(R u22 Z1082 22),Z4728,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1924,Z5669,Z1924,Z1924⟩,⟨(R u22 Z2773 22),Z7141,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3842,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1307 30),Z4975,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6174 u82 82),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3005 106),(R (R Z7290 u82 82) u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u108 Z600 108),Z4112,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1491,(R (R Z5212 u20 20) u84 84),Z1491,Z1491⟩,⟨Z2364,(R (R Z6741 u40 40) u104 104),Z2364,Z2364⟩,⟨Z3175,(R Z7764 u118 118),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z786 79),Z4468,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z5422,Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z6997,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3684,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1162 88),(R (R Z4773 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1957,Z5756,Z1957,Z1957⟩,⟨(R u127 Z2849 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3880,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1364,(R (R Z5059 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2241,(R Z6342 u118 118),Z2241,Z2241⟩,⟨(R u127 Z3050 127),Z7457,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4180,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u30 (R u22 Z1509 22) 30),(R (R Z5232 u20 20) u84 84),(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u106 Z2385 106),(R Z6777 u118 118),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3234 63),(R Z7792 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3498,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4560,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z1846 108),Z5532,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2661,(R Z7036 u118 118),Z2661,Z2661⟩⟩,⟨⟨(R u79 Z328 79),Z3745,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1254,Z4848,Z1254,Z1254⟩,⟨Z2015,Z5816,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z7228 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z506,Z3976,Z506,Z506⟩,⟨Z1394,Z5106,Z1394,Z1394⟩,⟨(R u108 Z2293 108),Z6566,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3097 u44 44),(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z4218 u20 20) u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5256 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6839,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30076 ok30076)
