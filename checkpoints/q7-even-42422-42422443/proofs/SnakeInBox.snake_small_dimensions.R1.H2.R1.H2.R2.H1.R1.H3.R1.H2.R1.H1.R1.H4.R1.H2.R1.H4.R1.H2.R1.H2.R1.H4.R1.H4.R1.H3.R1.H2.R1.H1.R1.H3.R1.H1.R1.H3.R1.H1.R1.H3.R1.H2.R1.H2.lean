import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s18166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420241649148895789096) (lf 57349) (lf 57349)) (node (lf 1089971177395601554) (lf 12818645048) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 106994141370981130044981282) (lf 115455700910128) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 95117487743109) (lf 102266124582956) (lf 95117487743109) (lf 95117487743109)) (node (lf 8389107771) (lf 846753699786522636) (lf 8389107771) (lf 8389107771)) (node (lf 7449731119) (lf 990907373722501202) (lf 7449731119) (lf 7449731119)) (lf 107212853280796)) (node (node (lf 103364630364300) (lf 131955623329876) (lf 103364630364300) (lf 103364630364300)) (node (lf 128656485138570) (lf 1098986069003108372) (lf 128656485138570) (lf 128656485138570)) (lf 16712130805) (lf 1135007172595253302)) (node (node (lf 6862972516324592599178) (lf 14965669924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1761493) (lf 108858631045156) (lf 1761493) (lf 1761493)) (lf 3293443) (lf 6420241635954756255760))) (node (node (node (lf 1335435) (lf 100066832859176) (lf 1335435) (lf 1335435)) (node (lf 7852204069) (lf 1004423676470984774) (lf 7852204069) (lf 7852204069)) (node (lf 8929278100447367282850) (lf 936846586007912498) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195245)) (node (node (lf 11745222795) (lf 1080958476085739564) (lf 11745222795) (lf 11745222795)) (node (lf 138551150084252) (lf 76973062553612) (lf 138551150084252) (lf 138551150084252)) (lf 16175186128) (lf 13087604776)) (node (node (lf 2214830097) (lf 138555109113976) (lf 2214830097) (lf 2214830097)) (node (lf 132506252353681) (lf 134148204101652) (lf 132506252353681) (lf 132506252353681)) (lf 141304224719069) (lf 131954482479176)) (node (node (lf 33538393350181) (lf 12818677796) (lf 33538393350181) (lf 33538393350181)) (node (lf 8191345281055680184474) (lf 6936777503711955402790) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309861) (lf 7895990169053459496976))) (node (node (node (lf 1368199) (lf 117659019165736) (lf 1368199) (lf 1368199)) (node (lf 466999) (lf 122609640210514) (lf 466999) (lf 466999)) (node (lf 6912794663) (lf 111057654333496) (lf 6912794663) (lf 6912794663)) (lf 3375485)) (node (node (lf 12013756563) (lf 8855446057362144362542) (lf 12013756563) (lf 12013756563)) (node (lf 1614019) (lf 103358119936020) (lf 1614019) (lf 1614019)) (lf 68727597867093) (lf 11544059948)) (node (node (lf 30239724216359) (lf 12818087956) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092909203) (lf 3758489636) (lf 133605092909203) (lf 133605092909203)) (lf 2105591) (lf 16913031292)) (node (node (lf 26941189349415) (lf 122606955855914) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709890977949) (lf 936842187961401386) (lf 123709890977949) (lf 123709890977949)) (lf 3408193) (lf 136349106503696))) (node (node (node (lf 9597722763) (lf 9150666016837537234984) (lf 9597722763) (lf 9597722763)) (node (lf 103916399648923) (lf 76969035464716) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040943819) (lf 8117513256112264724548) (lf 16040943819) (lf 16040943819)) (lf 107212047974416)) (node (node (lf 14698111123) (lf 14227767368) (lf 14698111123) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 108856349229076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023543) (lf 13087653934)) (node (node (lf 57727649128487) (lf 122608834625556) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327135043605) (lf 114354578456612) (lf 64327135043605) (lf 64327135043605)) (lf 8658067577) (lf 1008926176385433690)) (node (node (lf 7583703087) (lf 122607492333618) (lf 7583703087) (lf 7583703087)) (node (lf 778319) (lf 103361341259824) (lf 778319) (lf 778319)) (lf 3359055) (lf 9297933718055750565916)))) (node (node (node (node (lf 155659) (lf 94569274638376) (lf 155659) (lf 155659)) (node (lf 3825623061) (lf 1004413780195098684) (lf 3825623061) (lf 3825623061)) (node (lf 1876163) (lf 1098999263142838320) (lf 1876163) (lf 1876163)) (lf 3473761)) (node (node (lf 702640716170477700) (lf 1008900880974020652) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1024061) (lf 76972793659404) (lf 1024061) (lf 1024061)) (lf 16040943791) (lf 1134996726765027356)) (node (node (lf 120958896808076) (lf 123159664394326) (lf 120958896808076) (lf 120958896808076)) (node (lf 1712209) (lf 108858631045140) (lf 1712209) (lf 1712209)) (lf 8389615707) (lf 102265520767034)) (node (node (lf 8633913991695749628042) (lf 14965735460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1843413) (lf 114356189265956) (lf 1843413) (lf 1843413)) (lf 3457297) (lf 774698305979777040))) (node (node (node (lf 7158066364012550996100) (lf 9150404808059149271080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852236821) (lf 1004417079669555274) (lf 7852236821) (lf 7852236821)) (node (lf 7047258149) (lf 103361072824376) (lf 7047258149) (lf 7047258149)) (lf 3457393)) (node (node (lf 44533509398541) (lf 9150666019036560490540) (lf 44533509398541) (lf 44533509398541)) (node (lf 4094107697) (lf 103358119837716) (lf 4094107697) (lf 4094107697)) (lf 1990771) (lf 963877533915988008)) (node (node (lf 6509830161) (lf 8265123246295321624660) (lf 6509830161) (lf 6509830161)) (node (lf 131956429430928) (lf 936839987327189028) (lf 131956429430928) (lf 131956429430928)) (lf 1153060609606975676) (lf 1597518)) (node (node (lf 59927477755949) (lf 860285396503117862) (lf 59927477755949) (lf 59927477755949)) (node (lf 1810525) (lf 891803992664358950) (lf 1810525) (lf 1810525)) (lf 3162411) (lf 9297942718657935556624))) (node (node (node (lf 13356032135) (lf 136350717116456) (lf 13356032135) (lf 13356032135)) (node (lf 466985) (lf 122610311299164) (lf 466985) (lf 466985)) (node (lf 16577781927) (lf 1098992666072973368) (lf 16577781927) (lf 16577781927)) (lf 3539325)) (node (node (lf 5704491029) (lf 12214403126) (lf 5704491029) (lf 5704491029)) (node (lf 11953940565910847266882) (lf 114354578391060) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 136905641320661) (lf 981879287706239020)) (node (node (lf 100616656707719) (lf 105014769303572) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206032956583854226) (lf 120952453464100) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2056439) (lf 123158389325902)) (node (node (lf 96218744414351) (lf 12818251824) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709890928797) (lf 936846584397054000) (lf 123709890928797) (lf 123709890928797)) (lf 3522881) (lf 8855446040869469945872))) (node (node (node (lf 11476787339) (lf 783720898397323308) (lf 11476787339) (lf 11476787339)) (node (lf 138001260044443) (lf 936825693676011532) (lf 138001260044443) (lf 138001260044443)) (node (lf 15772246187) (lf 1098986069003403332) (lf 15772246187) (lf 15772246187)) (lf 107212048023568)) (node (node (lf 8043618171440365453450) (lf 16912449608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575395639430) (lf 134148203675668) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16712130743) (lf 1080971124630487086)) (node (node (lf 57728185999397) (lf 122610311200788) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206611) (lf 134148203675684) (lf 134705007206611) (lf 134705007206611)) (lf 8658034785) (lf 1117015865977405536)) (node (node (lf 3288670225) (lf 1004413779524010034) (lf 3288670225) (lf 3288670225)) (node (lf 1843297) (lf 990899676335603760) (lf 1843297) (lf 1843297)) (lf 3244369) (lf 10469572636)))) (node (node (node (node (lf 1204357) (lf 8264916056523206393896) (lf 1204357) (lf 1204357)) (node (lf 7852236851) (lf 1004423676336767044) (lf 7852236851) (lf 7852236851)) (node (lf 1892547) (lf 936846584397103154) (lf 1892547) (lf 1892547)) (lf 3162467)) (node (node (lf 774704907479523460) (lf 116559775957036) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103916399599773) (lf 846753703007846412) (lf 103916399599773) (lf 103916399599773)) (lf 62129722695761) (lf 878297596123529256)) (node (node (lf 188431) (lf 131956025983066) (lf 188431) (lf 188431)) (node (lf 62128917192783) (lf 114356457701396) (lf 62128917192783) (lf 62128917192783)) (lf 16980599003) (lf 1335368)) (node (node (lf 26941055131661) (lf 108864469516324) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794139) (lf 120953527566372) (lf 1794139) (lf 1794139)) (lf 3391773) (lf 8855211853688846254096))) (node (node (node (lf 4630683653) (lf 11274879016) (lf 4630683653) (lf 4630683653)) (node (lf 65424633258023) (lf 122609103372362) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852564549) (lf 936856480001851448) (lf 7852564549) (lf 7852564549)) (lf 3252619)) (node (node (lf 9731956877) (lf 11677581358) (lf 9731956877) (lf 9731956877)) (node (lf 1441222253529727024) (lf 6979616788) (lf 1441222253529727024) (lf 1441222253529727024)) (lf 16577896691) (lf 1080956280485314600)) (node (node (lf 352291) (lf 122604942032908) (lf 352291) (lf 352291)) (node (lf 50033618231379) (lf 846770192460890148) (lf 50033618231379) (lf 50033618231379)) (lf 1153060609204125884) (lf 14362894422)) (node (node (lf 59926403915789) (lf 1098983323579875366) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718605909) (lf 936842186350526506) (lf 68725718605909) (lf 68725718605909)) (lf 3408183) (lf 954842291477479440))) (node (node (node (lf 1187973) (lf 1080956277062484008) (lf 1187973) (lf 1187973)) (node (lf 1531963) (lf 14966161512) (lf 1531963) (lf 1531963)) (node (lf 62129453998121) (lf 7248609336) (lf 62129453998121) (lf 62129453998121)) (lf 3506559)) (node (node (lf 3959660571) (lf 131953610063926) (lf 3959660571) (lf 3959660571)) (node (lf 125358554259650) (lf 7248150548) (lf 125358554259650) (lf 125358554259650)) (lf 136905641205973) (lf 1080958479508570156)) (node (node (lf 8486285992611741450374) (lf 105015306240020) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 64327672045651) (lf 97860293378084) (lf 64327672045651) (lf 64327672045651)) (lf 2023663) (lf 138551552344142)) (node (node (lf 855780147877691534) (lf 122608834625584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1008927827197329564) (lf 111055640920112) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3227973) (lf 92369446043676))) (node (node (node (lf 13624500363) (lf 8855220876281263800364) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150619963546) (lf 1098955282677268492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 110016824881924623630630956) (lf 9002947965552190685254) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 1080953530431176720)) (node (node (lf 51129237020685) (lf 14227767374) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729796874309) (lf 945859281344233492) (lf 57729796874309) (lf 57729796874309)) (lf 9150697582724241866934) (lf 13087719478)) (node (node (lf 1400875) (lf 14966161428) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364932) (lf 103361341259812) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1056865) (lf 1135043458626453624)) (node (node (lf 3959873587) (lf 105015306715186) (lf 3959873587) (lf 3959873587)) (node (lf 12987084341976450695200) (lf 936857579513495600) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3408215) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 95668786282536) (lf 1204359) (lf 1204359)) (node (lf 4094107685) (lf 1098986074036666436) (lf 4094107685) (lf 4094107685)) (node (lf 1925283) (lf 7674728338052042227762) (lf 1925283) (lf 1925283)) (lf 3309923)) (node (node (lf 5301985295) (lf 131952938975276) (lf 5301985295) (lf 5301985295)) (node (lf 103916332482716) (lf 891789699281633292) (lf 103916332482716) (lf 103916332482716)) (lf 111225898279995991998988336) (lf 878304193193394216)) (node (node (lf 1826971) (lf 136354475212896) (lf 1826971) (lf 1826971)) (node (lf 53331750363153) (lf 120953259130900) (lf 53331750363153) (lf 53331750363153)) (lf 68727329366109) (lf 117660831105096)) (node (node (lf 59926403964965) (lf 122609640030244) (lf 59926403964965) (lf 59926403964965)) (node (lf 138003542139091) (lf 91263223595046) (lf 138003542139091) (lf 138003542139091)) (lf 3522847) (lf 783705504831881232))) (node (node (node (lf 13221601413) (lf 1080956277062434856) (lf 13221601413) (lf 13221601413)) (node (lf 104465887019174) (lf 114362027933776) (lf 104465887019174) (lf 104465887019174)) (node (lf 16376438980) (lf 936857579513495608) (lf 16376438980) (lf 16376438980)) (lf 3449251)) (node (node (lf 114358941237388) (lf 136351119769646) (lf 114358941237388) (lf 114358941237388)) (node (lf 565315) (lf 846770192460890132) (lf 565315) (lf 565315)) (lf 16846315699) (lf 783720904101576748)) (node (node (lf 1466531) (lf 1004417075508805644) (lf 1466531) (lf 1466531)) (node (lf 102158438020455122562727954) (lf 93465468026916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1007727) (lf 15033983072)) (node (node (lf 12617883818) (lf 105014769418282) (lf 12617883818) (lf 12617883818)) (node (lf 53332555767837) (lf 846770195682263082) (lf 53332555767837) (lf 53332555767837)) (lf 3440955) (lf 117657408552976))) (node (node (node (lf 92368641507460) (lf 9150539916047970631720) (lf 92368641507460) (lf 92368641507460)) (node (lf 11584825526706189451290) (lf 76969035333644) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 108807456308923179341512744) (lf 7748524331441874059332) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 878297594512916496)) (node (node (lf 10537361547) (lf 123157785346106) (lf 10537361547) (lf 10537361547)) (node (lf 1026937276495052932) (lf 936846584397053972) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1135043461982863572) (lf 1135014320024813612)) (node (node (lf 26940786663461) (lf 105015977410580) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327135158293) (lf 936846584397053988) (lf 64327135158293) (lf 64327135158293)) (lf 1958079) (lf 1080981569252753494)) (node (node (lf 8781505959233624260750) (lf 122610311200816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 6979780656) (lf 1826911) (lf 1826911)) (lf 3457353) (lf 6862963500321660567580))) (node (node (node (lf 86321394720907) (lf 7822239236948668891180) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094124077) (lf 7305676342096147333132) (lf 4094124077) (lf 4094124077)) (node (lf 13429788193594314358828) (lf 1098987168515031110) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 878294296783290396)) (node (node (lf 103914386186381) (lf 16912449614) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175328513094792527882) (lf 1098981670956531732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13872528070710259515448) (lf 1008913531129298998)) (node (node (lf 96218878664843) (lf 122606686879780) (lf 96218878664843) (lf 96218878664843)) (node (lf 12618104422856248573974) (lf 107759119400996) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249018097) (lf 6420223621556246741008)) (node (node (lf 133603213631667) (lf 107764957872184) (lf 133603213631667) (lf 133603213631667)) (node (lf 17248821469) (lf 114356189265968) (lf 17248821469) (lf 17248821469)) (lf 3359067) (lf 131951865233436))))) (node (node (node (node (node (lf 90117) (lf 6715389554328785485864) (lf 90117) (lf 90117)) (node (lf 1089973376418857106) (lf 12818677816) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892581) (lf 1098993765584617520) (lf 1892581) (lf 1892581)) (lf 3375457)) (node (node (lf 95118293082253) (lf 7822257251347178405932) (lf 95118293082253) (lf 95118293082253)) (node (lf 68723570860061) (lf 882782497342357516) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175194347) (lf 9003002015344788996178) (lf 16175194347) (lf 16175194347)) (lf 10940022812)) (node (node (lf 120956816408716) (lf 136353669906516) (lf 120956816408716) (lf 120956816408716)) (node (lf 1053962173196812426) (lf 936857579513495572) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 17249018101) (lf 107214866546746)) (node (node (lf 8633913991695816810658) (lf 105015306240036) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16711950551) (lf 108858899480612) (lf 16711950551) (lf 16711950551)) (lf 3244301) (lf 6715389541134645952528))) (node (node (node (lf 1597579) (lf 7822239234749645635624) (lf 1597579) (lf 1597579)) (node (lf 7852204053) (lf 108864469794886) (lf 7852204053) (lf 7852204053)) (node (lf 1876069) (lf 9002947954557074407474) (lf 1876069) (lf 1876069)) (lf 3244397)) (node (node (lf 11745222791) (lf 8265096202707324796972) (lf 11745222791) (lf 11745222791)) (node (lf 1564859) (lf 1098955282677858316) (lf 1564859) (lf 1564859)) (lf 140753663541456) (lf 107213658636328)) (node (node (lf 270365) (lf 981901273039798350) (lf 270365) (lf 270365)) (node (lf 16107962577) (lf 91262686642212) (lf 16107962577) (lf 16107962577)) (lf 141304224719037) (lf 136352529055816)) (node (node (lf 26941055082509) (lf 14966161444) (lf 26941055082509) (lf 26941055082509)) (node (lf 9224371956933029675162) (lf 936839987327336486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326245) (lf 8264925050528321617936))) (node (node (node (lf 1630343) (lf 119858042454056) (lf 1630343) (lf 1630343)) (node (lf 8120639543) (lf 122609640243282) (lf 8120639543) (lf 8120639543)) (node (lf 16040911047) (lf 945870276460675128) (lf 16040911047) (lf 16040911047)) (lf 3391869)) (node (node (lf 14161240211) (lf 9150666020136072118318) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 107756703318036) (lf 1630403) (lf 1630403)) (lf 8389599349) (lf 954870334929666092)) (node (node (lf 88859811084653856798556166) (lf 14965571604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8929206034056162730178) (lf 103358119936036) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2105583) (lf 116561319460942)) (node (node (lf 61026184060971) (lf 122606955888682) (lf 61026184060971) (lf 61026184060971)) (node (lf 139103053766869) (lf 936842188229836842) (lf 139103053766869) (lf 139103053766869)) (lf 3440961) (lf 138548129792016))) (node (node (node (lf 10403029131) (lf 6715398563727063498796) (lf 10403029131) (lf 10403029131)) (node (lf 138001394393267) (lf 846753699786424332) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040943787) (lf 9002956971651933814852) (lf 16040943787) (lf 16040943787)) (lf 10939924496)) (node (node (lf 12550627467) (lf 15033172040) (lf 12550627467) (lf 12550627467)) (node (lf 126458200121538) (lf 114354578456596) (lf 126458200121538) (lf 126458200121538)) (lf 8121147479) (lf 107214061289518)) (node (node (lf 57728185999399) (lf 122609103093780) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832804051) (lf 115454224302116) (lf 14832804051) (lf 14832804051)) (lf 8658067553) (lf 1080983770423492698)) (node (node (lf 3288703017) (lf 860290894866645042) (lf 3288703017) (lf 3288703017)) (node (lf 1843423) (lf 891820483057057840) (lf 1843423) (lf 1843423)) (lf 3440975) (lf 8855220867485170778140)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774711500119310376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7852204083) (lf 1004418178241675324) (lf 7852204083) (lf 7852204083)) (node (lf 1876131) (lf 7248609328) (lf 1876131) (lf 1876131)) (lf 3490145)) (node (node (lf 774698310208405636) (lf 1080958476085690412) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094009373) (lf 76973062094860) (lf 4094009373) (lf 4094009373)) (lf 16040911023) (lf 774711505823563816)) (node (node (lf 270363) (lf 131955757547606) (lf 270363) (lf 270363)) (node (lf 53331750412361) (lf 1098987168514752532) (lf 53331750412361) (lf 53331750412361)) (lf 8389615675) (lf 1008908582051905594)) (node (node (lf 1417261) (lf 122608163455012) (lf 1417261) (lf 1417261)) (node (lf 2040021) (lf 114356457701412) (lf 2040021) (lf 2040021)) (lf 3490065) (lf 7822194185559232315408))) (node (node (node (lf 1409392645) (lf 102265856147496) (lf 1409392645) (lf 1409392645)) (node (lf 7852040213) (lf 1004418179181199434) (lf 7852040213) (lf 7852040213)) (node (lf 7852630117) (lf 103361341259832) (lf 7852630117) (lf 7852630117)) (lf 3482023)) (node (node (lf 10035389081661512728588) (lf 11677532206) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3825606689) (lf 107756703219732) (lf 3825606689) (lf 3825606689)) (lf 7852679251) (lf 981891932425502760)) (node (node (lf 794657) (lf 8855419056655101018196) (lf 794657) (lf 794657)) (node (lf 131956429430928) (lf 91266444738596) (lf 131956429430928) (lf 131956429430928)) (lf 9445872513900345000124) (lf 14228414548)) (node (node (lf 59926672416781) (lf 122606687027238) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332555817045) (lf 936839988938145830) (lf 53332555817045) (lf 53332555817045)) (lf 3359023) (lf 100065222246416))) (node (node (node (lf 1187975) (lf 138549740404776) (lf 1187975) (lf 1187975)) (node (lf 991289) (lf 122610311331932) (lf 991289) (lf 991289)) (node (lf 15503777959) (lf 115455700910136) (lf 15503777959) (lf 15503777959)) (lf 3359103)) (node (node (lf 10182981046450943836164) (lf 1116992771199664182) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11953940559313576148996) (lf 115454224236564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104664576213) (lf 981891932693938220)) (node (node (lf 100617059360903) (lf 122606955347988) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 6979715108) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2056431) (lf 131952334995534)) (node (node (lf 131403384971431) (lf 14965735472) (lf 131403384971431) (lf 131403384971431)) (node (lf 139103322218653) (lf 103358120001584) (lf 139103322218653) (lf 139103322218653)) (lf 3547567) (lf 9150666003643397701648))) (node (node (node (lf 13624270987) (lf 7822203208151649861676) (lf 13624270987) (lf 13624270987)) (node (lf 7010609527555859234970) (lf 990868890009763852) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1126030764498567338) (lf 7748569368537659473990) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 963877532305375248)) (node (node (lf 1286173) (lf 116553870327880) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 882808885621522452) (lf 44535120453701) (lf 44535120453701)) (lf 16577880279) (lf 1116999921649516590)) (node (node (lf 57728186064937) (lf 12818645012) (lf 57728186064937) (lf 57728186064937)) (node (lf 14832804037) (lf 891816085010481188) (lf 14832804037) (lf 14832804037)) (lf 1056889) (lf 1135030264486920288)) (node (node (lf 7583703081) (lf 990896933328093234) (lf 7583703081) (lf 7583703081)) (node (lf 53332555735073) (lf 107759119401008) (lf 53332555735073) (lf 53332555735073)) (lf 3162451) (lf 1080949679992668188)))) (node (node (node (node (lf 1335429) (lf 8855211866882985787432) (lf 1335429) (lf 1335429)) (node (lf 3422855189) (lf 107764958167108) (lf 3422855189) (lf 3422855189)) (node (lf 1892515) (lf 97863514652722) (lf 1892515) (lf 1892515)) (lf 3195235)) (node (node (lf 1171471) (lf 117659287601196) (lf 1171471) (lf 1171471)) (node (lf 139100906021037) (lf 7674728317161321299980) (lf 139100906021037) (lf 139100906021037)) (lf 62129722695729) (lf 819747502097350696)) (node (node (lf 10551960966120767406094) (lf 136354072559706) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 53331750412305) (lf 1098992666072973332) (lf 53331750412305) (lf 53331750412305)) (lf 16980598971) (lf 1597512)) (node (node (lf 59926672416811) (lf 122608834625572) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133398278219) (lf 7248609316) (lf 51133398278219) (lf 51133398278219)) (lf 3490077) (lf 9150359758868735950864))) (node (node (node (lf 4630814725) (lf 92364211814440) (lf 4630814725) (lf 4630814725)) (node (lf 11437512781245968695318) (lf 1099000918181838922) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7852564517) (lf 945863679390810168) (lf 7852564517) (lf 7852564517)) (lf 3375481)) (node (node (lf 114908697059469) (lf 116559910174766) (lf 114908697059469) (lf 114908697059469)) (node (lf 1441222253529727008) (lf 134148203511828) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 16443662547) (lf 1080971124227833896)) (node (node (lf 417827) (lf 105012756086796) (lf 417827) (lf 417827)) (node (lf 63228026216531) (lf 882798990016725028) (lf 63228026216531) (lf 63228026216531)) (lf 1056887) (lf 14631067738)) (node (node (lf 59927477723149) (lf 105014769352746) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133398294557) (lf 990885382684278826) (lf 51133398294557) (lf 51133398294557)) (lf 3424567) (lf 1080943082922901520))) (node (node (node (lf 11342585989) (lf 7896161319033439420456) (lf 11342585989) (lf 11342585989)) (node (lf 33539064487979) (lf 134153237332072) (lf 33539064487979) (lf 33539064487979)) (node (lf 66527500509225) (lf 891816087560699964) (lf 66527500509225) (lf 66527500509225)) (lf 878294295977984016)) (node (node (lf 6107144219) (lf 9150539923744552026166) (lf 6107144219) (lf 6107144219)) (node (lf 116561454579844) (lf 134148203610132) (lf 116561454579844) (lf 116561454579844)) (lf 139104664461525) (lf 1116987276527599660)) (node (node (lf 8486322021408760414342) (lf 122607492284436) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132995624981) (lf 846774590507466788) (lf 51132995624981) (lf 51132995624981)) (lf 2023647) (lf 1008922877850550356)) (node (node (lf 1071961176664260774) (lf 111063492804656) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9298167940976811344028) (lf 114354578456624) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3293509) (lf 8264898035527627112476))) (node (node (node (lf 1155085) (lf 9150368781461153497132) (lf 1155085) (lf 1155085)) (node (lf 9224227823600260169882) (lf 765688905688498188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13429734148749317144620) (lf 8117513257211776352326) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 1080971122617221136)) (node (node (lf 51131384569877) (lf 14630469710) (lf 51131384569877) (lf 51131384569877)) (node (lf 1477237857751474246) (lf 990895278289027092) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 2039929) (lf 107214598160438)) (node (node (lf 32438747504683) (lf 134153237331988) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761367) (lf 1098981670956531748) (lf 1761367) (lf 1761367)) (lf 17249050873) (lf 85771570872336)) (node (node (lf 7717969971) (lf 1098983324385181746) (lf 7717969971) (lf 7717969971)) (node (lf 106390194929471084095471648) (lf 108858631045168) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3424599) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 7822203205952626606120) (lf 1335431) (lf 1335431)) (node (lf 4094107669) (lf 1099000917779185732) (lf 4094107669) (lf 4094107669)) (node (lf 1990851) (lf 9002893911361545863218) (lf 1990851) (lf 1990851)) (lf 3342691)) (node (node (lf 9731956875) (lf 136350985551916) (lf 9731956875) (lf 9731956875)) (node (lf 138551150198956) (lf 936825695286984716) (lf 138551150198956) (lf 138551150198956)) (lf 111225898279995991730552880) (lf 92369916067880)) (node (node (lf 1564815) (lf 138553498501216) (lf 1564815) (lf 1564815)) (node (lf 62127843385361) (lf 1098999263142838292) (lf 62127843385361) (lf 62127843385361)) (lf 114852675792889672658288700) (lf 119859854393416)) (node (node (lf 33538124898317) (lf 122610311200804) (lf 33538124898317) (lf 33538124898317)) (node (lf 138003542139035) (lf 846767993437683750) (lf 138003542139035) (lf 138003542139035)) (lf 3178789) (lf 95667175669776))) (node (node (node (lf 1105927) (lf 1116985074618269736) (lf 1105927) (lf 1105927)) (node (lf 135252682399922) (lf 122609505992784) (lf 135252682399922) (lf 135252682399922)) (node (lf 1892455) (lf 945864778902454328) (lf 1892455) (lf 1892455)) (lf 3506553)) (node (node (lf 1204243) (lf 138550143057966) (lf 1204243) (lf 1204243)) (node (lf 581699) (lf 1098971775351734292) (lf 581699) (lf 581699)) (lf 16309182643) (lf 878297596391964716)) (node (node (lf 3020234789) (lf 1004423672578670604) (lf 3020234789) (lf 3020234789)) (node (lf 102158438020456222074355730) (lf 93465736462372) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 974959) (lf 16107724912)) (node (node (lf 11611226252) (lf 122606955462698) (lf 11611226252) (lf 11611226252)) (node (lf 68725987057693) (lf 882798992701292586) (lf 68725987057693) (lf 68725987057693)) (lf 3522875) (lf 119856431841296))) (node (node (node (lf 2885787659) (lf 8855446054063609479208) (lf 2885787659) (lf 2885787659)) (node (lf 11585104750433446281242) (lf 846753699786293260) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1925227) (lf 9002902928456405270596) (lf 1925227) (lf 1925227)) (lf 819744752043212816)) (node (node (lf 12550643867) (lf 131953878499386) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 97863514603540) (lf 1630279) (lf 1630279)) (lf 1117027414004498644) (lf 878301994572759086)) (node (node (lf 31338833174565) (lf 122608163454996) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045637) (lf 97863514603556) (lf 64327672045637) (lf 64327672045637)) (lf 1827007) (lf 1080981571400237142)) (node (node (lf 3288719405) (lf 12818645040) (lf 3288719405) (lf 3288719405)) (node (lf 794719) (lf 7248216112) (lf 794719) (lf 794719)) (lf 3162443) (lf 774704902646890524))) (node (node (node (lf 95117487743115) (lf 8855256905078282829868) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094124061) (lf 7674611223571009454092) (lf 4094124061) (lf 4094124061)) (node (lf 1957999) (lf 114356457898064) (lf 1957999) (lf 1957999)) (lf 774708756574732316)) (node (node (lf 121506572230797) (lf 117661971955796) (lf 121506572230797) (lf 121506572230797)) (node (lf 12175328519691862294538) (lf 936856480001851412) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 13872496543863466164280) (lf 1080963977066709046)) (node (node (lf 129204361732267) (lf 105014769303588) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430134471) (lf 107759387836452) (lf 14430134471) (lf 14430134471)) (lf 17248952545) (lf 756683907067609104)) (node (node (lf 133602945163411) (lf 122608700391480) (lf 133602945163411) (lf 133602945163411)) (node (lf 1153045214564942032) (lf 114356457701424) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391835) (lf 136349911810076))))) (node (node (node (node (node (lf 548869) (lf 6862963506918730334248) (lf 548869) (lf 548869)) (node (lf 4094107699) (lf 14966161464) (lf 4094107699) (lf 4094107699)) (node (lf 1925349) (lf 120953259130928) (lf 1925349) (lf 1925349)) (lf 3408225)) (node (node (lf 95118293049477) (lf 11543314476) (lf 95118293049477) (lf 95118293049477)) (node (lf 499757) (lf 936825693676109836) (lf 499757) (lf 499757)) (node (lf 16175194343) (lf 1098999263142936668) (lf 16175194343) (lf 16175194343)) (lf 13087506460)) (node (node (lf 120958896808090) (lf 138552693194836) (lf 120958896808090) (lf 120958896808090)) (node (lf 44535523139655) (lf 945864778902454292) (lf 44535523139655) (lf 44535523139655)) (lf 140754200477940) (lf 12483584058)) (node (node (lf 8633859947400709554314) (lf 122607492284452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1843415) (lf 1098987168514752548) (lf 1843415) (lf 1843415)) (lf 3326221) (lf 774698305577123856))) (node (node (node (lf 1335443) (lf 7896026211044618059816) (lf 1335443) (lf 1335443)) (node (lf 4093943829) (lf 122608834904134) (lf 4093943829) (lf 4093943829)) (node (lf 7315726437) (lf 1098976173398753330) (lf 7315726437) (lf 7315726437)) (lf 3342701)) (node (node (lf 783705509597364358) (lf 8855401020266358947884) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564855) (lf 3221520404) (lf 1564855) (lf 1564855)) (lf 140753663541456) (lf 954855490918711336)) (node (node (lf 6509830173) (lf 1008922871206674510) (lf 6509830173) (lf 6509830173)) (node (lf 15034097808) (lf 91263223513124) (lf 15034097808) (lf 15034097808)) (lf 139104664395965) (lf 138551552344136)) (node (node (lf 59926672416805) (lf 134153237332004) (lf 59926672416805) (lf 59926672416805)) (node (lf 9224371956933029609626) (lf 91266444886054) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162407) (lf 8855220860888101011472))) (node (node (node (lf 11208351879) (lf 123156577386536) (lf 11208351879) (lf 11208351879)) (node (lf 3825655849) (lf 1099000918718709842) (lf 3825655849) (lf 3825655849)) (node (lf 16040911015) (lf 114356189265976) (lf 16040911015) (lf 16040911015)) (lf 3416479)) (node (node (lf 14161436819) (lf 9298239972726016966702) (lf 14161436819) (lf 14161436819)) (node (lf 1663171) (lf 108856349163540) (lf 1663171) (lf 1663171)) (lf 8121131093) (lf 963864889196724268)) (node (node (lf 100617059377319) (lf 105014500835348) (lf 100617059377319) (lf 100617059377319)) (node (lf 8043744303020015894674) (lf 107756703318052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2105567) (lf 117660831105102)) (node (node (lf 61026049810471) (lf 1098983323848310826) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733455517) (lf 97860293378096) (lf 121510733455517) (lf 121510733455517)) (lf 3473729) (lf 954842291477528592))) (node (node (node (lf 11476770955) (lf 783720897994670124) (lf 11476770955) (lf 11476770955)) (node (lf 103916399583387) (lf 882782497342259212) (lf 103916399583387) (lf 103916399583387)) (node (lf 16846250187) (lf 9003002007648207601732) (lf 16846250187) (lf 16846250187)) (lf 13087408144)) (node (node (lf 14698111115) (lf 16107044936) (lf 14698111115) (lf 14698111115)) (node (lf 117661100425350) (lf 115454224302100) (lf 117661100425350) (lf 117661100425350)) (lf 8121147447) (lf 963877534318641198)) (node (node (lf 31339370061861) (lf 122609505796116) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295916741) (lf 6979780644) (lf 14295916741) (lf 14295916741)) (lf 1056893) (lf 1080987066810892384)) (node (node (lf 3288702993) (lf 882810542271004722) (lf 3288702993) (lf 3288702993)) (node (lf 1827035) (lf 936856480001851440) (lf 1827035) (lf 1827035)) (lf 3457359) (lf 100066027552796)))) (node (node (node (node (lf 1106053) (lf 7822194198753371848744) (lf 1106053) (lf 1106053)) (node (lf 4094058533) (lf 122608163815484) (lf 4094058533) (lf 4094058533)) (node (lf 1925351) (lf 134148204101680) (lf 1925351) (lf 1925351)) (lf 3514795)) (node (node (lf 774704907479523466) (lf 1116987273641525292) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8389107757) (lf 1098955282677366796) (lf 8389107757) (lf 8389107757)) (lf 1080995317913796782) (lf 878296496611885096)) (node (node (lf 270359) (lf 138552827412566) (lf 270359) (lf 270359)) (node (lf 62127843434569) (lf 1098989367538040852) (lf 62127843434569) (lf 62127843434569)) (lf 8255135803) (lf 1008913531397734458)) (node (node (lf 26941055131685) (lf 107764957872164) (lf 26941055131685) (lf 26941055131685)) (node (lf 2040033) (lf 1098992666072973348) (lf 2040033) (lf 2040033)) (lf 3522833) (lf 7895981161854204739600))) (node (node (node (lf 2483134469) (lf 7822257249148155150376) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 1004423676739420234) (lf 1499191) (lf 1499191)) (node (lf 7315693637) (lf 1098981670956531768) (lf 7315693637) (lf 7315693637)) (lf 3506545)) (node (node (lf 82209907429036952849072140) (lf 1080959575597318190) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8657510449) (lf 108856349065236) (lf 8657510449) (lf 8657510449)) (lf 7852679219) (lf 1008898686447255592)) (node (node (lf 303139) (lf 105012755857420) (lf 303139) (lf 303139)) (node (lf 131956429430928) (lf 93461709930532) (lf 131956429430928) (lf 131956429430928)) (lf 1153060609606779068) (lf 14228676692)) (node (node (lf 33538124849165) (lf 1004413778718703654) (lf 33538124849165) (lf 33538124849165)) (node (lf 68725987057755) (lf 93462246850602) (lf 68725987057755) (lf 68725987057755)) (lf 3440943) (lf 102264245534736))) (node (node (node (lf 11342585991) (lf 954855485617061928) (lf 11342585991) (lf 11342585991)) (node (lf 8120639529) (lf 1099000919389798492) (lf 8120639529) (lf 8120639529)) (node (lf 66528037642313) (lf 1098993765584617528) (lf 66528037642313) (lf 66528037642313)) (lf 3383707)) (node (node (lf 5838921751) (lf 12214452278) (lf 5838921751) (lf 5838921751)) (node (lf 97926681115941660810297348) (lf 120952453464084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104933028069) (lf 1008900885470511148)) (node (node (lf 6715398561535624495238) (lf 12818186260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1744981) (lf 7248150564) (lf 1744981) (lf 1744981)) (lf 2056415) (lf 131954482479182)) (node (node (lf 131403384971407) (lf 103360468844592) (lf 131403384971407) (lf 131403384971407)) (node (lf 139103053717661) (lf 107756703383600) (lf 139103053717661) (lf 139103053717661)) (lf 3178821) (lf 6346436651858344083484))) (node (node (node (lf 11476885643) (lf 7895990184446622285868) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029098) (lf 76972793561100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68727060930605) (lf 936857581124190278) (lf 68727060930605) (lf 68727060930605)) (lf 1008895936393117712)) (node (node (lf 18143888187405) (lf 117653516173384) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259987013) (lf 891816085010481172) (lf 57729259987013) (lf 57729259987013)) (lf 16577781943) (lf 107214598111286)) (node (node (lf 10920940896786848227366) (lf 14966128660) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 16443482325) (lf 936852081955274788) (lf 16443482325) (lf 16443482325)) (lf 8657969249) (lf 1117024659922944112)) (node (node (lf 7583703057) (lf 105015306682418) (lf 7583703057) (lf 7583703057)) (node (lf 12987084341976450695248) (lf 107759387836464) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3277139) (lf 1116978477548503068)))) (node (node (node (node (lf 1597573) (lf 9150359772062875484200) (lf 1597573) (lf 1597573)) (node (lf 7852154917) (lf 122608700686404) (lf 7852154917) (lf 7852154917)) (node (lf 1990891) (lf 1098976173398360114) (lf 1990891) (lf 1990891)) (lf 3228003)) (node (node (lf 3154255887) (lf 119858310889516) (lf 3154255887) (lf 3154255887)) (node (lf 139100906021021) (lf 882782500026875916) (lf 139100906021021) (lf 139100906021021)) (lf 62129722499121) (lf 878301994170105896)) (node (node (lf 1269903) (lf 138553095848026) (lf 1269903) (lf 1269903)) (node (lf 62127843434513) (lf 990907372917112852) (lf 62127843434513) (lf 62127843434513)) (lf 16846119099) (lf 13086867528)) (node (node (lf 33538124898341) (lf 111063492804644) (lf 33538124898341) (lf 33538124898341)) (node (lf 67626206978131) (lf 134148204068900) (lf 67626206978131) (lf 67626206978131)) (lf 3522845) (lf 9297933711458680799248))) (node (node (node (lf 1155205) (lf 981877083783888936) (lf 1155205) (lf 1155205)) (node (lf 11437512781245968597014) (lf 1004418179583852624) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6778560549) (lf 107759119401016) (lf 6778560549) (lf 6778560549)) (lf 3408249)) (node (node (lf 14026940559) (lf 123156980039726) (lf 14026940559) (lf 14026940559)) (node (lf 1441222253529661472) (lf 846767993437601812) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 16443662515) (lf 1116999921246863400)) (node (node (lf 1368227) (lf 122604942131212) (lf 1368227) (lf 1368227)) (node (lf 50033618214931) (lf 891806189405683748) (lf 50033618214931) (lf 50033618214931)) (lf 1056879) (lf 14631329882)) (node (node (lf 103915460059277) (lf 122606955397162) (lf 103915460059277) (lf 103915460059277)) (node (lf 68725718605853) (lf 93465736511530) (lf 68725718605853) (lf 68725718605853)) (lf 3359035) (lf 9664315408))) (node (node (node (lf 1384581) (lf 8265096200508301541416) (lf 1384581) (lf 1384581)) (node (lf 32439015923739) (lf 134155384815720) (lf 32439015923739) (lf 32439015923739)) (node (lf 108807751488355205487820872) (lf 936852083834486844) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 774708755769425936)) (node (node (lf 6107389979) (lf 12482838586) (lf 6107389979) (lf 6107389979)) (node (lf 125357547602052) (lf 882803388063301652) (lf 125357547602052) (lf 125357547602052)) (lf 9298276040563618513108) (lf 1116999921515298860)) (node (node (lf 8486322024707295297670) (lf 12818251796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158341) (lf 882803388063301668) (lf 64327135158341) (lf 64327135158341)) (lf 2023615) (lf 1080980471888609364)) (node (node (lf 1071961176664260750) (lf 122609103093808) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1135030266232520860) (lf 115454224302128) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3342661) (lf 8855193845887406506012))) (node (node (node (lf 9887652990688889487364) (lf 9297942734051098345516) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1548349) (lf 6936741460621285212172) (lf 1548349) (lf 1548349)) (node (lf 13429788193594314407980) (lf 945864780378947654) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 1116999919636250640)) (node (node (lf 85837127663781805736280084) (lf 15033172046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663051) (lf 103361072824340) (lf 1663051) (lf 1663051)) (lf 66528306077753) (lf 981884785264377910)) (node (node (lf 90068884478223274941366282) (lf 134155384815636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672326) (lf 891820483057057828) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249050865) (lf 8855139796094808195088)) (node (node (lf 7718002739) (lf 1099000916571226162) (lf 7718002739) (lf 7718002739)) (node (lf 12987084341976450596896) (lf 945870276460675120) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3473751) (lf 119857237147676)))) (node (node (node (node (lf 1597575) (lf 8855220874082240544808) (lf 1597575) (lf 1597575)) (node (lf 7852236857) (lf 909835989198389318) (lf 7852236857) (lf 7852236857)) (node (lf 1990819) (lf 7674737345251296985138) (lf 1990819) (lf 1990819)) (lf 3211625)) (node (node (lf 9731956871) (lf 138550008840236) (lf 9731956871) (lf 9731956871)) (node (lf 138551150198940) (lf 936825695555420172) (lf 138551150198940) (lf 138551150198940)) (lf 140753663541456) (lf 107213658587176)) (node (node (lf 1826959) (lf 136355548954736) (lf 1826959) (lf 1826959)) (node (lf 62128917192721) (lf 7248609300) (lf 62128917192721) (lf 62128917192721)) (lf 139105067245789) (lf 123158389325896)) (node (node (lf 59927477723179) (lf 12818645028) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410684874907) (lf 936839987327270950) (lf 120410684874907) (lf 120410684874907)) (lf 3195173) (lf 783705505234534416))) (node (node (node (lf 4765048839) (lf 11274928168) (lf 4765048839) (lf 4765048839)) (node (lf 135252682399910) (lf 122609506025552) (lf 135252682399910) (lf 135252682399910)) (node (lf 7047274567) (lf 108858631045176) (lf 7047274567) (lf 7047274567)) (lf 3539321)) (node (node (lf 5570207763) (lf 8855392014166615818286) (lf 5570207763) (lf 5570207763)) (node (lf 614467) (lf 97859890708500) (lf 614467) (lf 614467)) (lf 9224480056519836713138) (lf 819749701120606252)) (node (node (lf 88255274378863047984037892) (lf 122604942589964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410953392339) (lf 1098971775351734308) (lf 120410953392339) (lf 120410953392339)) (lf 14093889000144529899614) (lf 16644595832)) (node (node (lf 12617883788) (lf 1004413778987139114) (lf 12617883788) (lf 12617883788)) (node (lf 68725718556701) (lf 7674737340853250474026) (lf 68725718556701) (lf 68725718556701)) (lf 3350935) (lf 123154966773776))) (node (node (node (lf 5033271307) (lf 9150593959243499175976) (lf 5033271307) (lf 5033271307)) (node (lf 11585104750433446215706) (lf 1098955282677137420) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7315742795) (lf 936856481880997956) (lf 7315742795) (lf 7315742795)) (lf 878301992559493136)) (node (node (lf 14698127515) (lf 138550948364346) (lf 14698127515) (lf 14698127515)) (node (lf 47834058006599) (lf 103358120001556) (lf 47834058006599) (lf 47834058006599)) (lf 1135041812513980628) (lf 107214061240366)) (node (node (lf 57727112241189) (lf 107764957872148) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132995510293) (lf 1098976173398310948) (lf 51132995510293) (lf 51132995510293)) (lf 9445859000902036996286) (lf 1117010368419266646)) (node (node (lf 3288719401) (lf 12818677808) (lf 3288719401) (lf 3288719401)) (node (lf 778331) (lf 134148203675696) (lf 778331) (lf 778331)) (lf 3195211) (lf 94568469331996))) (node (node (node (lf 95118293049483) (lf 9150404810258172526636) (lf 95118293049483) (lf 95118293049483)) (node (lf 8389107771) (lf 765688909715030028) (lf 8389107771) (lf 8389107771)) (node (lf 7584211023) (lf 1098992666073170000) (lf 7584211023) (lf 7584211023)) (lf 878296495806578716)) (node (node (lf 121508719730843) (lf 119860995244116) (lf 121508719730843) (lf 121508719730843)) (node (lf 128657491845314) (lf 945863679390810132) (lf 128657491845314) (lf 128657491845314)) (lf 13872528070710259417144) (lf 1080971125167358006)) (node (node (lf 102815948431499) (lf 122606955348004) (lf 102815948431499) (lf 102815948431499)) (node (lf 16577650887) (lf 1098986069003108388) (lf 16577650887) (lf 16577650887)) (lf 3219847) (lf 92368640737296)) (node (node (lf 837769598262853778) (lf 122608834625592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 876645) (lf 1098992666072973360) (lf 876645) (lf 876645)) (lf 3490139) (lf 138548935098396))))) (node (node (node (node (node (lf 90119) (lf 774711499716657192) (lf 90119) (lf 90119)) (node (lf 3825623077) (lf 134155384815672) (lf 3825623077) (lf 3825623077)) (node (lf 1990885) (lf 120953527566384) (lf 1990885) (lf 1990885)) (lf 3440993)) (node (node (lf 6346382602072256233604) (lf 94563235069996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 499741) (lf 990868890009862156) (lf 499741) (lf 499741)) (lf 16175194287) (lf 1080971123422527516)) (node (node (lf 990895282651873420) (lf 119861129461846) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 100949364644900102929432590) (lf 990900775847247892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056315) (lf 13087752250)) (node (node (lf 8633913990596238000266) (lf 12818251812) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 2040023) (lf 111057922768932) (lf 2040023) (lf 2040023)) (lf 3375377) (lf 94567664025616))) (node (node (node (lf 1597587) (lf 8264961092519480180776) (lf 1597587) (lf 1597587)) (node (lf 7852236837) (lf 1098987173548294214) (lf 7852236837) (lf 7852236837)) (node (lf 7047258181) (lf 882808885621522488) (lf 7047258181) (lf 7047258181)) (lf 3441009)) (node (node (lf 1187857) (lf 8855446056262632734764) (lf 1187857) (lf 1187857)) (node (lf 1564847) (lf 3758391316) (lf 1564847) (lf 1564847)) (lf 17181843664) (lf 954870334661230632)) (node (node (lf 270353) (lf 1080980466318344270) (lf 270353) (lf 270353)) (node (lf 16107839632) (lf 846767993437601828) (lf 16107839632) (lf 16107839632)) (lf 1153060609606975708) (lf 1335374)) (node (node (lf 33538393350157) (lf 134155384815652) (lf 33538393350157) (lf 33538393350157)) (node (lf 9224371956382669815962) (lf 882796793409601574) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424553) (lf 9150368766067990708240))) (node (node (node (lf 13355835527) (lf 131952670539816) (lf 13355835527) (lf 13355835527)) (node (lf 8120639543) (lf 120959097700444) (lf 8120639543) (lf 8120639543)) (node (lf 16577781959) (lf 114356457701432) (lf 16577781959) (lf 16577781959)) (lf 3441021)) (node (node (lf 115460667555987) (lf 102266795671606) (lf 115460667555987) (lf 115460667555987)) (node (lf 1728707) (lf 111055640854548) (lf 1728707) (lf 1728707)) (lf 139104933028083) (lf 963877534184423468)) (node (node (lf 96218610196615) (lf 122606686879764) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929188018558074372242) (lf 114354578391076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2105535) (lf 123156241842254)) (node (node (lf 11142328842871013425166) (lf 105015306240048) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 139103053766813) (lf 846774590507466800) (lf 139103053766813) (lf 139103053766813)) (lf 3506497) (lf 8855401004873196158992))) (node (node (node (lf 13624254603) (lf 95669054717996) (lf 13624254603) (lf 13624254603)) (node (lf 102816351084699) (lf 891789696731217932) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846250155) (lf 107759388131396) (lf 16846250155) (lf 16846250155)) (lf 89619861979152)) (node (node (lf 14698373275) (lf 16643981384) (lf 14698373275) (lf 14698373275)) (node (lf 126457193447558) (lf 6979780628) (lf 126457193447558) (lf 126457193447558)) (lf 7986667575) (lf 1008913530592428078)) (node (node (lf 57727649128485) (lf 122609640030228) (lf 57727649128485) (lf 57727649128485)) (node (lf 16443416787) (lf 7248216100) (lf 16443416787) (lf 16443416787)) (lf 8658034801) (lf 1080987068958376032)) (node (node (lf 7583703085) (lf 891817741525762098) (lf 7583703085) (lf 7583703085)) (node (lf 1827031) (lf 945863679390810160) (lf 1827031) (lf 1827031)) (lf 3490127) (lf 837755297430192156)))) (node (node (node (node (lf 1138821) (lf 7895981175048344272936) (lf 1138821) (lf 1138821)) (node (lf 4094058517) (lf 1004418178778546244) (lf 4094058517) (lf 4094058517)) (node (lf 1990887) (lf 846774590507515954) (lf 1990887) (lf 1990887)) (lf 3539297)) (node (node (lf 774704907278172292) (lf 11543363628) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8389107741) (lf 936825693676175372) (lf 8389107741) (lf 8389107741)) (lf 1974385) (lf 783718705078321192)) (node (node (lf 221207) (lf 123159932829786) (lf 221207) (lf 221207)) (node (lf 44535523123217) (lf 114356189265940) (lf 44535523123217) (lf 44535523123217)) (lf 16980599019) (lf 1080966176089964602)) (node (node (lf 33538393350187) (lf 122608700391460) (lf 33538393350187) (lf 33538393350187)) (node (lf 136354475983060) (lf 115455700910116) (lf 136354475983060) (lf 136354475983060)) (lf 3326229) (lf 8264916043329066860560))) (node (node (node (lf 4630618117) (lf 8264979106917989695528) (lf 4630618117) (lf 4630618117)) (node (lf 30239992635415) (lf 122609103339594) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315693605) (lf 891820483057057848) (lf 7315693605) (lf 7315693605)) (lf 3539313)) (node (node (lf 10035389090458612408334) (lf 1116988373153153070) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1441184869865881632) (lf 114354578292756) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 7718199347) (lf 1008913530189774888)) (node (node (lf 319523) (lf 122604941901836) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 93462246801444) (lf 1728595) (lf 1728595)) (lf 1139548161054572732) (lf 14362632278)) (node (node (lf 59927477723173) (lf 122606687420454) (lf 59927477723173) (lf 59927477723173)) (node (lf 53332555816989) (lf 846770192460939306) (lf 53332555816989) (lf 53332555816989)) (lf 3359031) (lf 9664266256))) (node (node (node (lf 1384583) (lf 1008898681950814248) (lf 1384583) (lf 1384583)) (node (lf 8120639529) (lf 12818677864) (lf 8120639529) (lf 8120639529)) (node (lf 66528037642281) (lf 120953259130936) (lf 66528037642281) (lf 66528037642281)) (lf 3408255)) (node (node (lf 1269787) (lf 123157516910646) (lf 1269787) (lf 1269787)) (node (lf 11953940565910645915652) (lf 6979715092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104933028053) (lf 1008913530458210348)) (node (node (lf 8486322024707362447522) (lf 14965669908) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132995625029) (lf 134148203610148) (lf 51132995625029) (lf 51132995625029)) (lf 2056383) (lf 136352529055822)) (node (node (lf 131403384938639) (lf 108864469516336) (lf 131403384938639) (lf 131403384938639)) (node (lf 1135030266232520916) (lf 108856349229104) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3195205) (lf 756690504137375772))) (node (node (node (lf 13624369291) (lf 8264925065921484406828) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150620029082) (lf 76973061996556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13429788193594314408036) (lf 936857581392625734) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 1008913528579162128)) (node (node (lf 33537050976269) (lf 1117024657037197384) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874311) (lf 909830483788398612) (lf 57729796874311) (lf 57729796874311)) (lf 16577650871) (lf 12215148598)) (node (node (lf 1384614) (lf 12818677780) (lf 1384614) (lf 1384614)) (node (lf 16443416773) (lf 103361072824356) (lf 16443416773) (lf 16443416773)) (lf 1056881) (lf 1117024662070427760)) (node (node (lf 1466419) (lf 122607492726834) (lf 1466419) (lf 1466419)) (node (lf 12986944728738600452128) (lf 1098986069003108400) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3359063) (lf 10469621788)))) (node (node (node (node (lf 1138823) (lf 783718698971414568) (lf 1138823) (lf 1138823)) (node (lf 7852154901) (lf 107764958199876) (lf 7852154901) (lf 7852154901)) (node (lf 1925315) (lf 9002857882564526833714) (lf 1925315) (lf 1925315)) (lf 3260771)) (node (node (lf 5301739535) (lf 123156845821996) (lf 5301739535) (lf 5301739535)) (node (lf 139100905906333) (lf 7674737324360576057356) (lf 139100905906333) (lf 139100905906333)) (lf 62129454063665) (lf 837761900606865448)) (node (node (lf 1564827) (lf 131956428636256) (lf 1564827) (lf 1564827)) (node (lf 62128917192777) (lf 1098993765584617492) (lf 62128917192777) (lf 62128917192777)) (lf 2072701) (lf 116561319460936)) (node (node (lf 24741897609229) (lf 122609103093796) (lf 24741897609229) (lf 24741897609229)) (node (lf 104576584825608357357961242) (lf 134148204101668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490079) (lf 6715398548333900709904))) (node (node (node (lf 1613957) (lf 1008898681950765096) (lf 1613957) (lf 1613957)) (node (lf 135801968418983) (lf 1004423677142073424) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443547845) (lf 1098986069003108408) (lf 16443547845) (lf 16443547845)) (lf 3424633)) (node (node (lf 14026940557) (lf 131953073193006) (lf 14026940557) (lf 14026940557)) (node (lf 1441222253261226016) (lf 1098969576328445972) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 16577880243) (lf 1134999476013858856)) (node (node (lf 1400995) (lf 860285394758287372) (lf 1400995) (lf 1400995)) (node (lf 102158438002440724053245970) (lf 936842186350477348) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1007735) (lf 15033720928)) (node (node (lf 103365704237196) (lf 860285396771553322) (lf 103365704237196) (lf 103365704237196)) (node (lf 68725987057749) (lf 936842186350592042) (lf 68725987057749) (lf 68725987057749)) (lf 3391803) (lf 116557896908816))) (node (node (node (lf 1384593) (lf 8855392010868080934952) (lf 1384593) (lf 1384593)) (node (lf 67623924949035) (lf 134153237332076) (lf 67623924949035) (lf 67623924949035)) (node (lf 108807751488355205487820840) (lf 103361341620284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 878296495001272336)) (node (node (lf 10537361555) (lf 116560715481146) (lf 10537361555) (lf 10537361555)) (node (lf 1026937276495052932) (lf 891810587452260372) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1135043461982863588) (lf 1135001675037114412)) (node (node (lf 1384489) (lf 14965735444) (lf 1384489) (lf 1384489)) (node (lf 46734814781461) (lf 891810587452260388) (lf 46734814781461) (lf 46734814781461)) (lf 1958111) (lf 1008923977362178134)) (node (node (lf 1071961176664227982) (lf 122609640030256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1135030266232471708) (lf 120952453529648) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3211591) (lf 9150341751067296202780))) (node (node (node (lf 9887652997285959254020) (lf 100067101294636) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 499771) (lf 7231889365801174908940) (lf 499771) (lf 499771)) (node (lf 13429788191944845590572) (lf 9003002008747719229510) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 756694358065217564)) (node (node (lf 85837127663781805736280076) (lf 16107044942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081278475) (lf 103361341259796) (lf 50033081278475) (lf 50033081278475)) (lf 13872528070710259515496) (lf 1008906383028650038)) (node (node (lf 102816082665643) (lf 105014500835364) (lf 102816082665643) (lf 102816082665643)) (node (lf 12618104422856248672278) (lf 936856480001851428) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17249050849) (lf 6346436645261274316816)) (node (node (lf 102816619585683) (lf 122608163455032) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101305041) (lf 990906273405468720) (lf 15101305041) (lf 15101305041)) (lf 3490135) (lf 123155772080156)))) (node (node (node (node (lf 1204363) (lf 819747495990444072) (lf 1204363) (lf 1204363)) (node (lf 3825508373) (lf 945864786217418822) (lf 3825508373) (lf 3825508373)) (node (lf 1597603) (lf 9002902918560800620594) (lf 1597603) (lf 1597603)) (lf 3228009)) (node (node (lf 11745239183) (lf 1008900880974069804) (lf 11745239183) (lf 11745239183)) (node (lf 1135011022429847708) (lf 9002947933666353479692) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 17181843694) (lf 11275624488)) (node (node (lf 122058542629006) (lf 138554572243056) (lf 122058542629006) (lf 122058542629006)) (node (lf 12396716473473078722576) (lf 134148204068884) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 139105067245757) (lf 131952334995528)) (node (node (lf 59926403964941) (lf 14966128676) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956933029675210) (lf 91266444820518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227941) (lf 7822203192758487072784))) (node (node (node (lf 1171591) (lf 116559507521576) (lf 1171591) (lf 1171591)) (node (lf 1107989974220161190) (lf 1004423677276291154) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047274535) (lf 1098987168514752568) (lf 7047274535) (lf 7047274535)) (lf 3187075)) (node (node (lf 5570453523) (lf 8855401021365870575662) (lf 5570453523) (lf 5570453523)) (node (lf 680003) (lf 3758489620) (lf 680003) (lf 680003)) (lf 2007157) (lf 837764099630121004)) (node (node (lf 1368103) (lf 122604942622732) (lf 1368103) (lf 1368103)) (node (lf 120410819158163) (lf 97859890708516) (lf 120410819158163) (lf 120410819158163)) (lf 2105595) (lf 16912769148)) (node (node (lf 1433647) (lf 1004418177033715754) (lf 1433647) (lf 1433647)) (node (lf 139103322218715) (lf 891806191956049962) (lf 139103322218715) (lf 139103322218715)) (lf 3375425) (lf 131951059927056))) (node (node (node (lf 5033517067) (lf 9298167911833444024360) (lf 5033517067) (lf 5033517067)) (node (lf 103916399648939) (lf 765688905285795852) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315742763) (lf 9002947964452679057476) (lf 7315742763) (lf 7315742763)) (lf 837759150552727568)) (node (node (lf 12550627475) (lf 639048) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 107756703383572) (lf 47834057990151) (lf 47834057990151)) (lf 1135043461982748884) (lf 11678277678)) (node (node (lf 31339370061863) (lf 122608700391444) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045589) (lf 103358120001572) (lf 64327672045589) (lf 64327672045589)) (lf 2105473) (lf 1135024766928781398)) (node (node (lf 3288719377) (lf 134153237332016) (lf 3288719377) (lf 3288719377)) (node (lf 778327) (lf 936852081955274800) (lf 778327) (lf 778327)) (lf 3244363) (lf 7822194192156302082076))) (node (node (node (lf 86321394720901) (lf 837764093523214380) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094124061) (lf 76969572433932) (lf 4094124061) (lf 4094124061)) (node (lf 7584210991) (lf 1098992666073202768) (lf 7584210991) (lf 7584210991)) (lf 819744752848519196)) (node (node (lf 121508719730829) (lf 123159530176596) (lf 121508719730829) (lf 121508719730829)) (node (lf 119860392116362) (lf 990899676335603732) (lf 119860392116362) (lf 119860392116362)) (lf 13872528070710125199416) (lf 1116999922186387510)) (node (node (lf 129205167038635) (lf 12818186276) (lf 129205167038635) (lf 129205167038635)) (node (lf 1108007568553951430) (lf 936857579513495588) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3285391) (lf 8855193839290336739344)) (node (node (lf 1089973376620322978) (lf 122609640030264) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 942187) (lf 990907372917112880) (lf 942187) (lf 942187)) (lf 3539291) (lf 9150666010240467468316))))))
set_option maxRecDepth 524288 in
private def p18166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1812328cc17015d193e2e3860b19f9193601f811e8017002c2cb4113822618622c6c0ad09321634317464b86aa2b0a322c48703a5190e06284bb040518fe09a8ce2839f0a9c0e741fb854a07ea0eac13503a917c627185f087e315a41f8463987ca33d2318c3dd19e518ae2878ca68c1b06bc5304601857233122fec5711959172e2b98ca482eb10a464b4131826205d21f9c3db07e5050e097814285f30af417c42cb85720b2a164c2b905910b3e15c82ce866f0afc19b433b857e0cea2c0c5cb0b0117262e585c88b77172c2dd458d8b961632089c60d0225164e30685928bcf18342f345bd8c1a17f22c5c60d0b15168e2de85a28b0b16f42c2400b8c02002a314c62b0c51179631585e48bb318ac2ec45f38c7217ca30dc6450c8517ee32285fa8b6f19142db46178c9a185a2fcc64d0bf117be32685ee8bc319342f045b58c9a16d22d7c64d0b5d17a631885e88bbf18c42ef45838c62160a308c63f0c2117ae31f85ea8a7b193c29e46198ca214f230bc64b0a79100630b84008c2b185420046138c261002308c6110801166630d84008b2f186420041138b2e044a2c0c5990225002e2c0800a872f0f741cb437587be0dd21bbc3df06ed0de61ef8378860f0f8418342fb857a0bea19cc2bf067134161ed83f087db0f6c1f643ef87b60fba67ec12b19f933c61518cf088f30f9423c4cdd826a337216cc2c105b1335e1518cd6995715c46554067858a019a65ac4bb196914c615c85309923010c6484cb3858a32ca253c2a7094d30561e38c1483a70a9c0e941d9854e07620c0c1370301061609b8184830704dc0c1439f87ca0e7a169c2c105a50b4616082d085ff0b1417f42fd858a0bf211ec2a5047908fe152823e86870b1c1a14273854609ca136c2a304d909ae151826a82a704d40a9414f826a053a0aac13502a9061e09b818683fb04e40fe4201827208021a5c2c706950d161638344829b04d40a6437f87ce0dfa11dc2a5047507fe09c81fe840704e41014189826e0622174c2c305d10b9e16182e685c70b0c17142e585860b92180c2c506010c0e162830286930b1c1a443a787ca0e9a1d1c3e507450e861f283a0874b0f941d243fb87c60fea66fc2c31a09336e1638cda99a304dc668441f883e337a651c1391945177615285dc83ab05340a9844503a9169e31c85a68bef18342fb45b38c7216ca683c487093d073e2ae81cf023d3416024844b05d1340e05180a100510b3615c82cc9a03104400e815099ff0a94274823a99fb0f6c2b883f099f709ec67d4347858e0d1a67dc3b919c133e6153809f094d33de1ac8c6099eb039404d811e8be315a41ef8cf3066217e42fd864d0c8a180c2f883f1021a0dda07ac569077233ac092860f01ea16562e5859499c304ac6704cf381aa1434198839699e3144c13643f587b60fd2677c4850906108211cc2a5047133b630386378c7218da675c3db024a0ee41f84ce9963631941ab8c82868f12ec1a34ce781b201f40804ce592ea29141ab8a1a98072fbc569835718050d1e062834699c715d46538cd9084133861ed857107e232bc15a4cdf882200740a9426f854609ba66ec04102a5336e1f283e70685336622484450ab929860d481b314c1335e289826e994f15d46534cd5858e0d1a138c2a304e1334e151851304e133462348071030d333e04180b883af0a9c0eb4ccd833a2a2a665c48b09121082664c911123e0eb448b4cc7805e331621682ce8ba718042e94cc38a4a0db426c4cc18baa163e2de858e981f112c6074cbf819203d265ec09f017132ee2b282b299730b0c1f382e8996f225c236891a996b03141a541fb805207ec11d406780ce0bfa2d5c02901ae047a2c8c64d0b5502463228590811b0234007809082a304d40a84cb380ce0c02607c135181d32c61ed812b19560fcc657c5c70c1718343054cad848a32ae09582b69953143406a825a994f120c2ae4ca5899e14aa651c4bb018a0802650c4870945327e05b8088993b144c2ae4c9b8aea149a64cc5ed0b3d325e0b3818d02793246204840305cd314622e84728c47099408f461d88ee17442f6c6310c451776277823a8bb704f422884728a6310c40188361059d129e24381d688f314441d14475858a14c21fec47907fa11d2250c4a10a86129a298c46900e20c02297c2a703a90016297853f0a61000e002800318a1175e31f85da8b5318fc2d4457f8bae1772170c57f0bd900060028001087a0b822bec57d0c39175e2be85d698a3117417c41d1854e074216bc2c105ad169631f85a485ab0b0416a4c178c1216263158588982b144406e83a2981f01240a944df8b6a19343204053809a014c01444d989be101c26c482984960904124882896bb29f453981b1176929f60d281a3031a29f25a8ca61169a067c5964a71972e2d3c0d58a70951b06c40d28a8c8423125c24a8c50827b04b409e420b826a103c0fc8154840b08145a8820b16e6081c60b420584220874102821916b92d4e39a83310e61082e105822116a51ba664886e903be19ca5a8cc0f04233054108822716a130565b4820d1829303e5af8c0f042a30b2649cc93192a238c18e87ae992b0c5c18688f49927245c3df831911c932460f081ed0cb1323e37081e10e7532360f081ed0f4d0b6601c82d8991706cc0d4819d14e532260ce81a9035e2cb2643c12b0565) (ReplayFast.packedGroup 6 0x10c621984310856285a219c2a3054a234c21689a914ad05d60f78175086a10cc30f417582ea25ac115895d14a5271600b808a9373004400f808892bb0a8c15289a891a707bc30f417582ea0a8c15288d3135225ca0bac95d006604cc21f82a3054a0a9c11581fd03fe007c2548415096a06244e289b902ea277a4dcc2b9026604bc2cd861108be295a4aec1ef0c3e08ac4ae49b3836204f24cac39305f515fe64c8472800710f424882ef08b1000618280030afe00024c8c43d08b125162598cd491df0dbc16b48d3844208ac4aa48c78b42174c16745db86ce3352099cd990266176c21484271319176e5098435133904ce6cc8133128916660ef880083eb091446941338266231c2cc81f5133a08544f641f59b16176c4c889a105da07d22edc8c71b160a9415382150066279c4f882ed008205340ab89b3027a06944e34599931a08544f241f5897e15642a38555093e25fc4c38505092613d44774133826607d42ed8d8b05460a9415385990c3e231c4c189f1006626542068041029a055c4d9813d031606646c649b382ae10f42ce857d08b2124c4e34995854a0a9c6cb48c785460a9415381ff03fa103c00c81548b330a8c15285988c3f0a8c152861e8bb70a8c15285db0c3f28644d489e48bb7362c15182a505da16664f389a9144d07d615182a514a626a44f641338266284c0fa899c8a9f01940c442f581fe06e20fac033149e15642a38d7f02ae127c4ed81a5027a16842e986010596362c51182eb14720c8c1fb8a4706ba25aa099c61f026607ce10389f8826704cc1038a02826707cc0fa8d9b0266117c10389b8826704cc25484af05e907d6019854f1b1628740fa8d7f05da055c4e942f585ea055c6bf4471827a16842e982ca85eb00cc2a78d8b054a0a9c0208155080610344ca813d0b42167c2ce85d30bda15f417a8493139e0bb416542f588b2115c23882ed09e6145c5138a1f06ce1352099c0330572153c09982a30b32168c6bf8157027a081c0c5819903ea33444dc41f380660ae42a7813305ea11740fa81f30b2e166430a85d30b4617b42ed82ca8a9f0a94153843b1b2d07d62a782a30ab20a94153818b132a10342358155002e06020f9c2a3054a07d40f988c6932b0a8c153818b034a06640c189b28c3f362c2ac8547054e26344c889a105da35fc21e8157093e25fc24984590c3e17b46ce899508ba22dc0ed84729b3b366c4bd845f032611ca6cdc2a3054e11a4038818893a704f42ce89d30afa124c22c4d99928a360415382a50806365e02081549b2b077c4594d9380220b5a6c8c79b03c21efa6c7c5f706f136360c189b69b170a94153844b009205526c4c0170111361e1bd82e292ef0a8c1538d86928b25144bb49b1884a124c23949a9896a07fa03bc05b00ed160e2c1859e928b26c44d482131289361e03281809b0b10dc1684d83886e0dbc16849b185460a940ff84b5128a08ac4d84d81806e0b526bfc2a5054e35f6020814c99770a2465d4d7b8a16185a056c56f024e07b40564d279a4e04f21a0c40f05ce0d026b9c137026a074a1a0c34106fd12e62bc849e896f12e425b4c4995c631241158b608beb092c2618c4882f300a468181788bcb15042a8849e8a6b025c2fa85ef0bca180c18385351ae535e60738515074529862b18a60813b026c04e802881b3036406b8d7780a2012c014458b8b160ada669c29319a535d62b88d7382520c641fa4d7189ce033411a45b98b6616e26b7c3ad12252a2654481b103562d2a544ca89034a29b2605cb931816068c5504cb7996e245a6b6c4e309f1030e061811e972306ac5c84d6b8546036c08f4d6981b609c26b3c38905ad359629f84a29a5b03346964d63861212826b0c91d062e239a66bc0db19ad357e06983b3197d34f606d8d3c8b1b15b4094858c8297028c0a581d69a4b04a469280ae9abb00d40434d599ab203840fe4d59994635640ff4d5b864e0fea6acc4b90745355e2f286089aab07c46544a619a0a298428d4d539a06075a1d0c2c7058a0e82696c4e70465178e69685e28b2b038408f40f78b2a03da0bcc1790a5d35462da825b03de08ea1cbc0d3072d353e0a281d30aa208f22c2c5850ba9353601b82d29a970a2c2c94cf3825633ca6a4c09b0171351e202841509b534fe0be8d3e9a8b17cc30345fb8bf618122c9c2b501ee164c2e3458d88fa025c2c64d138aee344a6a1c5751941350668f85ef0c060fd269fc1f7005134f60bb8cd29a6703446994d3b81ae03640144d33850634ca312c5410a9214b223bc07708ee161431244b7896e157269cc57d0b3934de1478565056934d61dd856307e534ce285825c9a6310dc16b4d2f8c3617022ecc5d90c1134b62f983789a5700e41694d2983a2075c24481869a4f168c2ea4d25982e0fd20bdc17b08d5348e04c83069a4314541d34081810201ec0144d1f85ba139c06683789a3b077c04a80ad856a162c056464982ee14ba2cac5950c9129ee0d88a7a9a37024c08f4d19831206ea68bc09f199d345602081509a270f2c1fd43a581ba0e92688c1231a1934266848d0f8b8e182c1fa4d0d8ade0ad22c5c58b0b8d342e04f852e9a1315c415a4cf5813e3292679c571056a32bc1f94ce38c52126a662c47d05ba0c1a317c5c90c5d32b63268058994f034c2848331072d3296243852e992f12040e34a618c36)) (q (ReplayFast.packedGroup 6 0x11bc22a83e707ca0d8467282c7196a084c4fa446f88aa11bc4c78361134d11be237834d13422662237c45506ae263a22ac34d1a990b6621b82d8857f00e44a882bf132510ee01a8065193d0da642d830b10a104be01c843f087a04bc15fc21f057d0b2626782a0857f0f9c4fe8cdf135504be1f3858e817f01940c2405f869e256201cc971001624bc1f284ad007225d41b48597001e250c214812d0876002c49782bd0c2a17b409782bf12be02fc02f896912ca1464248846e825f250c0968039001e10a4005892f025e017c4b2412f8b2e10ec4ba8369057a18542f686130afa124422a846f059214644af80bf12d100e6005892f001e04bc15f8039086e257a097c00f128610a423b8437025e257a2cbc45d08be258c1ea894a80730afc01c44779286002c497800f08ee00e64af803911dd12b6033896288ef10a4097c033059617542d1812f027a11ce0d2894e859318542cb85ed0ba611bc26082c886d30f9c1f284ab095a259c4ca89528697124c49a433594620e4c521433386ce2682005c00b12850b7e1b489a08017002c4b842bf92a20bb44b0400b91d6117c02d847707aa193c239802d001e10a4096807303760f941a582ff05fa275c00b840d1972274421e82bf07ce0f9444a888f11260cd416f8333001523ae23b83d508e626d2327c1b1032e270a239c00f0c22167c2f681a3085211dc1ea85570a8a0f8c24f894b12e2117c239861d86462592308c02d0852068c0b3813c8c030c8c51445d7885204f22e6c4e50c2d000617780008b1f10fc21e897919be264a2c2c12b0ae2193c15b447792c611dc02f800f12ca0c1417788de88ef25444b0443b87ce10fc21e894719be2582203c7fb075e246217cc313012e349217bc3e307ca0ecc1dc890e825f059c4a740f38362250a03bc0770b0a1802065c3e500cd02fe1b5892680bf155c2a283e3093e0c8a02ecced09f9003e4b68407142a0174524812f14820d3c0078a2f0726294422e8031017a18042e685d50bae17ac2c7896f05f602fc065893d00be27bc07580f3138228340da861c825f0f9c1f282c7196a27bc4b68213133d01764b6805d06da2954115899e80bb155c2a283e707ca017451d849d08ee248c17b812f14820b1c65a89a113de295410b896c825f29442038a1511da0ccc09785cd0c0200c44b6412f94a2101c50a842d001e28bc22e82bd07ce175c17c8305144a337c02189af197204bc21d861085ef11dc0078a2f07c60bdc475892488ef101c50a89e512d901761848a51080e2854476854d0a8a0f8c1f283cf07a203ac02e893d01fe25b4294803113ca268430088fd1482175419a897680bb0f941f183d1079e0ea45288407142a10b40078a2f08ba01740178477036606ac4b689e519e623fa203c4071a99249e2a6854507c60f941e783d101fe14a2475c927062e23aa491c3e512460f8c49485570a8a28ec24e892a880f101c5208d8314aa003c5178a510a9a15141f2836b1492149c1c985191229101e1b283e507ce0d1466d84071b2525461f3898c92570c44495451786da2542007c00f14820d2e1f383e505fe0bf400f84150695003e1f2800f00ce24f2007c00f12d911de28b8a5101d611da4a8c3e307ca0f3a1eac3e5057701c44a840ef896a080a007ca5101de0aec50a83d513d60dac00749eb94aa01cc2a685450232292408185270a321ff21eac36f001d0aee01580bd057e0d5c4f18cc681df0f8c1f280eb01e203bc5248a0d0576295429283d4857703c452480eb06b227c40788a4901d60f8c1f283d1057627aa4f8c3e307ca145c1ea400f87ca0bfc17e800f080a0b5a4f6c63709f927ae1b58a14939f07b44e749e787ce0f944ca461d84be0a62167c0331a4e0b3a15dc3e500ce0bf423a82ff127a116c20689c1002e294465c819f144a0aec216861d198d24361f383e5120e0eb448649e39982032a476c8ed13b7155c2a2849e91db0f8c1f3890913c60f9c47683e313b527961b0835714aa268452049e387ce242a4edc3231475274e14b852c939f15bc23e8127062a26de4db82b691db0c4418b88ec936f338c2e249a59a5e146a4d0c4b319b526561638cb4931b010c17249838a2a039c13843f1826a05ba1edc3db076e13041f88ced09f125ee2ba8c9c8bb7030c2ed49778b1e032a01ec03d028525be02e899492d716dc12d45118a220e7a4acc39311f925560c2840d02a125462348302800710940018d390279252614b81bc92830fdc1914937852206f203ac05d00e924b61e780dd07ad11ce248847291a7097c10144af89de0dfa218c159027907ce2188175095e07cc4f248c7803e022a257c8d3086205d42578937042624b2257c4af118e25441ae836113d625044f948c78426081c4aa45938246164a257c8c7095e25244638213136d231e0da8976895f12bc4b7821313e112be21a803303322564463896a817f02fc257496b886a00cc099813d02ba25aa4acc199042610d40198133059e17542d1813d02ba27b24a0c2a301fe149414e44af895e0ce2469c43102ea234c4f1821312b1234e2188175041a08944a8461f8ad613e4298c2b70953172431e443182ea261c4a08209130505d60ba8431131a0a8c15282a703fa07fc00f89410952105425a8189134a25ec4d0845f0a620ae4099812f0b2e10fc4ce45318ba614c2219c5a50285) (ReplayFast.packedGroup 6 0x23ac556461182220c1a02dc7a513f2016a09dc9eb103a28640ee8870807b04ec02b803c8b3b0c2c50b458784ce047a27ac311111d1236060811e88470a1c50a421184ea14a202dc79103be21c201ec861027608442028403091a00f453e81cb02dd00f619388610276084430885870f22222c450830f02de100c4cf888b080a12340df81570846072c0a2887b09ea25e42cd859d0b5216942be805b007a2edc4528bbc89eb150c2a88a9715362a3c1768a93086e141454f84f5115118462c38791111622841878157064e1842452c247087a115a308c423080631ec54e8611133e1674637857d087a0bb422b8c5d086e280201ec405080612344cf81bf18da016c5e081cb007a2eaa2c3c1e713e110ce219859a892b2a8454a82ed153111c601984708423084452b81e7042301cc23d82110f22222c09388a1012e0c3c05585870b121784304830705ba22941c28d75114d084643083270421110609483f5182e02aa01ec44100790846108821f092928be0f68782943b12fc27f4a0d8182294a4f5c81d1432204a2c1c583027904ee4e888610276274407ac1e7108d032606480f4935706840d281a315211dfe3bf89eb102607a43c8486190c2015c5068861064e1e940b781cb15b60104202840315ae294417382ef16fd014e06f805290c328344d588610ab2155c3bf881d013e297c0c84861935628342ac85570efe207405b80b1165e2184513499582d6057c5954861880a265456b8adb10c210dc59e82f114dd218656d85430aa214144308a2f09ea2872597c5590aae2d9c0c98b2f14bf2654513ca27023d08461088c47092631123d2c1e70f4921860f188608323297c0c8436b86d60b4a556cb85155a085c5ab4b3d967a2dea5bfcb3503262e0a528c1e714a128a65bf898105da28a40d58a6496ff299c0d58b828eff079c3bf4b75971606ac5344b3d83262cca59cc1e7167120760f3881c94df079c5374b3983b622b258ec0e704e52b6e56d8b92903b078c0ed881c962301240a84a6f83c620e21b4c3691071064659d819114dd2b6e0c98b38943b064c59e40a18142287252fc1ab0326297a56bcb8b151206ac0e580bf14d12a265c58193166d295e0f287be87b713941ed4a559aae0fd2513c115144e0742529c261040529460f287b28f4b07940ed87a48eff07940f1877e892b294424b8495163929465888493161d293e2b084c309f12836506889894930e341914a0d941a26aa51dc24b048221f2514cb9317060bb45bd4a0d941a28a402b8a3b04960e345014a0d945227ac50c809f0aae150c2a8824b141a1414266829b1ad60a82520ca49092a2902524cb93092e2e2a523c5b31ae128ee649832b147629062498b889477324c1958b8a947307844334a3583da015c3c24a2f972613d45cb4a2996ce124c5b24a239016288c40345d98bb20fd211ac6330c7a16bc2e48235021a0aca513c26500da34a2512c265030d288e16e880e943f0acc4f6c9ed0b85287603281d094370b741bc4a1983c207ac4004a178256284a50accfd195e2562509c5711a1e2562506c1eb1029280e0f687929403311c27a8c7e93f307840f68780935726ac4fc405d80ba0fd24fccb6f05522d924f9c145047927c60f6878693df139427e49eb83da07ac3bb49e599da0fd24e8c89903d620224e5c09f03a1270e1448874935710144e18493135606a40c981a716be2cc4032816b030a072c0b7884690c3079c43049c396e20aa45b349c1902620542268806936b019404549b38a52220644e8281110126be05b8035011526ae2498898933f010c17341a7933e06a40d38a6e933f298c0d58b70932b101420181cb02a2005c0c2499380da06122edc3330bb505e66b981789317152c6b241fb883607ea1f7c3ab07dd1166016845887b715841ed4535861e14d24c0ca891815163618a858c92f7049c68e4979805a26ca4bbc2a312f525be1868cc492db0ecc653405b833e016a4b2c2931a7925860918d3692bf049469a42b98572331a4acc571190d254e1f28c14929f045405c494b85de0bc45ba494783b60774345493d907a0c4c422405b80b6117c09849359a52060219ec3c5067908ce272823292570194030852e87e70fcc6ab8306867b0cf4494c0dd07450d0600c8340924f110c1734925808e047a491c9230f7a0c3c47a492386320c2c3da47c58f8a0c6418b87be8f8b1ef418d89168293052411e47b187ea1f1468283b70f611f161858d05076e1f12477c2ed05e22dfa21fc43f05da0bac63e443f98f20bc46384143887e050a476c8ed042608ac61148ed9626085456c48eb91d608541098b0a91d72b5c1158c1e8c9f193c612822b15b5193e10a8213163d18e6099815d02b62802309c1250ae2352a2fdc5711961175603281868b9f150c2a585268b2b18e46bb83e50b290fbe31885fb07dd168e0f381ed0f1d165e2b48d6c8b1f08ac10b8984895b0f9c1f283af120d11de1f387f2825f04bc6c1898f08ee00e222cc1b10005115610d898a857f0c8c51a412f807204bc4d1821f140904be09782bf02d205ac4c042bf9396059c4c4412f857e0bb4213812f08aa00e401882cd0b9e15f422c84931302087c4e5445588aa00e223bc22b043e281c10f8d8313f511be0bb8cd288ab11542378477043e27ec1a689a106ae27fa23bc46f08aa11dc1158a1a88ef))) (q (q (ReplayFast.packedGroup 6 0x167436785cf02220e1417185a30daa08ec0f281db0db21e743d0842105ba12d41258789187d168e1c28487022207940ed86bb0ad61e5c3ce87a109ca168c2f786331ada1e262438389098a1e7a3c0c4e30c811b3e1f9859d890e07e402b85cf03b61b3c5c281e50f3a0a14125859c8ef306340d081a517711b660f286588d9f07943d146bb83ca091c3cb46b9840608fa33ec2850b3918fe08a82728bc712fc27d45cf83b607943d344e788c6060a24aca2903461252197c193166108460f381e30d6507e627381f910de0e3410880570f0108460fc886f0aa2150c1c5850509ce0cbc25a84c700ae33fc33e86cf0f520904108432f90de015c1974529850e357a197c7950fb1082e18582dd0b9e0fd20fcc4e70db207e41c4852900ae1f640fc83810aa214a4273854b0a861e043c785e3065e08f40a4823b0f2a092c10584b5142e09d44d945cf9aae348a197c4e7065e173a2f1c31916ad006e00d82e6865f1e5419782108b9f1e340ef886c8a531f6427387b10a5218fc2f185ce8c7f0e040fc45298a5229f22e7c4e70b9e1214241803d0d720cbc35d45e38aa2139c2428d150479173e40781dd10d913e604c830b0bc507e644d81f900ae1de20fcc4e703f21e3c36784c5070a173c12584f88b9f1f643bc81f909ce1b3c262824b0aa208ec0a4823d09ce00f42a185cf07f61e5410584b510e60f2c31f88688b9f154411d8149047a139c1fb8795041612d42e7887289f315ac10884e509f218ec2fb878914a6077c2d1886c8f131e242d1878c8f07048c14382b28ef307e43ec84e707e6166221fc43f114907e60fc84e70db31e4c02b8aac8d77218c0ee88028d731aec21089470d711aee35d81dd0d1907e644b824b10de2244262856902561ea40fc8a8f07ea181c31b84f909ca21da108c86303be1e0a0fcc7d9090a120c01e8551047607e402b812b0a96150c3ca84b50ef2084450941f989b21b640fc887290eb04a418983f490df139c56b4869853230b23ecc86911311ea61db8ab08847092c2114795890a120c273803d0f521e540ef86b88f2b121424184e7007a1ea4677878b83be1aea367c86b03be1e2a33eca190f2918fe3ec82750906152c437863f050e19f231fc5590a96155c2a88cef0c7e1b3a3ecc28704ee1f62439c29b110230b2437c1f904da264c13746d98dae1b64210486989ce28e2409c27d142d09fe068827f197d1b5609a86cf827208fa320cd7b0a160a0c27ac6410a35139e24384e711310cbe0958571048e0fd4197860689cf139c1c684f489cf226c27384f5110a159c2a8888f13e60e1443b889309ca2d6c36745a3819a286a197c637065e12fc6b644f589ce13d402b85a28d9f113444f44f589ea015c27344f58daa13d4273855103da04ac43086070be6204c4f983870d9d204e36a84f50256218430386370ada139c2a88a03089a227c4f98a2e8dab28d427346d382720b1c25d84208d9f1e243c18d1f0f191b364448311110d14ce36986d5084113fe36686cf0841139e24389d0865f139c066854b0aa217cc2d9832e897b1134229881286ef04dc09a89ca865f0ddc696832f03de12f227dc4ff0a6613ea3d4c6570caa1082088c1db170900f601e848710d204443d481db09420c8445a4869807a121c3d4886583b607943cd47a982221ea401e84a10642225a3d8caa110211e4e3c981df10e51ea63c3803d090e297a3c7c86503be1e123c0ca010f1d14de5958a8887e70c842504111807a358c0888057007a121c3c0824d83b62b6a088c78103b607940958571049a00f4243854308f615443ce87a70a0a12fc26684d1070e0a145c287a90f3e1ec43d083b70c0e0b7453085f307e614dc0884781807a121c5498b95025615c4126803d090e150c23d85510f02077c3c987890132141426684d1070e1e543c5878510de1e323c0c54308f6154443988690f02025c28284cd09a20e1c43a886b10ca21b4437c3b705ba0fca126c03d090e21ec12681e30a530fa454b81dd10dd093643d81e3007a121c43d824d0ad2152c2a18a9708a607740958a1707ea09d44e186070c6e2874294487b90f6076c5bb8b9580ae20225bfc0a5023d21ee01e848716fe092c43d88ab061622c25c2c1e50f312dfe01e84871002015c5bbc03d16cf12841f4832496b718ec16e80cd1b1d2d5e3c4830b0f091de63bc8786967b01a40c24b2b834a2caa437c869061621ba597c0990bc703342f14b2b978606345c54adb83c620622f1c2dd09ce178a56bca9310112ac61448a14955b20540ee8872954307744374a8f910a2a3c44b4a9f988a30e41768c3095370a242ce443f887e31a41778c5a952f07744324a9383ba219a547c30b111d29f6405830b100d064653e819094bf077c4334a5383be21a250cc1df10e928060ef886e93f30c9425047798626223a3bbc01f003202922ccc5990eee078c0ee87808eef16643bb81db0ef116660f481e50b3127be1f4893c8143028469447a5863a1e924f5c14502dd1e9618887888c9f193c3d289eb172923b64768b8d155e085c5ac49eb842e08ac5ad48ef85d62de22f1c5e3060d04460888a1a91d722845c448a787760a3c50a489f848e27ba27ac4f511120c3444f48a5887e317a450c8ef16ed21ee1428a1690e30b7427183788c6b186c31a48618ada0fd21f6c56d07d91e963278ab08f23) (ReplayFast.packedGroup 6 0x325a2c5c487097102be093858b015d298e27489f28f0707b43c14a5f8af612922cbc56d14bd14c62b4824b0a62165a530c53b0935297e094831d07e9295e08189c380e607ca4c9c993138605a40b18b2294a7111c2ae4a5199be1b3c0eb4a399ae600a4681804103ad05660ac81651749076609a81d88c5b049c15a462787620cc4641424d88fa159c226849b0c4e18b42f9824c9427284c58745e7960a31cc1ae8c58849b179c126434389660d0a3c2ca510f0a07b44454a35889a13f200dc413003522f645e8be918120d845664a2f86ba2f9a056c3150159264e5ec8993168128a60218058944f30045f58357159d27b64f682b685fb2fa45ff83571599042e23282fc80fb0434085807c943f0f340024a1d8a9614fc24f4a1b8ad61676095859c825f04bc0074a198af21292509cafb05da2c0a3f1ca9f0fc630d41758c3c9407057c0b58baa8be30eac2f84839832220e2216c435085913ae2408d22868313ac1a04979885e25e2500c4ef047927be2258b1093cb0a5466b49d397b22f341768bce93872e7c0ad8b4a903f207c4dcc24f048a232a4d9c83f0f3e23824c9c15d173126460f581e1103125ae6228ba302ba2d82462cbab02b62e22203c40712251f2e05b84a0836706cc3e5483996a220e45ae81971515208e4628823153a065c5c547638ec606c40cf8b328ec729dc0cc8a648eab1d6c3b183310ea906ce64581b314c6066453a41b3836206ca45fc8bf192a0c2c47b48ed818203a2456c043124d1ab635681eb03ba22b245fcc95122d22de0ee88b6913f010445f45d9913e176460148bd917a2b4c1ad8ac2917b0d7c1ae8bee907707740f588bc904723145e14445848e208a0a7c445029d207e41d8247103d1b36366888a918b23140cc8a7a918b29a40cf8b3691072054123880290732d440cc8b5c8367067c0d98b308c9720cc41b831110710a2e403828b0f9d126624c8d0c8c5f192c47244998c5e12623efc7df04f6220a461c1370371206e40d81e110ad0d5656f8ae906aa2b92402ccfb100910b6216842717252306214842f086a319a45fc44502a12296452836106ae3132452cc3706b230ca44fc89f1805017e5638acd1586017c565489f86b20d845f3481797f606645d84149889e0522356c81703c220e234bc37f071d19de35286ad0cee33ec34b479f88a6114448e44bb82721e7a062c4bb0189221e5ba81a5153a068c5ba4873968e06c45424195832a21ca43fc87f0b622fac1758bf290ff2f945f882ed17f106566448bb5032a2d32439cbaf17c206645a147e7875e23f23edc7db051609ec43f47db8fb609e43f347e3953e0bc41778c2e8f972a445dc819716e105262b58149056d1e8e06183448f432c541aa8afe8f0715bc15b4471886a11c2325c31111bd12662b784988bb3192c56545b185de0bc45f1459d9a1e32aa2c4c12b09f715c4684427182ee036c1488270846705dc14981b8836f01cc0db4089811232ea0bec56913ca165a031c063022213ec03181110376015c088806302fa15642ab81bd04ca162408f407d80fa08ca2c4c04f014913ee0dd85590aae118c0c485d900d2047a12dc233021e096a254c1bb04be06f20fdc4c1076e29820a4c4a909f502262548a4e80fb25ac2d8406380ae04442ab85510112018c042807d0b3a0fc40a48887014a10246b581fa812b19bc0ef86e68113025402b81110f4616243ce806380ae018c02a80888b13015c04a87a30f0607b43e58589070a1e843e3c4c30ac2049c1258cbb0f3312a46b6478380ae1efc02b81e10f351dd63198a4e8b13077c462444184961e0a055c12b07e9025604a805716cd0256439856900e6015c08885590aae1ba41f88775012a021403e87c7009e00a422080d71a3502563ba87c710e6092c3ba8799025221cc2b483f50c12162430785c900e602ac04a87830fc51e660f6877587e2015c37481110ab2155c3ba808500fa013c01480d716fd1dd6439824b00ae0fa444f8057025621cc2b483f50c1e17243ba805710e60fa43cc832d089a311244fc7c50f3116760b780410b39221e2a88149047602943cfc79f005121ee0b7804f02a921ce02b8b670f950316062834890df248c3d7486d89ca091c3c747c983be22e23e3c31d0f67077c45b47998f321eca3d0c7c90f8e1e823d1c86d0f451f260ef87c890db07b443647c983da22fa3d1c7a30f911f1e0f087c690db077c460479983c21e623e5c7cb191a077c46147cb991a1f2a3bac7830ee91e8e0f087a28f2b004c010808883f715440fd823b0f2a33ba434c00d1b11218e4dc82028c471ce431187288fb30bb44c8479185da1e423d8c2ed15bd1e9e06284ae8f3f15642ab848c8f3b152c2a183cb13a5014e07180528bb301b43c642f38bb20bca3cbc56b05651e5601382028f2712d4100478f8ad6287a3c6c463031107ee0a481fa8f1306ec0de829103111b6609b81ba8d9f110c17146bb89b623b2311c30b0e2516762ac854b0aae150c2ce446188c20c02308cc65190a0bb463b40638ab2155c030c06300c2047a2f7c9ef0ef907362ac85570396073451344e78ab2155c2738b3d0c45011e02382e6849b138c16e861106f10446088824d090e07e407ac1e301e90936088824d03f1173e036811e822304440fc85a383ce015c52b459d99b20552088c1f9007a154424384850906)) (q (ReplayFast.packedGroup 6 0xdc425f84ff8256092c0be43c387861442211c3af0845130e1768ac2840b2eb45a0819917b504360868771049615ac1c0875f09c60b0416183890ed61c940958751142e05f402e82290f622b82086c10d07020e2410284c30e7a0e0427184e50e32142427f860f0b920a2412589588a130c2c3a244c3821a0e041c482050e7a130c31d860b0c4613fe2b180aa846b0c2c3a742058ed21d5c508856107be08d410286330987092c527423589021d22102c2c5058e185c6bd85090e1904361028381071208d426184ff14221d5c38e8749149e18ec31e85f70b9221c40868cba89ff0a243118a1689871da43918a9b0e9d08d620d802704961bac12482410d6a28b437f42058512106c20484d707120b041638205046a18d427f81db0dce157c3754235840a044420d840909ae0e2426184ff03c6079411a44ff8836102420b841109fe157c29944c385820b1c31a4235846a285412582410d6a19d437f809f11b908d62b287690cde1abc508824b013e25a446e8a4f027e08d437c42058836102426b8389004e0b1416384c314ee1e2c101829d0409130e20d840909ae0b0416384c30c6b0ea41b844c399c21da43b08a110496130c52a8635149d1d46185875084171204105449b88a20c5c0f58a370935229e12788a68f170f143c54a1185860b1c27184e514211d1616182c70de612bc3a2470d8ec229dc3864a5f812e1ca252ac5090aca146a526c1190ab91b6e12286da886b0efc1c28b52859f10d41674a4b8d520b743514a3f88fa1ca251bc47d0e9d28d620d8027145b05146a7823902ee080a4c9c15913250efe1df851094431a6453b86aa8e070b14163870314ee1c6a508c6f9095e1d5a4ecc4af0de115b64ec87690ada1dba4ecc5670ad21d9a288c2c5058e14421e0c3c10f15268616e85351a3d0d6616082c30c220b0416389a118c20d6457f49a185860b1c4d082ed18e60d5c58349a199020d5c58c499b8a921a5a2f3c78b070a1c4c16082c3058e1cd4394873106620b742f34995870a1cc23c5c0dd0741195e3c5865703b619623c5c1e50f1525b60778643018211e22fcc403081e0ae227ac50912da158426085f909e913ae2758844902b15ec68342db849620520e9c04905b6074c67c84a11a0e15ec192495192a22e3c0b58b6292a3059c0b28c4a924f07a43db48b983d21ef235dc27d03f50b9e1bd898c83a70b6c153895100860124419898d05ce249c08a809f0806103c0e98cad002222e40bb8203070e0e141c0832b19261aea45cc04305b620cc04f877e9167268442347c58f8a20c2419c92703ad1ac62c38cfe8bc7256450a85c3075218dc2f1837085b70b6c4f7815885b70b6c2f4c9d90ef9157e1258a1489df092c50b4447888e08f2275c7d1114e212a223c44709de0b8a190c31110650b6e16d8763115a0bce1908a5e85b7157c3b185e905b622b425283090d6204ac2b884eb03ba22e417988aa89d720f440c8a5509d50bce22982f28eeb0e04171455f8ec617a42ba855f09420c246488d810d6204ac02182e7081e26344f782db07020dec1fa8a010eea135430188290bc20d5427588b28d6322d40ee884482b305644ca899a8bd30e1c4c642818bd20a02347c6b103c21a3a4ecc1df1031050e21a8142934307b43be48c183ca2022216c46108591ece0f581e90f7d10b623a81d2884b23042168b7b084a2de2165c4c7099a10820a1c0331a4e0b32098c7b30f7d001e0c98006805f00bc16540078382117c0a1800702611e6e0f481dd0f35266e0ac8b2502c22d924c8c80903d21e1a0acc16702b125be243806292d3027c0eb4597812e25bc6ab8596927715d4683460d84ea18340d081a68c1b18345a681ad151516e60fc849e8b5f13bc11f42818b5e2df20f8c28103e235542dc8d2c91bb05140eb48cd89d208f22fdc3b90bf522de2718a348b8b101420a84dc89fb159c2e185c50c6e18a453084fc914b159406983b50b2502b604b80ac8b9f100c20784dc84870a041214181830201a42e74355914a0d52458c0c5095d22062a8889f04791dd646688b1107a000e0ee80028ec7264445b8846851b2204146827911b9174e09b88390d8116be2f48c1b04262c022d0c40305d1076609b81d8891b0a942468cfe8aff34ec080414983d6052215cccef093d04f63b18bbb16f6065c54a40cb885e15fc4bc400b89022cba001c24502822e62000c99b0002254451040018b5e003c4ed800b019628b43ba83e3149600041918a3680030004001400b8b5e24ec09e8a110016360c1158a4c827b24ec0168775086a04f42d085d305720d344b48a4d134228fc1ab800a92d30d844b442b98572292a3baca4b034a27622d7c00f02ce2762219c4ab0671096e219813c8487090c0f884e50a16096c3ba407d848607c403e425b8b5e16d412d4a858b2e32bc3c144d1876218c21cbc3b3072d132626884c9084129f6153848b0ab90396041810681c3039407040f781ee146a53dc0e70a2a09ba070c0e1005129de0738d20924701bc181486f924621ba17dc45d05f510c621a843090df21bc471831311bd112e15284e90ab90126024844a918f00444634a758026008404545e98bd208ac10a8ad48897112c17345e99556085c5aa45d191c223c416e88fa89bf15842858d3309be146a18fc31f0bd217423ccc1270ad61e6415b4a698132) (q (ReplayFast.packedGroup 6 0x17415482c5058e07a43518387071a0e2c187809714961aa435786a70a6a26841fa86950c0613a42f083070a7614e41bc8375021e0cc46a88a2083df07bc33240d381a604361c6805c81a7034c0f782ad05561c4c02e810d192607ec0f6874d070e298c11a41fb8e26324c02e86690cde19cc1c38a6310c219ac0fd865c821b034c0f7810d00b9034e0f7805d0e261ba41058659070e0e343728095019235d430185e10dc6025c16e830708f6034a105c1ef055a0aac02e871303be0e1c1c6866b0cde082c33441ef855a0aac389805d00ae07bc1c3838d04221aa435186af04161a42108c05703de340402e88cd03ba1b6a0f7c05d071a188c02b805d04220e2c20d8027081207bc68589cb0aa2150c0fc841f0a0a33fc101823309b907be02b805d070e08441c5809f054e0ab415582a90e2605c413f82830d521a8c35786a70d320fd41f786070c061aac2f985b507ca347c34a8cff03de047c06782588507015c02e841b004e264c20f820319fd09fe16282c714ee05dc365868d0d861b1c19889508423027c153805d0046105c0c582110af233e467a813f083e061c27486b1025e141211ac6fd0ece35043ad41fb9a8a347a092c661024e15c40928714829315e42824125812e0c4c3288874821b121c069c3251431032618c871281571314125879880bb0524055805d05860b1416380d30e0e1a1453b83d1021a0dfc2a080c881a707ec055870713ca052402e841b004e0b0c163812481930ad406981fb01561c1c28981490e72017439680c90a5904360868149870a0b0416182c7046a1cc40a487290e260b7462c8c6b05e231d211ac729046a052602e81490e5908d6389823505ba1cc211ac1fb00ba0b0c16383f718e61cb415a83b3046907ee1e1873d03f609fc39c874105060ad605582c5058e1c1c53b873485070f0c1db827f0722106c204805d09aa0b041618713079e184213fc3c30836102402e84d50e7a0b04161871304fe1d04260843e84ff1c4c1e1841b0812017426a80ab0e7a0b0416182c5058e1c1c3a08a7709821cd41d883f70c2105260a48b5283f713043a041c38e320cc4381414981560b141638a770e0d049610084af071d032639e8275019104461278148821b01741c740ab8e7a04442b0850b0836102402e810d09aa0b0c16381c301560f04396873509820f7409284af0e62138c31384d10b7a0fdc1fc83970c321cec23d84a4815702ac34241c380ba1cf4088872d01ee1ce2092c73d0222090c37840f78a1604ac35d40ab80ba043439e80f70156044428582830e6a1cb409284f513290446086874081570434055850b0e8103de3a083bd0e5902ae05582c5058e044407b84e10a9215441cf83a907ee128c086873d00ba1d0439687290e76158426083e1147e1902088c2c5058e14fc1fc839e81ef02ac086873d00ba0b0c16282c703860e841d383a90a9603dc13d87410e5a1ca42b084c107c2137c28d81710c36342c370848103f614f4257811081ef0ea4068841b0812017408684d50e7a0b0416182c70e821cb433285610506130428d81210c8e03dc31b83850bb21cc41fb80a909c6317c638871305da13da0e1c2c3058e0dfc08b83e503860ea41cd855d08f607ee086873d00ba1d0439687310ac213041ef87808387106c204805d021a13543a0872d0e260ef41ac40ab821a017416182c70155049639e805d0e721d04396812503f5043608682c712a61a14086851107520efc39e83c30e7215a40928ceb0c0a024413f410d821a1cd40e18729056a017439683b305860b1c38983850e620cc416e83f718e50ad6086823580ba1cb434283cb0bcd070e086857707f6043468987350e7a0ea411a83c30e761a146a186e1024609ec4ca856b01aa14341ee84e30c6217fc2de85c90b76186415a81c304b90f0e02e872c846b0174396810d1a2608d434243978ace0b0c1638a3f0c32138c27289d90e6108d639e8567021a1cd4286827b046a19940f683970c5908d613d848f0752043439a80d50a1a1cf411a8073078634441cbc5c70b7a10d41cb43c3997a323a11ac27b0ace164c0f580570d41043639a810d0e7201741e1850d07ba15d439e82c3058e1cb42f88731095e08d437843c387561cb211ac4e50ad233f4301861708f6127a088c4e50de1043639483e10ada1cf402e82c3058e1cb439c873b147e1cd42f883ab0622143439883ed095e180c2e686f08157266c16282c7074e24b41cf405d821a0174055867507121da439183810eba1dbc2cb874e821b0174055838916ce1da2055c05d0156015c35a40ab80ba0e243b485710e4608d4055860f0b9204ac0868249056d043620b84090836017420881110a6604341c487690e4608d42b880ab0c1218a430385f302560e043ae83c30d6a126c0ee876f12761baa1e1c3c30dd6082c3a743c3946a0f0a088c05d07121da439182350ae202ac30785c90c0e17cc09583810eba062c14282b503c6076c08886b50dd6108c0f286748847027c46e83c38e9e347c37f405d87021cc41c4862300b90dc618583170e99017602e83890e71017608683c3084615a4055860f0b92181c31b812b09c6043412584ff116e017415b84bf08a60dc434386790aea11064b7849e86e30b0416383cd06e1108e2b480ab0c1e172422043c387861c6c28484230d01142616082c7079a) (ReplayFast.packedGroup 6 0x546a9427f802a1322136c0150571038600a80e084d700542bf4259802a28e212bc0151a75095600a84ba84a7005469f4053802a014a128c0150b29091e00a8d7681b3005406c4179802a05e204ec015013908fe00a8cca846300546774029802a00a2117c015084108461088a70842b0054153892b0b563572108c1a3034a2a8a0eec4790539058e099899d02c6261a0edc1171499049612781248227044c34741d98ace22da0e8c12b150907360198430836f07340db41c5824e1e0a0dbc46309cd06be4a588a0833b12cc2ed4173824614a2066c817168d02560128137033a0254066813703721b02066c173019a2cc204ac139026e02546788704833b09dc09c8137012a33c446182850d7d04a66668a72824304d44c9411383ba009204ac095004a04dc0ed8194819b2ee40d28194812b0fc409b81b9004a1a7c0ee8095083a04e42058419026a104c09b86d70d7e07642b28b9b139a2d0c5d78141038a056c35e82b10b5e16fc3628d7b09c62334299409981ba041204ac0950d6e03343808139026e09ac06d8689004a05040ee8135050e2e6a04ac289004a025404c814111861a2a04ac139026e09ac06d80cd012a009435e86f50d2619fc0ee81b71149026609a8095027204dc136850704d6036c5d08b27037200944a3868b0d9219ec12283b5042a0262066c139026a04dc1368549047d009636f8135026e272c012409384721a4a012c0930dbe009412c832881271b7c04980cd06ee0844089831304b219c2066c0930dbe033409c8135026e0ddc6b9864503a2154423d854b0ce2045436a82730cbe04dc09581210caa079c13c8bb1168e066424c41218cb604841208a16824304dc13a81b8819b024c09486df019a04840f684fb0dbe024c066812103da04e409b8bc904a62ec2090c251026e044c12c819d04ea06e4090419d9ae6154436a86fb142e091c3b683870e3e26843ac40cd8dbe024c0668139026a04dc6b9864503a2152c31f870e822704d409b86450e95033609481ed09f604dc13a80cd0e12044c0dc86be822704dc089858d033a06bc59b4113826e066c0d68b368127009436f874704b21d9423e83e1027204d409b83771ae6074433682110aa2152c04981150daa09cc37b870b027204d409b81ed0ade049c5e48bb1173a095412b822f0462044a12cc135026e191211ac235026a25ac09a88c4846b04d44b5816302d22ca2108c025046a08443364235804a0c7418a874684672d645b08209155d0846188866683b309f435f41218da209e438740cd827204dc135826d022a152c0ec40258dbe04d409b83771ae6191401280cd0422034636c85d2819b150c6ad40258dbe04d4010842d0dbe0ddc6b98135026e19142a18d5b0dbe0ddc6b98135026e074404985510daa0e2408a854b075204e409b82730e4e1a0c38286630dde0f840688121004a0e143974025827204dc13987050e5610740128373019a33542c083a70bfe18c43994211826e0bd453a420b826e29d441c41fb826e20e20f7c3191435071e1978b70812302442e082ae83871e5436c416d80e61b6204ac0e7012902be2b580ae810300540258d7701023522092c1eb089e04920acc3c902050496095831108fa008a087c5010a061572086ccdf088d02f614a8104806300c405e89e30599032601b8058813315944d282b0812b04e409b851504e501763d988b2804715bc4db4015802a1c4c06482c105861f8a00ac05d071a00542478322803b0a043c8864e802b007402b8014803b01741c6801d01920b0416183250fc5007600a805d003a1b741c6871d00ae19840ef8124803b1c842c5805c802b008c0878015003a10440a98158802b07bc0e1810f003a008c2088153002a026402c801d0822054c67c810d02da1be404a86f282db071c0a0816c838f1b9c3718095861602520b6c16d038e1b9a0b6c0c905820b0c04a8cab0b86169c2d8816c838f032402e874914d216b42d98d71070e1d5a04cc0c900ba1bb43308cf90e2a1b7404c84810282071c2d685910b6616fc6b885fd0e320e0c38e41ef8e4201740f7838d0ecd07be1b880948387005400e80a700b1043e00e80230822054c3598695021e194c34e805d070e043435486af13421a8a087ccf90d221a74351848100ba0e1c1c686a909f21aba069c48109f1025606480278ae21672011c0d300ba13a467f88cd05860b1c25780c90836009c1c6838b0046340424380950e3a1c5c10182510f52070c39289ff12ed025602e88cd004634041c5838d09d233fc09f801d002a016404f84870192106c01382c1058e080c04a864906aa03243a987430cfa1b0a04ac41b081204bc4bb84dc8047015c389805d14c6043c06482c3058201743f1830909d233fc466838d14c6274c04a8a1704ea04fc0a4812f03720a9400e8023082e06240528586821f032416082c300ae195c4e9871281a71c8416182c7095e034c064805d05820b0c163838b0eaa30ec61982ed1895034e02e8cff0836009c16282c714ee080a064c0d30e260b04161887f019201741c68324819301741c68739016e0c2409580d309f609d40de81ef0192043408741ef819207ec14281ee83f704ac069871309f60c2c39441ef84921a32087c2490d5d032606480570cc90326086812701a61c4c39c8a5f019219446ba40d383de1c4c06982ad0556))))) (q (q (q (ReplayFast.packedGroup 6 0x5f6000818082ef000453e4173800212320b8c0010f450186000806082db000465641498002112a097c00112ed047e00084b6823b00046b540c38002030a08cc0010c99041e00081ce81e7000431540e580023362048c0010ab901f6000811e8073048c143809102e500ae25a88d2801f326462840018056000450389890456255a000c02b0072278403e800107ce154c25a800f025e04fc11e81ff0402006407289890a4a097c0ae89bb01e6100c21b82e913f628144fe819905da11c2079c4b500fa000403bc36d09b900e603b820f007101de01589f7007200ac10b8a0700fa00042928516805703cc0978553027e08f4072807d000203cc29282df07c60f941b683d3007203ac07f821f041224c44cc8985005612d426e81ff086e268c12f898f12fa0d5c0cf807681e703cc4d38223128503ce10f822112e9039607280f312ae08644ad40f3843e08944fb40e5931211544a1400985f6002421940d5889a11443eb4087849e07d203ec07d0a9a021c2a283a90a5901f6043807d075204641f2810502f9021e04380e5052e03cc1c580d481cb03541d4854d0a8a05b416e81e681ab09d41f183e501aa101c03e820b0aae15141f2824b142e0c2424e82c281ab09d403e8087023a0f9414b890d057e04ac271824b0112285c47c83090626333c3e1407d810e0ea41f180e511b205dc03e810701aa052448c410787c6046409387bd0106040a03ec17707c6039446c827700fa0f9448783a90232041c505806702e105260bb83e307ca243c03e80870752046412e8149072607c4033810282930f8c2ab811d0a5e22d42a989d7137e07840e08917025e05220f8c3a9010e0f8c0bb829701e6097448d807d07ca243c19a81f10a3228ca12ec119036a040a0f8c9d507c61cdc2ad85570a9a04742a2852f137a11ac45a81c104fe0abc4d6417787c6039446c83a90a9a15140b681e70fee048c06a82dd1231035613b83e707c62424271824b0ad61e5c06a85be81cb0f8c03e83e5121e021c08c80e503ce1fdc1498cd3050e0f54505817187262822072c3e302e222d403e83e5121e021c1d481190522039408387bd00ce077c16589d682e3021c2a6811904e205dc66981e680fb0f8c1f2890f13ce0b6446c850d07ce24242a982cd04ee07c448c84e30ad603542df82b300fa08ec46740d587c60f9448780d50a1a23d408e83d90b6a185c12e847d090205c448b8ca5116907c64f382cd07c60b6446c83a90a9a15141f383e503e2246c17b852b0b960d0a17bc3e3010e279c16c88d9059a07c448d83a90a9a151414b816d05bb133c29341f187c60f9448783e7121207c467f88ce85b3021c2a6811904de0a4c14881e6859b0f8c2a9823b0482233a165c39313a90b163e183ad0f75021e4ed8086857f35bc4904163806a022c00b805881e70f8c1f280f3121e246c1d888fe81e703cc1db83ab122903ce48283ad11f9021e1d4811907ca021c081820b057e0b0c079854d03ce15141d4852702c6079c0b684bf099e13fc3fd40f3875204640438103057e0f9410582c301e60f8c078832312710afe07983a90232021c08183e30fee03c448b893f0696003a0f3c3e307ca05f448d890f076a1fda0bec17d0ffa0eb43fa40f387520464043810304160f8c1f282c5010e24bc1f1889701e625c2043c3e3010e25c44a181e708e6225a0f3c0870a9a15141d481e70a4e0f940338963057e24441c9833312cd0b16161861c857f15342a283a90a4e250c25f897107ce0f942398893111e225418883ab09fe2244267889a83cf021c4b883e307ca332465b82cd08da23e4188861c810f021c19989e7058905f61d783bb1229021e1f28067075215342a283e307ce0f640f382bf059628c416c85270a5a133c13a8997010e242444b88f5121e245c48c8199072a159c23e84e3042626f429e89e90b6e097c65488d8810f0b2c1f280670a9a15141d481e714620b642968527132e09d426784bf07ce021c1f58d61049605f41b781a50bc614c4248890a810f0f9403383e713aa069404384ff11250b661f2806707c632dc66482cd08da23e418886008597079c15f83e307ca0e4c488890f11e6225418882cb122a11b41918a3c85970f8c1f2890f07ce241c1d4854d0a8a149c25f84cf09fe244a15fc3a90a9a151452182bf0a4e12fc267899907c6087c165889702fb0f9c449888f1132226c095831102f90afe1f183e5196e3324166846d11f20c4415f42cd912a0eb444e41e787ca079c1638a43059a290c1d4854d0a8a149c522851906be2412166c3e5058e2664166835d05b2283a166c891059706944eb41e787ca019c5158353112224040f389d4858f0e4c1a988fc858b163c4fa8213134d0b0e18887f9075e24420b6c3e502da0b0616083b90fcd0b063fa83ab0fe1082e1f183e511e623d41d787ee838700344e2416d87c61fdc1f182f711fd058e256847681a318e40b1409384fa2852043c89b03ce2472010c139026a024a009c0130cc61c9c1878710802705b401080130386021c068416d8416198c04a82970e7e009404a82750aca05b44bd420b84161b0215cc11714ad0ad612b8102856301c42348184817b036c05e427984f21622157c13f025e336204cc3c501310ab66598a76855715442a185048553110c52940898496022200ac01505950a0e00a85f88503) (ReplayFast.packedGroup 6 0x74414414f888a216200ec243003a15d4683849f090612140a781e513260632121c7cb017e128418481bd04ea07fc00e85751a0e127c0a789928183030403e41ff942e211206fc0df004900763e5801c831b0904349401d817e007415184a1033e060a00ec7cb031a02fc2508309037a09d40e38993181e3374201840f1b0207fc26b801d0485071e4148a17038d063605f8579093e341c241818d0106153c14e81b8831b15e424f8d07031a02fc0dd878d0136079a121c8e711aa23a412188c8847b048c436878f09c620920fec2eb1751071e413885f10ba090c41741a983fa0d040ff4141915e0504465415180da0622079cce9035233dc0f840bf80ae054200ac3f10aea06342f28283017e03cc00a4183816a01f20a8c1c703062022022c045042a05420e5c24f1135071e0e3857502ae264c0e5849e838f012c028823d02ae35fc0e582f3062204d40c184a1016e02d40e3826b063d0c460ab823d039612e211eccf90306179411e831080df01bc17f400390f2000c435415b92d6280c0ad407f808a054203cc07900fe00a218fc89b112e227445387dc863b0a8408e829a86270e641e7431190ce000c43b430b931a35343f143078a9614b2182c289050e1f82180c0c306910bee2c4889685ef037c1234245849e091443e429f85460a7a160c9ef088d0aae2c4888881cb04cc07240a1806a028401442a98af232820d0cb3d03410a7e154807c84cb0384491425582421a92102c58911fd075e160890f11fe0ecc3fb41b3906206cc45541cb890e227a0e3c051038e01f20adcb47173a056c5e9418383061282017c31f005d071e02580d905520a7a0d9c141119104f6175813c835f162441b41ad886e0b520d5c5891089066e006893313ba06c44bf418799e6238a0c2c06d030e061406f848704b1060e05a80b7034a20e40c182a3038d060e05b8839034a062c2f2818d053624ec0c14129801a06cc09481ad03362cb2094c00d02510696006860d16862a040d88be083472b3c2618ac4832300341024183830603cc14d418f84aa068c1108b12809b01b4512403d80da061a006c18b001a01342cc803d009a00343e5881c81eb02c40f1403d809a00340c58599009a003440e818b007a00340c8818d094202d403e826502f9013602b804c8167145458e408f835e23ac4778b8081170184047404d801a2192012c0b300f9003602680f5004a33d4243800d00b200d40c840178a92098c11d400d802e0032000c00105c9009607a82f7004a121c02681d719f2028c0e9808b019212540d581a50555009602681c9031e03d46838575037e0094153803d0316072c14f81e381b201f20c7c18b03c6063a17bc0f50602128207ac04d01e90aae1558a64809b168c683804d0af6128467a8324855b0d740f841a983e20d84674404d8b4624ec0d4400d801a01320d4c03d03160a8414d81a902dd0aae53382ed14d9079600a82aa83970a9c0e3c26500f907061c4832c8353072408e41a784ca0a620d0c1e7030906362a38559093d02fe15584b88143037c03e403d8316069c0e38065135e00f2045c1e3031900f60d381c700ca062c01a803d0115013600c8258807b02fc0e082f7034e071c03281a10316027c67c80a103ae22b40268a6f007a0c2c5b7403d8342062c0e080bf013e075c01e8cf90916069c0e3806501420134520854b03ca22b417b81a9055a2e0c1828b868383069c01a81c7017e02540c581c9039601040e084a105f60bdc0d0830703522dbc177804916d50c1e5c982ef00922e0a17dc05714dd0bde0d08b6d03522e2a137c115020903ee07d807c83cb11a418181e5073a11a466881e50da609ba0e3c1a105f6071a156c1e310a109560d18aae83cb01942348cd1055a0c0a0d3c1a1034d014e0218049106501362a58095006a0134029825504dd06860d281a115ee087c6154193985a08ac56e418f91821df20c6c1e50ef502fe0c681a70326063c0d48b3b031602fc2068b9305ee02dc3e58b8b1672267c1778b8285ef062c17b4193831a069c0c58b7103262cc405f840d16de0c1c05b87cb16da2ce44cf830b85de2daa183c18d034e062c5b8819305ee2cc217dc18f03522cea0c6c9ab05f606940c681a117720c06032818b135d0bee4d581a50342062c3bc80bf18aa315c250840d16720bbc4cf8c5285ef00d44da42e984462dca170c06101150b7e2ba849e84af095c03e42dd843e088c5a742d9843e2d1a166cb4f151a3032165c88710e62fea161ca6b17222d2215ec11b0171068e10f82231719067e0dd82650379034e4088803100e202c40780d3100101d60d1807481530ffc22d833907220c0a03ac0a9005a160c0168074819b14dc0664199833e066454c8197177d06660cc81b114f109a61348188801310ac22e82bd072612ac30a84010bbe0b8400442bf857e087c1038ad8857f2b8c1098c10833f299c5c1819f16690ace05c894f055f031c04e42a981c6037c014427f915a21fa12ec319004d085e152807c842b027c03e420b86d2082c190883684170c5c186884e808b011403e41f5847228041a341f183e207d458b835b15f907d61a78351160107c63d08b1a830302d467f807d04a205cc0c080d900da03a20f3c06d00f9078618082ff08ca0e8a000c0011249073e00082a8821f000408741c1800208520c0c0010b0d)) (q (ReplayFast.packedGroup 6 0x214c42c8857049a2132005c83d1042002c42040bf91c223c448088fb049a240a032c7df00c9020e50088cd071d01e63ed82aa80cb1624451404580ca01e4041838100ae011400e838907160efc4a782bd1a2e000417b4079818e012c032804501fe025406c80f500f204140ba80be81ff031c0588065008a03fc15c835e818f015c032801d018e253c0ac8215066a0e2c09d832f17f1031e02b80c7024304dc41c83c0818f0e2c05a806500ae007406c807d042a085c09d83a2817f0d8c06340a180ae201c34d87cf106e09441b4830480cb015c00e8389071604940328381021a0e2409080b70162015c028804b054a01841168045003a023c43f87e302ca008401480c104160afa032c121016e02c402b804b017e0254022834d00ca062c03d80a107020e2c0d3881f04f6050a0d9c6ad0365069e4c688290fc5019609080b1009602fc04a81d500ca02840d341d5817e048402b81d506f202dc058805100960254022838107160a7c4c6887f103e1f6c5e541a7807a24d20c8c191048502fe0d380be847b21fc4c9869a834f015c09081b503aa09d400e838107120e2c4c9820b047902fe0908299054602c403e8057024202c4028804b034e0e2c4148191017d022e0f9808a8477007417b4121847604840de423b803a0e2c02b8121034a0acc0a78ae7185208945b241218712048211cc2390476112468a4233857e08ca090c12105960a940c18381021a085400e80570716011417bc76310fe0492165c05702420854025814d003a0e2c1c0804505ee046c05a80010ec60b2a17bc0570242085400e838b00fa1d8c1d142cb90fe06ca090c38902410ace4e08377097a0c92090c38b129e0c2402b8117022a09d400e812101c60a640dd806d048e0304130832f06e9048609b811302421b6441c8398817f0a641e0829e808b011405b801d06de0e2419a8024808b360420584050806007402b805106de0efc05c894f057a026c04f8047008a264c1c0838907160d9419a82b3059602fc17b43c387120c8a074c2a5042e0304074423d905208f20eecd7903b90f06090868a81d301b407443bf87120eea17bc9c114460bda1dec44d09f908f650b823d106d0eee00e8322847b21743e9885b089a08f2011c12300450ebe449889b110a2264126888e85ef31e4584822b170100f602b8d7d19ba075410a840d0079038e07182f686d320d41d787ce82ff05fc0dc420d841a2af21a4cac106d22d0a0bbc4ed02ed06363de81df116905a60b48349031905a65fc8b4702d22f4a0aac0e502a90d465a38bdf044a2b220a1c143067f2d7c614816717950b1616287bc85070034141400782c2001a085c47502150ba61e2833e8453020c49b40a185460282113c13504ad00261a88008843b27c444c419383260eec10e82e91551087610e821b1565064e0c9822716d208a4553414382862d7a1ddc21f0432088457c43b98f8607b448f40c9808203220bcca0d0205051e0a38178876f1ebc0f688e4875b0eb45648bf5076b0d5c5f243ad97ca0b3c5a3412591c623944738831024a237a06fc2a301bd0b9652880a305c906ce0d9832f173d0eae17e835386a628ba107c20f06d22cfa1d3c11502010b6e272861e84f71fa413d88d48397241413e88d6829f072c16d4087810e053a1d1c829139102ae44d8787112602ac44841e780d2079a1d0c82305f50e7e00e89f8825f0794097439d8a3e043a0f2c01d0026120c24281e4873729ec1e7410b9ad2260c085433f867e24a21ccc58910210e5e26584d3045d0e5641f88450bf61f42121c2431799052e243814a848b0914441432588a222a2145c0e500fd050e0a18c26835f0a2c0d74267803a0c920e7c091039e13c2074c26701d1064e0c98b5e87270304101436d86da0f5a1c8cc1d18320bb461040e181c201ba1c1c289120903f607e807c86f3007409d81f912d10d7e07c807c8487050c5a041f18aa225a2079c0f303e20d7c1214377900e2234227888a86eb2b9c5b2821318250d3e561834f15950bce0ea89ca85bb0b74179432f865e1e7c423844d10910da6112836886e320e412f81a486d3084c5e3435b801a059423843598ae614121aacb41157e084c5e2434b83f2342c09d430385a60dac181836507450b7616e8aa504422b4a19ac8bf06690d260b5816517110b6616c8ac8831b06345b0434380fa072446643419076206a0a8c0db02a10ce644c87a5112d0cd631788e2866720c40f588e486632f3455f835717a9044e188811281ab03543ff84530fa90cbe41888e7089e23920a5c14b02f107566bf80411afa027c0ea42cd801a2642108c211059900c61ab803084d702541354305801a184a142c285060909e60068278850335cc1404321801a16e2126c30d049906560068194863f00344d84215854e08520e6c00d03990c461bb801281cb04fc07240cb8362032a129c13904a50bce55f8b4104562f720fcc00d03f10bae2f78844855b1e6c2f44227844a089c5744283968a2fb40d88a82831f00345528ad103622962012c18f189100761f9801d004a179411d419f8376067c0a842618496092442440bf837612a40c440258942007415280bf004a128405b84a1003a0a9414180be804b12a4012826104ce06e2141c1bb027202d40c1825100da0364476424386a60ab4631418d82ce311200ec0570486) (q (ReplayFast.packedGroup 6 0x231c15a408182f2042203fc06f0aee341a026c5d5009901ee01a80b705c101ce1e582b8809b0134081406f9a260004193406780ce01bc0814065994635e46ac406185b22f4a02cc2670645015e0f683bd03890146411813d0331012e5e682cf1681011e2a18306808b000402c403d91ca1ebc18a88de805f00fc05240238ff20c5c3fb40218b420b5200dc3f711790006000801b022e00840808073008a34ac0f940218036011401080731a9a07ca010c0010036045c081805704ea04cc09f811b00420de418e82bd01a2066c1e5830907310086000801b022e040c0108cc3071a006c00e83230579008600082970036045c081827500ae006c1518547054a155415e80d106120fdc28281c68037000400d80b101ea0d7c04a401b808a3534025800100a209ac0118057008a02e44a7809f0206006c0108cc30a4a173c2e28387071a01fc0d0883900c1008600d80230172015c04f801d02760b7200dc001004602e404f809b009601441358045052e006c2e280208037014402b80230172253c0008229003600bc01e887e8037027c4c682c100360dec0d482ae807b074c3f1843f0442023a017c0230172027c02b801d0d5a0b72011c065000202d402b80230242078a011c04b000201441358001052e02d402b8045003a01f407e80d90816107408984dd117a0952010c2291a31002e4f2839a8007000c40640018016000403289c305790006005803d003a00041c68021013e0c4404080c1066a08ca010c001071a002c02b801d066a05a419a80228003002c02b803d008a0074000809f00a20c4416980810186014c010838504c21f8c1978333017d0086022838f0d2e031c0f84001803a015c005803d008a00046958021005e02c403d8385131a020c11c8139008d020e6be808b036501ee0108045071e031c4c9402f80f608d4058824702b6030411c8d7c804301140008d2b007a007402b800b016200bc1c2898d0042021c41487e30d5a1a6c198825102e1008611682390042011e0608080805f015c00e820b008a0e3c06380830139000602b800b008a02846a6804707d20e144a7800102d2029c01740a180ae002c0238385008a35340508829014f00740228239068e033a050c30b1061011e00e80570016011403280b9066a011c11d4065808a3532017c01d014e35f4043808b0d5a26e45e68bd9157e29fc5cc8427005e01941b080ed02220502045c87f0fc605ac0af81fd174d011e0e9898d008e0dec5648bf908062fd44d982d10769008e3b1808a801700745248057007a011400e800b054a012c02880b7016a01f4011838507ee1b6412880e102e2098405040cf865e1d8c05fca27017d008e05a800b054a01141c78083026a0944074400b8612015c022801d016a002c1dd838507ee207c4188023054e0c44179825108ea05c405040238d5a008a005c045016a007402b83bb070a0fdc00582a706220bcc128847502e220a4050c32f189e310457382c71895002e005804b00ae05344c9400b87760fdc1c28045016a0c2402b801d00160a9c188825110520cbc3e8883f10860ecc627409d803a015c02288290ec60e52043c9b3010e0d045ec408b83560a1c3e8402391ce22ac19788e50fd211fc12780228017002c40c407980da076c233826880cb03543e787ed089e1faa01ec01d00ae022c04f812902760e1c08d8115000200f41c6806500a2012c02283c1013a018468a814d080608e40fb82d110fe1b3403c4061919a264c069403d825200f41c3811b022a0004058809f001a0e34032805700a2012c022801d01ce018443f899302c90186058809f0136255441c403d80ca02e40068129070e015c092803d082604d4171823c807b019405c8073025204940f9807d019e0184006838d070e0144025829f048e05cc01e89930142263443f412980ae007409482b30116027c09d814f17b104a602b808b0162260400e832e8117019405c807300a2022c03281250171031e02b8051026a031c04f809d009235f43d38238818f015c6bf8135009609440948153181e103c22480c706fd04a602280e98092069a073c2d71072101459e40e395c630c41ab8c42818f0114128830080cb02d4184805700a2012c02280c7070e0e3407180e7026a35fc14f8251007a060409480651a9a03a2094c01d0695039e05a899306f21a2c40687cd10220a7c40240e3818e02dc0cd818301ce04d4071803d03020a6409440e7808a014405b819b030605d4063899303f6060c006838d070e02d41848057008a038c12880e701d30f440eb815881cf215413c882c818f039c063801d00ae0e144e883ae818f011405a80b701ce35341c283f700ae0144025801d001a066c0c180c7132604d412880e102e2017c19780bf06a63012063c00d1062031c45e819d0285039e02b80e7032e35fc0744197803a015c07382b3008a0e3c0748183016a015c022813501c6094401e83d103ae069c0e98c0481d30074159804501060de41228bd881cf02dc0cd8183001a01141c780b501ce04d40718251007a0f440eb85dd150e2d2407481971765039e02280b70336060c00680b500ae00744c980e707a2075c1978c0481cf015c022825101ce19da0d3c8b10bb905d616b8839034a101402641658c9606ba0acc8bd033a0bf20a1c32f144d04960228d2a81ff148428e81da818f) (ReplayFast.packedGroup 6 0x1e4c0124053814a003c6a6804b00a600041db805d064e03043f183910412284a02ec31b061a1ed2025c8f7120200043df8033076e3534007830f064e012c531814503ea247412580e280972404468824101c6328c1194049828e0a0201bc025135208ca019c033006e01240078059194100de02e801d059a012401b804b003a22e42ba853f001e093c0f487c3114e1dcc13880a101ee024c49383a9058a0ba406e814b010a040a02ec00f003a0b34024803709e6098400e877d0aea212c29f84eb04e220ac13e893d03fd012e2ba853f003a0b34024803709e6003c414804b0efa211442584eb04e220c441583191025012e2ba853f003a003c45c804b025607a43e187ab0f72229c1ed8773124e09c419e80a1058a024a025c5750a7e0074007812b03d21f0c3d588a70ee609c4050827d0f2e21b42e18161148d012640a800e806f00dc424804903d21f02024c037109200740f5891c806f000402e858b001d00ce000805c801f00dc00e800f00960e240c6400f813a00cc03182df003a0124019808f013a003c12587a901360632024cd950f6d00ce0198037800201aa019c01d00960e340c6400f8f921f02004c0a508c60e72003c0a505c1001657a800715d6360421b8021006e2aa457b836b15e6001428c800914b606c40de889c80132aa40968af7000e2bac6c084370042003c576843d006e0dac5798d4d06ca2bc40048aef080a32ca007c00715d636046a684030ee9001e5548ac115ea001c57b8493006601245764007956a2bdc5608af509262aa40e6800f0b362bbc2d485a5000e11d455c40b1801a0872045c453011502a61c48900814f099c19640a58002029415385590a8e127c03540a5929a02944ae89df045625fa052c9c7042625fa050c1e90f59027e5e58b43043e2b02022c0190022011204cc3cd078e031203cc52506d901d6153834280e309d4107404b89420fa402c4043943a007400985750a4e132c136403f803a21ba01dc829009500b618d87b6804300ec5898021160200b403c403b8076297401a802d004210e404f8ae915660084580835b15a500ee058803b16422acc0d88b1f00422c0423882cf05da03cc1738b0a807700b44a0402980020cb2010c02d0052297401080b7038234aa010cb13163e2c842488037005a353447282ef1616010c1c080208053000401f8b1300522c3458f8ab3085200ec03a8ad2805300dc59080a7163e2acc0508b1f007e2c4c2488ab3036200dc4bc84590196166c2cf8b0b07fe117c2f585ed00862aec1fe813700e200a405d809905a2100c1718d8706e62c5c19d83b1066d02661a6836501522c5a01fc02d0786353201dcab3163e055c0ae80c9156d00b601f8ab3163e02640208ab702ba010c585843d007610a42478b21014a297401680cb0362096c22f845d037e02d2052c03f013200740e1408f811e1f0a01fc01d15662c7c04c8041156e057401f848f12e62c8403e80a514ba032c22d84a7033d029643480f90325026625080b31616029401b804502ae2acc00e8013091e2c8405c8a1d013229740dd80cb08b61174586826500e20c0a04cc0b901662c2c0528b211a5602fc22f845d15762c3421d81b501320aea05fc0b31616029401b804515a62c840ab8b1f087a2acc214848f063e18842be845704962ba205cc0b3161602945908037008a055c00e8ab3091e25cc05c80cb05c2297205cca1d164200dc22d845f08ba2aec5868071030a0c0a05acabb05622c32059c01d0166297401a8a29009205ba059c0b1091e2c8455980cb08be117455d8475161902c658f80a11565029e1b58b1a814b2acc5808b1f091e2b4c019c033085200340b385d71a721f6203cc0a7014a2c7c03c8ad2814f062c0528ab3163e028423840a585e22c7a050c16715a5027e0008b1f06560e144c68b0b05da359c580409d80020ab204dc57b088102560b780e510f5023e0ef88ba80e71224039406b9b2207b4098402f801a0b0c54381b1180d002e005838d00b1002e04e838b070e0e34000806b068e023c017800a811f0d1c04183450a2a02cc23a83a4805f0274035811d070e0e2c1a389e5071a000443780db05460c4c13981e7036e043c6a6802f0552026c04a808e80d70474000809d01b60a8c035809f020501ae04e80a1052a0e34000886f07160a8c1e7851514ee01ac230810f0049028606d82a30002040404fc03505c102761c58387071a036c000829119ce04140058347023a042c53b83cf12ca00ba04dcac917a6088c5fe4095871a0004649838705462634509887f0fc607e41048223072210fc131810e811f07e450c8784811715ac12781e913d9021e00081d10ee502060008a28801f10bc006800f039901fe0208035008901ee274835880f3003424b888a80e7143c0bd406f80e6252421b836f00dd01ce14b81bd052e287c695406f810a0b5a033c7b7063223fa02fc57700de0074009805f00ce1334263826c80cf01bc1e5806680bf01bc1e5805f00cf15dc50e852680bf01cc03c807f00be0a94037801d0aee0f2c0b182391102047c040405f80de0f2c00e807901060e241c2894512a6019c0398d8300fe017a039c0791b0601bc00e80131a260f2c02a804f056a01cc03d407980fe15dc1e582970f3a041431280790371017e41482ad17a22f5402f82c717ad020e00980110032)))) (q (q (ReplayFast.packedGroup 6 0x1fa400f87e51a3e1fba00fc3890022043402a8017001e1fa416989d28033003c00b80130ad600043b98127056e170c31b80110fe61fe40ec87e8802f092c00940118022004c3f483850fee003c50d825d004600743b940138026005c3fc80010ee61fec1c387f30fd2165c3f740178fde00743b980130ae2003c17c40138ff60e343fb4011870e092c3fd4009853a12a41504007843e0082001c0010a3e148c25a8a0d0006001c1498203003e14944b68643006204e4004817705fe004c0078073016e0e5c4c989eb107d00260038293096a2834101801100c6000c0048007052612d4101801f002e011c11b816e802f1e340dd4013846e041a003c009000e0a640098003002e00641b884d3061209d401981f901560e1417d40338012001c14c8371008e08dc0b78048803312d426d838900b1004e003829900121494007852304ea097c1fd83a10a4a148c1fd84a11925000e00980010005004e25a82011352004c06f8008802726a412f88390026133c4d48293052a12fc51d8093001e21dc16d889a802700044d48293052a1494032800f00261f7444a8891016a00e2009c0091352097c41c4003896a002429280311352097c14980650a46147c00380130006011c03c8033093a0064028803d1045000e2508013096a00242928031001e26a412f829300ca148c28f80070272000c11f84cd0032208c1fd8c928033003c51d87dd112a00e44484003896a080400c8ca3135205541b880b7012a000a009c4b50a4a26a4149800904ea001c09c84d3007608c41b880130fb900ee4d4825f096a080400c8a0d003e328c29281e10a3e148c09c84d30136133c1a680090062003c14980470066015c1b8899314760642019c37d010500c625a8031040600440d64031896a00cc0088293086e001c01d8030802707e4009403b859234c2019c293096a080400b84b5086e00c61b784da80271e1c44c888f062a02b45fb80f115910026003800905260232004c4b510c6001e0528007079a132c00480bd0026147c137807d0065004e00383cd017a001c052836f084a0e041b383cd09a6010c004800100be03ac00982e50656324c43f8bf5159200c45f24013802601ac00383cd014a134c021800100be0cb400383cd014a134c0218009099e0104009800100be00ec41c8195019a03e429187c5011e264a01dc2b306722fe2004c0a5000e134c1e6804100260004021877e800f001c0208013014a013c08e804b01ae0024077803b008e07e40db883900a500ee00980a5021200ec07f4009814a013c08e8041002600042a085510962127c3bf807d00660294292804f023a004c02d8839009a00246a3405b814a12c4027811d00fa010400080130a82154424f877f00a702e41aa404f822a0e9c29281028093264c40440478a46147c0294041800e02ec00380a50a4a0e9c04e403b83f200ce1a48071041a2a92003c0350002001c009c00f052e06f414b81b9010a02fc052803300260f346a34013852e05fc20a80bf014a351c14b810501ae0004009826f0092189405f806f03160d3402089930d72027401d4033852e02140238157009e0544019810513ca0264037818b0002017c1cf832d19260eb2027c0010026013c02481c902dd011e000829719ce021402f805b127601ec00c80a30122011c12c407b80f6264c175832906a1016e05f829702a200cc4f2805b04a620a45a08abf044a027a05fc0a5098e15cc0008013099a09b452480a5098e15cc0008013099a09b414b805f19260d4205dc103022a027205cc14f002e0924120880280f7072403d40b787560d3c17e40b5848221da059c06711c101fe0ab807f132502c64c58c9a81530e2402f838d09b2029600782dc80af1f8c0288a3a805b0e341c4800100ae238401680a881430bd40dd409d8002004c02a804f0091015e47089031202015c3db408b824e022a04dc0e502aa08bc11f846a8127048c3ee4091814a03ea047c0a50515020e05281ce80fb02941c9407b814a089a03cc0a5021d01ae052817c80c702940b6405d814a067202dc0a50231014e05280908097029403e402184420082019c0a503ce062200bc017006600041c6803f8656324c0304017802e15cc0f2849e802f00fc00b828d009615e4190809e809700fc00b828d009500fe01f8017032500fe0058285007e029400b810f143a012e019809e807f005c005828503f2027a00bc03f19fe12d4000804b071633fc1c383470a06360c1c684b5141a09d427480010016005c1508079029204bc0ee81f9014e324c0eb827f030d012e14d829904061494041403f80f600de150800b053500ce000877f14c6016a012c03f0669003e0198025001e162c01b4049814a095a01bc09b073d00960008327006e0e1400083b7004a0e341c483b909b201240f6891d0f8e242a024c7bf0f8201742fa4037800200941dc8c93006e00cc00781ed122e0a24277891d142e298c12088d0806f0004019800f0f7a0a2427787c1142e298c01b40258002012c058800f03da009414382770ee625943d64025800200941c4804b03da1ef41c580490f81012e0128389000202c4007804b050e09dc3fc896511b5012e48b800107162474024cc9309dd00de12087aa804b00040588033001e0edc025832700ba0094029811508de27ac01b402580aa01242a889f30466) (ReplayFast.packedGroup 4 0x15ec1fb803107120e14008800f003a341c3bb805d016d006600c8016802b009c1c680590045004e2028788802323840098011002a240c125802c802b0e34009c011120223fc18b8040802300740088015071a019c0094015802200540144011803a1edc0078903002223fc12581ee80230044481800f05be0e14367824b0ba22f3a008c903120a00cc00e8011001e25842e3860b007a00743db83850f8e23ea01ec8ff00ce257a019c01d0152019c1c180328053003c01e8029003a011c053806080272414279803303960a3c0058012805323fc470800f12020c5c014403d871a003c4818043003a1edc02488f1012e00f40574049808600743db88f1061e2382023c01d0165010e00087b7120226cc01e89cf11e100e600080388083003c014c02900c100f641f824f120500ee036804a807302a40464033801e0812018c3891a99009602c802500c1009e000838d10dd008e00780608043360c05240198456001c00c401f803e360c00c401f802e08ac0078b408033003c5ee4017801e2afa008c0190026005c3e880110fe6138c00e877301161fa200bc017003e1fdc01080870ff1008600b801300221fcc271801f0fee04ac007861f004e0c2425f85850752022405887fc803f004c2b5801700221fcc00780010ee6049c15b85c30be6)) (q (ReplayFast.packedGroup 3 0x1610c80048033055c00c80450492005c112833f001e0b7401583548033003403f81bb001e00641c680248033003c00c824917b100660ab801a800f001c00c401180d200ea002c21f000900360068001005a00440178211004200c2017c03309b200b40c78011007a1494017835d1b0a0a0a016c18b007200b201ec02d034a062c01c4033871a00b2018c18f06c20a0a016c00d004900a6104821b043e2d0c0018b3e8037006c1594027801e000600d80008047068c10f89d2803f007c0078bcc803b337c0b740018712000401f401b873e12841c48031001e004400d83f700620e241c28011001e00744a280b6803b) (q (ReplayFast.packedGroup 2 0x1362001c003154900165a080038006001400b8225001e2f2a001c0210006003c00f40038006003c01a801b0012001c0114009801a00642384007810200741c280248007001c0018009004e1362004c4b5141a000c00480370016040c05089a900ea01dc0088012803f0d54103821f1579006e00f821f1585) (ReplayFast.packedGroup 0 0x7800305ba001401480150002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18166 : (runProg 6 (evenMask 217) (s18166,get4 s18166 0) p18166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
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
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h68 h76 h82 h88 h90 h96 h100 h102 h103 h108 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u68 Z600 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z606 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z609 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z611 68) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s18166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5193,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1285 u90 90),(R (R Z6482 u92 92) u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2524 49),(R (R Z7554 u88 88) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩,⟨⟨Z285,(R (R Z5354 u38 38) u102 102),Z285,Z285⟩,⟨(R u26 Z1507 26),(R Z6948 u88 88),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u63 Z2826 63),(R Z7837 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4152 u100 100)⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z5799 u38 38) u102 102),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z7136 u74 74),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R u108 Z3100 108),Z4466⟩,⟨⟨Z1070,(R (R Z6180 u82 82) u88 88),Z1070,Z1070⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z7262 u82 82) u116 116),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3325,Z4784⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5238 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1303 26),Z6588,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2540 113),(R Z7615 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3811⟩,⟨⟨(R u79 Z340 79),(R Z5394 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7034 u116 116) u118 118),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z4220 u38 38) u102 102)⟩,⟨⟨(R u15 Z760 15),(R (R Z5816 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2076,(R (R Z7172 u74 74) u118 118),Z2076,Z2076⟩,Z3215,(R Z4580 u100 100)⟩,⟨⟨Z1087,(R (R Z6226 u82 82) u118 118),Z1087,Z1087⟩,⟨Z2343,Z7321,Z2343,Z2343⟩,Z3495,Z4807⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5279 u38 38) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z6664 u116 116),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u49 Z2610 49),(R (R Z7664 u92 92) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3873⟩,⟨⟨(R u65 Z449 65),Z5503,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7084 u74 74) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2977,(R (R Z4278 u38 38) u102 102)⟩,⟨⟨Z922,(R (R Z6102 u74 74) u82 82),Z922,Z922⟩,⟨Z2125,(R (R (R Z7203 u82 82) u88 88) u92 92),Z2125,Z2125⟩,(R u127 Z3249 127),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨Z1130,(R Z6340 u116 116),Z1130,Z1130⟩,⟨Z2378,(R Z7471 u116 116),Z2378,Z2378⟩,Z3615,(R (R Z4874 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5310,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1479,(R (R Z6903 u82 82) u88 88),Z1479,Z1479⟩,⟨(R u113 Z2738 113),Z7755,(R u113 Z2738 113),(R u113 Z2738 113)⟩,(R Z4012 u100 100)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1788,(R (R Z7109 u74 74) u92 92),Z1788,Z1788⟩,Z3018,(R (R Z4336 u38 38) u102 102)⟩,⟨⟨Z977,(R Z6136 u74 74),Z977,Z977⟩,⟨Z2156,(R (R Z7231 u82 82) u92 92),Z2156,Z2156⟩,(R u63 Z3265 63),Z4696⟩,⟨⟨(R u32 Z1191 32),(R Z6404 u92 92),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7520 u88 88) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3680,Z5087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5199 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z1291 26),Z6504,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2528 113),(R Z7563 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3761⟩,⟨⟨(R Z295 u102 102),(R Z5378 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R (R Z6956 u88 88) u116 116),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,(R u127 Z2847 127),Z4186⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z5803 u38 38) u102 102),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z2030,(R (R Z7142 u74 74) u116 116),Z2030,Z2030⟩,(R u63 Z3127 63),(R Z4482 u103 103)⟩,⟨⟨Z1075,(R (R Z6188 u82 82) u92 92),Z1075,Z1075⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z7275 u82 82) u116 116),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3395,(R Z4791 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5245,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1307 26),Z6604,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2545 49),(R (R Z7640 u92 92) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3829⟩,⟨⟨Z369,Z5415,Z369,Z369⟩,⟨(R u32 Z1617 32),(R (R Z7042 u74 74) u82 82),(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2912,Z4232⟩,⟨⟨(R u15 Z767 15),Z5843,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z7181 u82 82),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R Z3225 u118 118),(R (R (R Z4592 u38 38) u102 102) u103 103)⟩,⟨⟨Z1091,Z6242,Z1091,Z1091⟩,⟨Z2348,(R Z7367 u116 116),Z2348,Z2348⟩,Z3517,Z4812⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5283 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z6692 u116 116),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u113 Z2635 113),(R Z7672 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3879⟩,⟨⟨(R u26 Z478 26),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1733 u38 38),(R (R Z7088 u74 74) u88 88),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2994,Z4294⟩,⟨⟨Z951,(R Z6110 u74 74),Z951,Z951⟩,⟨Z2134,(R (R Z7211 u82 82) u88 88),Z2134,Z2134⟩,(R u127 Z3253 127),(R Z4636 u103 103)⟩,⟨⟨Z1167,(R (R Z6354 u88 88) u92 92),Z1167,Z1167⟩,⟨Z2387,(R Z7494 u88 88),Z2387,Z2387⟩,Z3619,Z4898⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5319 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1493,(R Z6910 u82 82),Z1493,Z1493⟩,⟨(R u113 Z2745 113),(R Z7767 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4020 u103 103)⟩,⟨⟨Z669,(R (R (R Z5760 u38 38) u100 100) u102 102),Z669,Z669⟩,⟨(R Z1817 u103 103),(R (R Z7117 u74 74) u92 92),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u127 Z3051 127),Z4360⟩,⟨⟨Z985,(R Z6156 u74 74),Z985,Z985⟩,⟨Z2168,(R (R Z7237 u82 82) u92 92),Z2168,Z2168⟩,(R u63 Z3270 63),Z4716⟩,⟨⟨(R u32 Z1199 32),Z6420,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2454,(R Z7527 u88 88),Z2454,Z2454⟩,Z3691,(R (R (R Z5148 u38 38) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5204,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1295 26),Z6556,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u113 Z2532 113),(R Z7571 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3765⟩,⟨⟨(R Z299 u102 102),(R (R Z5383 u38 38) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1534,(R Z6990 u118 118),Z1534,Z1534⟩,Z2871,Z4196⟩,⟨⟨(R u15 Z735 15),(R (R Z5808 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2038,(R (R Z7156 u74 74) u118 118),Z2038,Z2038⟩,(R u127 Z3153 127),(R (R (R Z4554 u38 38) u100 100) u102 102)⟩,⟨⟨Z1079,(R Z6198 u82 82),Z1079,Z1079⟩,⟨Z2295,(R (R Z7288 u82 82) u118 118),Z2295,Z2295⟩,Z3452,Z4796⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1356,(R Z6624 u118 118),Z1356,Z1356⟩,⟨(R u49 Z2549 49),(R Z7645 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3854⟩,⟨⟨(R u68 Z380 68),(R (R (R Z5473 u38 38) u102 102) u103 103),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R (R Z7050 u74 74) u82 82) u116 116),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,(R u113 Z2940 113),Z4242⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6036 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2084,(R Z7191 u82 82),Z2084,Z2084⟩,(R Z3229 u118 118),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨Z1095,Z6290,Z1095,Z1095⟩,⟨Z2354,(R Z7404 u88 88),Z2354,Z2354⟩,Z3574,(R Z4861 u100 100)⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R Z5289 u103 103),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1447,(R (R Z6704 u116 116) u118 118),Z1447,Z1447⟩,⟨Z2666,(R (R (R Z7685 u92 92) u116 116) u118 118),Z2666,Z2666⟩,Z3885⟩,⟨⟨(R u15 Z621 15),(R (R Z5622 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z7093 u74 74) u88 88) u118 118),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z3005,Z4302⟩,⟨⟨Z966,(R Z6118 u74 74),Z966,Z966⟩,⟨Z2142,(R (R Z7215 u82 82) u92 92),Z2142,Z2142⟩,(R u127 Z3257 127),(R Z4648 u103 103)⟩,⟨⟨(R Z1176 u88 88),(R Z6368 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2396 u102 102),(R (R Z7504 u88 88) u92 92),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3635,(R (R Z5064 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5324,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1497,(R Z6916 u82 82),Z1497,Z1497⟩,⟨Z2775,Z7781,Z2775,Z2775⟩,Z4038⟩,⟨⟨Z689,(R (R (R Z5789 u38 38) u102 102) u103 103),Z689,Z689⟩,⟨Z1830,(R Z7122 u74 74),Z1830,Z1830⟩,Z3068,(R (R Z4436 u38 38) u102 102)⟩,⟨⟨Z1023,(R (R Z6164 u74 74) u118 118),Z1023,Z1023⟩,⟨(R Z2187 u74 74),(R (R Z7246 u82 82) u118 118),(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u63 (R u32 Z3274 32) 63),Z4732⟩,⟨⟨(R u26 Z1236 26),(R Z6442 u118 118),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2477 u44 44),(R Z7532 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3718,(R (R Z5158 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5213 u38 38) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1299 26),Z6566,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u113 Z2536 113),Z7590,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3773⟩,⟨⟨(R u15 Z320 15),(R (R Z5387 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7007 u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,Z2883,Z4208⟩,⟨⟨(R u79 Z750 79),(R (R Z5812 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2048,(R (R Z7167 u74 74) u116 116),Z2048,Z2048⟩,Z3194,(R Z4568 u100 100)⟩,⟨⟨Z1083,(R Z6212 u82 82),Z1083,Z1083⟩,⟨Z2327,(R (R Z7308 u88 88) u92 92),Z2327,Z2327⟩,Z3467,(R Z4803 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5274 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z6642 u116 116),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z7653 u92 92),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3861⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5479 u38 38) u102 102),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7071 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2956 113),Z4254⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6076,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2108,(R (R Z7199 u82 82) u116 116),Z2108,Z2108⟩,(R u63 Z3238 63),(R (R Z4608 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6302 u92 92),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2361,(R Z7442 u118 118),Z2361,Z2361⟩,Z3593,(R (R Z4870 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z5296,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1468 u31 31),(R (R Z6887 u74 74) u88 88),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2670,Z7735,Z2670,Z2670⟩,Z3992⟩,⟨⟨(R u79 Z646 79),(R (R Z5676 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1763 u102 102),(R Z7100 u74 74),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z3014 u90 90),Z4312⟩,⟨⟨Z971,(R Z6126 u74 74),Z971,Z971⟩,⟨Z2146,(R Z7220 u82 82),Z2146,Z2146⟩,(R u127 Z3261 127),Z4682⟩,⟨⟨Z1181,(R Z6388 u88 88),Z1181,Z1181⟩,⟨Z2401,(R (R (R Z7509 u88 88) u92 92) u116 116),Z2401,Z2401⟩,Z3656,Z5076⟩⟩,⟨⟨⟨Z275,Z5345,Z275,Z275⟩,⟨(R u32 Z1502 32),Z6937,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2779 u38 38),(R Z7795 u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z4124⟩,⟨⟨Z705,(R (R (R Z5795 u38 38) u102 102) u103 103),Z705,Z705⟩,⟨(R Z1894 u38 38),(R Z7127 u74 74),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z3094 u44 44),Z4456⟩,⟨⟨Z1052,(R Z6172 u82 82),Z1052,Z1052⟩,⟨(R Z2214 u44 44),(R (R Z7254 u82 82) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3295 127),Z4769⟩,⟨⟨Z1274,(R Z6454 u92 92),Z1274,Z1274⟩,⟨(R u108 Z2492 108),(R (R Z7549 u88 88) u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3733,(R (R Z5162 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5195,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1286 u90 90),(R (R Z6486 u92 92) u118 118),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2525 113),(R Z7556 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3758⟩,⟨⟨Z287,Z5356,Z287,Z287⟩,⟨Z1510,(R Z6949 u88 88),Z1510,Z1510⟩,⟨(R u127 Z2834 127),Z7839,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z5800 u38 38) u102 102),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1922 u102 102),(R Z7138 u74 74),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u108 Z3109 108),(R Z4476 u100 100)⟩,⟨⟨Z1071,(R Z6182 u82 82),Z1071,Z1071⟩,⟨(R u108 Z2274 108),(R (R Z7263 u82 82) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3375,Z4786⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5240,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1304 26),(R Z6590 u116 116),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2541,Z7617,Z2541,Z2541⟩,Z3813⟩,⟨⟨(R u79 Z343 79),Z5399,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7036 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2909 u88 88) u118 118),(R Z4224 u103 103)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z5818 u103 103),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R Z7174 u82 82) u88 88),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,Z3216,(R Z4584 u100 100)⟩,⟨⟨Z1088,(R (R Z6228 u82 82) u118 118),Z1088,Z1088⟩,⟨Z2344,(R Z7336 u92 92),Z2344,Z2344⟩,Z3496,Z4809⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5280 u38 38) u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u26 Z1398 26),(R Z6668 u118 118),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2632 113),(R Z7667 u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3874⟩,⟨⟨(R u65 Z450 65),Z5506,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7085 u74 74) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u26 Z2978 26),Z4288⟩,⟨⟨Z940,(R (R Z6104 u74 74) u82 82),Z940,Z940⟩,⟨Z2130,(R (R Z7204 u82 82) u88 88),Z2130,Z2130⟩,(R u127 Z3250 127),(R Z4624 u103 103)⟩,⟨⟨Z1133,(R Z6344 u118 118),Z1133,Z1133⟩,⟨Z2380,(R Z7472 u118 118),Z2380,Z2380⟩,Z3616,(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5314,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1480,(R Z6906 u82 82),Z1480,Z1480⟩,⟨(R u113 Z2739 113),Z7758,(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R (R Z4014 u38 38) u102 102)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z7111 u74 74) u92 92),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u63 Z3024 63),(R Z4340 u103 103)⟩,⟨⟨Z979,(R Z6140 u74 74),Z979,Z979⟩,⟨(R u108 Z2163 108),(R (R Z7232 u82 82) u92 92),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u63 Z3267 63),Z4700⟩,⟨⟨(R u32 Z1193 32),Z6406,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7522 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3683,Z5099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5200 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1292 26),Z6512,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2529 113),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3762⟩,⟨⟨(R Z296 u102 102),(R Z5379 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u32 Z1514 32),(R (R Z6957 u88 88) u118 118),(R u32 Z1514 32),(R u32 Z1514 32)⟩,(R u127 Z2850 127),Z4190⟩,⟨⟨(R u15 Z726 15),(R (R Z5804 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2035,(R Z7144 u74 74),Z2035,Z2035⟩,(R u63 Z3128 63),Z4498⟩,⟨⟨Z1076,(R Z6192 u82 82),Z1076,Z1076⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z7276 u82 82) u118 118),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3397,Z4792⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5249 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1308 26),Z6608,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2546 49),(R (R Z7641 u92 92) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3830⟩,⟨⟨(R Z375 u4 4),(R (R (R Z5464 u38 38) u100 100) u102 102),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u32 Z1623 32),(R (R Z7043 u74 74) u82 82),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u49 Z2920 49),Z4236⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5844,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z7185 u82 82) u116 116),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,Z3226,(R (R Z4594 u38 38) u102 102)⟩,⟨⟨Z1092,(R Z6248 u92 92),Z1092,Z1092⟩,⟨Z2349,(R Z7380 u116 116),Z2349,Z2349⟩,Z3536,(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),(R (R Z5284 u38 38) u102 102),(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z6696 u118 118),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u113 Z2636 113),(R (R Z7675 u92 92) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3880⟩,⟨⟨(R Z481 u12 12),(R Z5615 u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1735 u38 38),(R (R Z7089 u74 74) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2997,Z4296⟩,⟨⟨Z960,(R Z6112 u74 74),Z960,Z960⟩,⟨Z2135,(R (R (R Z7212 u82 82) u88 88) u116 116),Z2135,Z2135⟩,(R u127 Z3254 127),(R Z4638 u103 103)⟩,⟨⟨Z1168,(R (R Z6356 u88 88) u92 92),Z1168,Z1168⟩,⟨Z2390,(R (R Z7501 u88 88) u92 92),Z2390,Z2390⟩,Z3620,Z4901⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5320,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1494,(R Z6913 u82 82),Z1494,Z1494⟩,⟨(R Z2750 u118 118),Z7776,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z4028⟩,⟨⟨Z671,(R (R Z5761 u100 100) u103 103),Z671,Z671⟩,⟨Z1819,(R Z7118 u74 74),Z1819,Z1819⟩,(R u127 Z3056 127),Z4364⟩,⟨⟨Z988,(R (R Z6158 u74 74) u116 116),Z988,Z988⟩,⟨(R u108 Z2173 108),(R Z7239 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u63 (R u32 Z3271 32) 63),Z4720⟩,⟨⟨(R u32 Z1200 32),Z6434,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2469,(R (R Z7528 u88 88) u116 116),Z2469,Z2469⟩,Z3697,(R Z5154 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5205,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1296 26),(R Z6558 u116 116),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2533 113),(R (R Z7575 u92 92) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3767⟩,⟨⟨Z300,(R (R Z5384 u38 38) u102 102),Z300,Z300⟩,⟨Z1535,Z6994,Z1535,Z1535⟩,Z2872,Z4202⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5809 u38 38) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2039,(R Z7157 u74 74),Z2039,Z2039⟩,(R u127 Z3154 127),(R (R (R Z4556 u38 38) u100 100) u102 102)⟩,⟨⟨Z1080,(R Z6200 u82 82),Z1080,Z1080⟩,⟨Z2300,(R (R (R Z7290 u82 82) u116 116) u118 118),Z2300,Z2300⟩,Z3456,Z4797⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5269 u100 100) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1364 u31 31),Z6628,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2550 49),(R Z7646 u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3858⟩,⟨⟨Z383,(R (R Z5474 u38 38) u102 102),Z383,Z383⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z7052 u74 74) u82 82),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u113 Z2946 113),Z4244⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6046 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2095,(R Z7192 u82 82),Z2095,Z2095⟩,(R u63 Z3233 63),(R (R Z4602 u38 38) u102 102)⟩,⟨⟨Z1096,(R Z6294 u88 88),Z1096,Z1096⟩,⟨Z2355,(R Z7407 u88 88),Z2355,Z2355⟩,Z3575,(R Z4865 u100 100)⟩⟩,⟨⟨⟨(R u68 Z179 68),Z5292,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1452,(R Z6706 u116 116),Z1452,Z1452⟩,⟨Z2667,(R Z7703 u118 118),Z2667,Z2667⟩,Z3984⟩,⟨⟨(R u15 Z622 15),Z5636,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z7094 u74 74) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z3008,Z4306⟩,⟨⟨Z967,(R Z6120 u74 74),Z967,Z967⟩,⟨Z2143,(R Z7216 u82 82),Z2143,Z2143⟩,(R u127 Z3258 127),Z4660⟩,⟨⟨(R Z1177 u88 88),(R Z6370 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2397,(R (R Z7505 u88 88) u92 92),Z2397,Z2397⟩,Z3639,Z5069⟩⟩,⟨⟨⟨Z247,Z5325,Z247,Z247⟩,⟨Z1499,(R Z6932 u88 88),Z1499,Z1499⟩,⟨(R Z2776 u38 38),Z7783,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z4040⟩,⟨⟨Z690,(R (R (R Z5791 u38 38) u102 102) u103 103),Z690,Z690⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z7124 u74 74),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,Z3071,(R Z4440 u103 103)⟩,⟨⟨Z1025,(R Z6166 u74 74),Z1025,Z1025⟩,⟨Z2189,(R Z7247 u82 82),Z2189,Z2189⟩,(R u127 Z3291 127),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨(R u26 Z1239 26),Z6446,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2478,(R (R Z7536 u88 88) u116 116),Z2478,Z2478⟩,Z3719,(R (R Z5159 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5215,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z1300 26),Z6568,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2537 113),Z7596,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3774⟩,⟨⟨(R u79 Z328 79),(R (R Z5388 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7019 u116 116),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,Z2884,(R Z4214 u100 100)⟩,⟨⟨(R u79 Z754 79),(R (R Z5813 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2049,(R Z7169 u74 74),Z2049,Z2049⟩,Z3200,(R Z4572 u100 100)⟩,⟨⟨Z1084,(R Z6220 u82 82),Z1084,Z1084⟩,⟨Z2331,(R Z7309 u88 88),Z2331,Z2331⟩,Z3488,(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5275 u100 100),Z88,Z88⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z6644 u116 116),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2594,(R Z7654 u92 92),Z2594,Z2594⟩,Z3863⟩,⟨⟨Z406,(R (R Z5480 u38 38) u102 102),Z406,Z406⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7081 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2958 113),Z4256⟩,⟨⟨(R u26 Z875 26),Z6088,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2109,(R (R Z7200 u82 82) u118 118),Z2109,Z2109⟩,(R u63 Z3241 63),(R (R Z4612 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z6304 u92 92),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2364,(R Z7451 u118 118),Z2364,Z2364⟩,Z3596,(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5307,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1470 u31 31),(R Z6890 u74 74),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2700,Z7740,Z2700,Z2700⟩,Z3998⟩,⟨⟨(R u79 Z647 79),(R (R Z5677 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,(R (R Z7104 u74 74) u116 116),Z1765,Z1765⟩,(R Z3015 u90 90),Z4320⟩,⟨⟨Z972,(R Z6128 u74 74),Z972,Z972⟩,⟨Z2153,(R (R Z7224 u82 82) u116 116),Z2153,Z2153⟩,(R u127 Z3262 127),Z4684⟩,⟨⟨(R u32 Z1184 32),(R (R Z6390 u88 88) u116 116),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z7510 u88 88) u92 92) u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3661,(R Z5078 u100 100)⟩⟩,⟨⟨⟨Z276,Z5349,Z276,Z276⟩,⟨(R u32 Z1503 32),Z6939,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2806,(R (R Z7830 u116 116) u118 118),Z2806,Z2806⟩,Z4126⟩,⟨⟨Z706,(R (R Z5796 u38 38) u102 102),Z706,Z706⟩,⟨(R Z1896 u38 38),(R Z7130 u74 74),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z3095 u44 44),Z4458⟩,⟨⟨Z1053,(R Z6174 u82 82),Z1053,Z1053⟩,⟨(R u108 Z2217 108),(R (R Z7255 u82 82) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3298 127),(R Z4774 u100 100)⟩,⟨⟨Z1277,(R Z6456 u92 92),Z1277,Z1277⟩,⟨(R Z2504 u80 80),(R (R Z7550 u88 88) u118 118),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3735,(R (R Z5163 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5196,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z1289 26),(R (R Z6488 u92 92) u118 118),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u113 Z2526 113),(R (R Z7561 u88 88) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3759⟩,⟨⟨Z290,(R (R (R Z5373 u38 38) u100 100) u102 102),Z290,Z290⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z6952 u88 88),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u127 Z2837 127),(R Z7850 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z5801 u38 38) u102 102),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1978,(R Z7139 u74 74),Z1978,Z1978⟩,(R (R Z3119 u92 92) u116 116),(R (R Z4478 u38 38) u102 102)⟩,⟨⟨Z1072,(R Z6184 u82 82),Z1072,Z1072⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7264 u82 82),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3380,(R Z4789 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5241,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1305 26),(R Z6592 u116 116),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2542 49),(R Z7631 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3817⟩,⟨⟨(R Z349 u103 103),Z5405,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7039 u74 74) u82 82) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2910 u88 88) u116 116),Z4226⟩,⟨⟨(R u15 Z762 15),(R Z5819 u103 103),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z7176 u82 82) u92 92),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,Z3222,(R Z4588 u100 100)⟩,⟨⟨Z1089,(R Z6230 u82 82),Z1089,Z1089⟩,⟨Z2345,(R (R Z7340 u92 92) u116 116),Z2345,Z2345⟩,Z3498,Z4810⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5281 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1399 32),Z6672,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2633 113),(R (R Z7670 u92 92) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3875⟩,⟨⟨(R u65 Z452 65),Z5507,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7086 u74 74) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u26 Z2981 26),Z4290⟩,⟨⟨Z948,(R Z6106 u74 74),Z948,Z948⟩,⟨Z2131,(R (R Z7205 u82 82) u88 88),Z2131,Z2131⟩,(R u127 Z3251 127),(R Z4628 u103 103)⟩,⟨⟨Z1142,Z6346,Z1142,Z1142⟩,⟨Z2381,(R (R Z7489 u88 88) u92 92),Z2381,Z2381⟩,Z3617,(R Z4876 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5317 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1481,(R Z6907 u82 82),Z1481,Z1481⟩,⟨(R u113 Z2743 113),Z7765,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z7112 u74 74) u92 92),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u63 Z3025 63),Z4348⟩,⟨⟨Z981,(R Z6144 u74 74),Z981,Z981⟩,⟨(R u108 Z2164 108),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u63 (R u32 Z3268 32) 63),Z4710⟩,⟨⟨(R u32 Z1196 32),Z6410,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7524 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3684,(R (R Z5118 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5201,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1293 26),(R Z6524 u116 116),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u113 Z2530 113),(R (R Z7566 u88 88) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3763⟩,⟨⟨(R Z297 u102 102),(R Z5380 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u32 Z1515 32),(R Z6958 u88 88),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R Z2855 u103 103),Z4192⟩,⟨⟨(R u15 Z727 15),(R (R Z5806 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2036,(R Z7151 u74 74),Z2036,Z2036⟩,(R u63 Z3140 63),Z4500⟩,⟨⟨Z1077,(R Z6194 u82 82),Z1077,Z1077⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7277 u82 82),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3399,Z4793⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5251,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,Z6616,Z1341,Z1341⟩,⟨(R u49 Z2547 49),(R Z7642 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3831⟩,⟨⟨Z377,(R Z5470 u100 100),Z377,Z377⟩,⟨(R u32 Z1624 32),(R (R Z7044 u74 74) u82 82),(R u32 Z1624 32),(R u32 Z1624 32)⟩,(R u49 Z2921 49),Z4238⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6030 u74 74),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z7188 u82 82) u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R Z3227 u118 118),(R (R Z4596 u38 38) u102 102)⟩,⟨⟨Z1093,Z6264,Z1093,Z1093⟩,⟨Z2351,(R (R Z7399 u88 88) u92 92),Z2351,Z2351⟩,Z3539,(R (R Z4840 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5285 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u26 Z1409 26),Z6700,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2664,(R Z7677 u92 92),Z2664,Z2664⟩,Z3881⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5617 u38 38) u102 102) u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1736,(R (R Z7091 u74 74) u88 88),Z1736,Z1736⟩,Z3002,Z4298⟩,⟨⟨Z964,(R (R Z6114 u74 74) u88 88),Z964,Z964⟩,⟨Z2136,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2136,Z2136⟩,(R u127 Z3255 127),(R Z4640 u103 103)⟩,⟨⟨Z1171,(R Z6359 u88 88),Z1171,Z1171⟩,⟨Z2393,(R (R Z7502 u88 88) u92 92),Z2393,Z2393⟩,Z3632,Z5057⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5321,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1495,(R (R Z6914 u82 82) u116 116),Z1495,Z1495⟩,⟨Z2768,(R Z7779 u116 116),Z2768,Z2768⟩,Z4034⟩,⟨⟨Z682,(R (R Z5762 u100 100) u103 103),Z682,Z682⟩,⟨Z1821,(R Z7119 u74 74),Z1821,Z1821⟩,(R u127 Z3062 127),(R Z4432 u100 100)⟩,⟨⟨(R Z995 u4 4),(R (R Z6160 u74 74) u116 116),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R u108 Z2174 108),(R Z7241 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3272 63),Z4722⟩,⟨⟨(R u32 Z1202 32),(R Z6438 u116 116),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2475 u44 44),(R (R Z7529 u88 88) u118 118),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3703,(R Z5155 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5206,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 Z1297 26),(R Z6560 u116 116),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2534 113),(R Z7577 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3769⟩,⟨⟨(R u15 Z308 15),(R (R Z5385 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1536,(R Z6999 u118 118),Z1536,Z1536⟩,Z2875,Z4204⟩,⟨⟨(R u79 Z748 79),(R (R Z5810 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2040,(R Z7159 u74 74),Z2040,Z2040⟩,(R u127 Z3166 127),(R (R Z4560 u100 100) u103 103)⟩,⟨⟨Z1081,(R Z6202 u82 82),Z1081,Z1081⟩,⟨Z2301,(R (R Z7291 u82 82) u116 116),Z2301,Z2301⟩,Z3458,Z4798⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5272 u100 100),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1366 u31 31),Z6632,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2551 49),(R (R Z7649 u92 92) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3859⟩,⟨⟨(R u68 Z386 68),(R (R Z5477 u38 38) u102 102),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z7057 u74 74),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u113 Z2947 113),Z4248⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6048 u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2096,(R Z7193 u82 82),Z2096,Z2096⟩,(R u63 Z3234 63),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨Z1110,(R Z6296 u88 88),Z1110,Z1110⟩,⟨Z2358,(R (R Z7409 u88 88) u118 118),Z2358,Z2358⟩,Z3589,(R (R (R Z4868 u38 38) u102 102) u103 103)⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z5294,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1464,(R Z6708 u116 116),Z1464,Z1464⟩,⟨Z2668,(R Z7716 u118 118),Z2668,Z2668⟩,Z3986⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7097 u74 74),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3012,Z4308⟩,⟨⟨Z969,(R (R Z6122 u74 74) u92 92),Z969,Z969⟩,⟨Z2144,(R Z7217 u82 82),Z2144,Z2144⟩,(R u127 Z3259 127),Z4664⟩,⟨⟨(R Z1179 u88 88),(R Z6372 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2398 u102 102),(R (R Z7506 u88 88) u92 92),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3641,Z5070⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5326,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1500,Z6935,Z1500,Z1500⟩,⟨(R Z2777 u38 38),(R Z7784 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z4044⟩,⟨⟨Z694,(R (R (R Z5792 u38 38) u102 102) u103 103),Z694,Z694⟩,⟨Z1871,(R (R Z7125 u74 74) u116 116),Z1871,Z1871⟩,Z3086,Z4450⟩,⟨⟨Z1046,(R Z6168 u74 74),Z1046,Z1046⟩,⟨(R Z2210 u44 44),(R Z7248 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3292 127),Z4765⟩,⟨⟨(R u26 Z1242 26),Z6448,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2479 u44 44),(R Z7546 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3721,(R (R Z5160 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5219,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z1301 26),Z6570,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2538 113),Z7598,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3794⟩,⟨⟨(R u79 Z331 79),(R (R Z5389 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7020 u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R (R Z2906 u116 116) u118 118),(R Z4216 u100 100)⟩,⟨⟨(R u79 Z755 79),(R (R Z5814 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2050,(R (R (R Z7170 u74 74) u116 116) u118 118),Z2050,Z2050⟩,Z3209,(R Z4576 u100 100)⟩,⟨⟨Z1085,(R (R Z6222 u82 82) u116 116),Z1085,Z1085⟩,⟨Z2339,(R Z7313 u88 88),Z2339,Z2339⟩,Z3489,(R Z4805 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5277 u38 38) u102 102) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z6648 u118 118),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u49 Z2597 49),(R (R Z7657 u92 92) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3864⟩,⟨⟨(R u1 Z415 1),Z5491,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7082 u74 74) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2961,Z4262⟩,⟨⟨Z887,(R Z6092 u116 116),Z887,Z887⟩,⟨Z2110,(R Z7201 u82 82),Z2110,Z2110⟩,(R u63 (R Z3247 u31 31) 63),(R (R Z4616 u38 38) u102 102)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z6320,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2367,Z7454,Z2367,Z2367⟩,Z3613,(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5308,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1471 u31 31),(R Z6900 u74 74),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2706 49),(R Z7752 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z4000⟩,⟨⟨(R u79 Z648 79),(R (R Z5679 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1770,(R (R Z7107 u74 74) u92 92),Z1770,Z1770⟩,(R Z3016 u90 90),(R Z4332 u100 100)⟩,⟨⟨Z974,(R Z6130 u74 74),Z974,Z974⟩,⟨Z2154,(R Z7226 u82 82),Z2154,Z2154⟩,(R u127 Z3263 127),Z4688⟩,⟨⟨(R u32 Z1187 32),(R (R Z6394 u88 88) u118 118),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7511 u88 88) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3663,(R (R Z5079 u38 38) u102 102)⟩⟩,⟨⟨⟨Z281,Z5350,Z281,Z281⟩,⟨(R u32 Z1504 32),(R Z6944 u118 118),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u63 Z2814 63),(R Z7831 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z4128⟩,⟨⟨Z707,(R (R Z5797 u38 38) u102 102),Z707,Z707⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z7131 u74 74),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,(R Z3096 u44 44),Z4460⟩,⟨⟨Z1057,(R Z6176 u82 82),Z1057,Z1057⟩,⟨(R u108 Z2223 108),(R Z7256 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3320,(R (R Z4775 u38 38) u102 102)⟩,⟨⟨(R Z1282 u90 90),(R Z6460 u92 92),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2510 49),(R Z7551 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3739,(R (R Z5164 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5198 u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1290 26),(R Z6492 u92 92),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u113 Z2527 113),(R (R Z7562 u88 88) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3760⟩,⟨⟨Z294,(R (R Z5374 u100 100) u103 103),Z294,Z294⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z6955 u88 88),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,(R u127 Z2841 127),Z4180⟩,⟨⟨(R Z721 u80 80),(R (R Z5802 u38 38) u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z2002,(R Z7141 u74 74),Z2002,Z2002⟩,Z3124,(R (R Z4480 u38 38) u102 102)⟩,⟨⟨Z1074,(R (R Z6186 u82 82) u92 92),Z1074,Z1074⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z7270 u82 82) u118 118),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3392,(R (R Z4790 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5243,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1306 26),Z6598,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u49 Z2544 49),(R Z7633 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3828⟩,⟨⟨Z353,Z5412,Z353,Z353⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z7041 u74 74) u82 82) u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),Z4228⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5820 u103 103),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z7177 u82 82),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,(R Z3224 u118 118),(R (R (R Z4590 u38 38) u102 102) u103 103)⟩,⟨⟨Z1090,(R Z6232 u82 82),Z1090,Z1090⟩,⟨Z2347,(R Z7359 u116 116),Z2347,Z2347⟩,Z3510,Z4811⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5282 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1401 32),(R Z6690 u116 116),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2634 113),(R (R Z7671 u92 92) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3876⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R Z5589 u38 38) u102 102),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7087 u74 74) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2992,Z4292⟩,⟨⟨Z949,(R Z6108 u74 74),Z949,Z949⟩,⟨Z2133,(R (R Z7208 u82 82) u88 88),Z2133,Z2133⟩,(R u127 Z3252 127),(R Z4634 u103 103)⟩,⟨⟨(R Z1154 u31 31),(R Z6350 u88 88),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2384,(R Z7490 u88 88),Z2384,Z2384⟩,Z3618,Z4891⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5318 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1490,(R Z6908 u82 82),Z1490,Z1490⟩,⟨(R u113 Z2744 113),(R (R Z7766 u116 116) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4018 u103 103)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R (R Z7115 u74 74) u92 92) u116 116),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u63 Z3037 63),Z4356⟩,⟨⟨Z983,(R Z6148 u74 74),Z983,Z983⟩,⟨(R u108 Z2165 108),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u63 Z3269 63),Z4712⟩,⟨⟨(R u32 Z1197 32),Z6414,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7525 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3686,(R Z5128 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5202,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1294 26),Z6548,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2531 113),(R Z7567 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3764⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5382 u38 38) u102 102) u103 103),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u32 Z1516 32),(R Z6975 u92 92),(R u32 Z1516 32),(R u32 Z1516 32)⟩,Z2859,Z4194⟩,⟨⟨(R u15 Z731 15),(R (R Z5807 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2037,(R (R Z7155 u74 74) u116 116),Z2037,Z2037⟩,(R u127 Z3152 127),Z4502⟩,⟨⟨Z1078,(R Z6196 u82 82),Z1078,Z1078⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7280 u82 82) u116 116),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3420,Z4795⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5254,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1355,(R Z6620 u116 116),Z1355,Z1355⟩,⟨(R u49 Z2548 49),(R Z7643 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3832⟩,⟨⟨(R Z378 u4 4),(R Z5471 u100 100),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z7046 u74 74) u82 82),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,(R u49 Z2932 49),Z4240⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6032 u74 74),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2083,(R (R Z7190 u82 82) u92 92),Z2083,Z2083⟩,(R Z3228 u118 118),(R (R Z4598 u38 38) u102 102)⟩,⟨⟨Z1094,(R Z6284 u116 116),Z1094,Z1094⟩,⟨Z2352,(R Z7400 u88 88),Z2352,Z2352⟩,Z3572,(R (R (R Z4859 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z5288 u103 103),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u32 Z1412 32),(R (R Z6702 u116 116) u118 118),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2665,(R (R Z7682 u92 92) u116 116),Z2665,Z2665⟩,Z3882⟩,⟨⟨Z618,(R (R Z5621 u38 38) u102 102),Z618,Z618⟩,⟨(R Z1737 u38 38),(R (R (R Z7092 u74 74) u88 88) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3003,Z4300⟩,⟨⟨Z965,(R (R Z6116 u74 74) u88 88),Z965,Z965⟩,⟨Z2141,(R (R Z7214 u82 82) u88 88),Z2141,Z2141⟩,(R u127 Z3256 127),(R Z4644 u103 103)⟩,⟨⟨Z1174,(R Z6366 u88 88),Z1174,Z1174⟩,⟨(R Z2395 u102 102),(R (R Z7503 u88 88) u92 92),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3633,(R Z5063 u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5323,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1496,(R (R Z6915 u82 82) u118 118),Z1496,Z1496⟩,⟨(R Z2774 u38 38),(R Z7780 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z4036⟩,⟨⟨Z688,(R Z5786 u100 100),Z688,Z688⟩,⟨Z1824,(R Z7120 u74 74),Z1824,Z1824⟩,(R u127 Z3063 127),(R (R Z4434 u38 38) u102 102)⟩,⟨⟨(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116),(R (R Z6162 u74 74) u118 118),(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116),(R (R (R (R Z1018 u82 82) u88 88) u92 92) u116 116)⟩,⟨(R u108 Z2176 108),(R (R Z7245 u82 82) u116 116),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u63 (R u32 Z3273 32) 63),Z4724⟩,⟨⟨Z1235,(R Z6440 u116 116),Z1235,Z1235⟩,⟨(R Z2476 u44 44),(R Z7530 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3716,(R (R (R Z5157 u38 38) u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5212 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1298 26),(R Z6562 u118 118),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2535 113),Z7587,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3771⟩,⟨⟨(R u15 Z309 15),(R (R Z5386 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1546,Z7002,Z1546,Z1546⟩,Z2878,Z4206⟩,⟨⟨(R u79 Z749 79),(R (R Z5811 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2047,(R Z7162 u74 74),Z2047,Z2047⟩,Z3177,(R Z4564 u100 100)⟩,⟨⟨Z1082,(R Z6204 u82 82),Z1082,Z1082⟩,⟨Z2318,(R (R Z7292 u82 82) u118 118),Z2318,Z2318⟩,Z3465,Z4800⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5273 u100 100),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1382,Z6640,Z1382,Z1382⟩,⟨(R u113 Z2575 113),(R Z7651 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3860⟩,⟨⟨(R u68 Z392 68),(R (R Z5478 u38 38) u102 102),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z7067 u74 74),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,(R u113 Z2953 113),Z4250⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6050,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2107,(R Z7195 u82 82),Z2107,Z2107⟩,(R u63 Z3237 63),(R (R Z4606 u38 38) u102 102)⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z6298,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2360,(R Z7427 u92 92),Z2360,Z2360⟩,Z3591,(R (R Z4869 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z5295,(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨Z1465,(R Z6710 u118 118),Z1465,Z1465⟩,⟨Z2669,(R (R Z7730 u116 116) u118 118),Z2669,Z2669⟩,Z3988⟩,⟨⟨(R u79 Z645 79),(R (R Z5673 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1762 u100 100),(R Z7098 u74 74),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z3013 u90 90),Z4310⟩,⟨⟨Z970,(R (R Z6124 u74 74) u92 92),Z970,Z970⟩,⟨Z2145,(R Z7218 u82 82),Z2145,Z2145⟩,(R u127 Z3260 127),Z4680⟩,⟨⟨(R Z1180 u88 88),(R Z6380 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2400 u102 102),(R (R Z7508 u88 88) u92 92),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3644,Z5071⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5343 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z6936,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R Z2778 u38 38),Z7793,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z4122⟩,⟨⟨Z695,(R (R (R Z5793 u38 38) u102 102) u103 103),Z695,Z695⟩,⟨Z1886,(R (R Z7126 u74 74) u118 118),Z1886,Z1886⟩,(R Z3092 u44 44),Z4454⟩,⟨⟨Z1051,(R Z6170 u82 82),Z1051,Z1051⟩,⟨(R Z2212 u44 44),(R Z7250 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3293 127),Z4768⟩,⟨⟨Z1273,(R Z6452 u92 92),Z1273,Z1273⟩,⟨(R u108 Z2491 108),(R Z7548 u88 88),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3722,(R (R Z5161 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5237 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1302 26),Z6578,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u113 Z2539 113),Z7604,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3795⟩,⟨⟨(R u79 Z334 79),(R Z5393 u103 103),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1550 u96 96),Z7021,(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R Z4218 u38 38) u102 102)⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R Z5815 u38 38) u102 102),(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨(R Z2056 u38 38),(R (R Z7171 u74 74) u116 116),(R Z2056 u38 38),(R Z2056 u38 38)⟩,Z3210,(R Z4578 u100 100)⟩,⟨⟨Z1086,(R (R Z6224 u82 82) u116 116),Z1086,Z1086⟩,⟨Z2342,(R (R Z7317 u88 88) u116 116),Z2342,Z2342⟩,Z3491,Z4806⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5278 u38 38) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1393 u75 75),Z6660,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u49 Z2598 49),(R Z7659 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3866⟩,⟨⟨(R u1 Z426 1),Z5496,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7083 u74 74) u88 88) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2965,Z4266⟩,⟨⟨Z917,(R Z6096 u118 118),Z917,Z917⟩,⟨Z2116,(R (R Z7202 u82 82) u88 88),Z2116,Z2116⟩,(R u127 Z3248 127),(R (R Z4618 u38 38) u102 102)⟩,⟨⟨Z1129,Z6328,Z1129,Z1129⟩,⟨Z2377,(R Z7459 u118 118),Z2377,Z2377⟩,Z3614,(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5309,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1478,(R Z6902 u82 82),Z1478,Z1478⟩,⟨(R u49 Z2707 49),Z7753,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z4002⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z5753 u38 38) u100 100) u102 102) u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R (R Z7108 u74 74) u92 92),Z1783,Z1783⟩,(R Z3017 u90 90),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨Z975,(R Z6132 u74 74),Z975,Z975⟩,⟨Z2155,(R (R Z7227 u82 82) u92 92),Z2155,Z2155⟩,Z3264,Z4692⟩,⟨⟨(R u32 Z1190 32),(R Z6398 u88 88),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7515 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3665,Z5081⟩⟩,⟨⟨⟨Z284,(R Z5353 u100 100),Z284,Z284⟩,⟨(R u26 Z1506 26),(R (R Z6947 u88 88) u92 92),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 Z2815 63),(R Z7832 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4138⟩,⟨⟨Z717,(R (R Z5798 u38 38) u102 102),Z717,Z717⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z7133 u74 74),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R Z3097 u44 44),Z4464⟩,⟨⟨Z1058,(R (R Z6178 u82 82) u88 88),Z1058,Z1058⟩,⟨(R Z2241 u75 75),(R Z7258 u82 82),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3324,Z4781⟩,⟨⟨(R Z1283 u90 90),(R Z6472 u92 92),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2518 49),(R Z7553 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3741,Z5190⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18166 ok18166)
