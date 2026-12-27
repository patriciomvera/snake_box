import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s17715 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 963865983540953134) (lf 90119) (lf 90119)) (node (lf 128657491853515) (lf 6979780628) (lf 128657491853515) (lf 128657491853515)) (lf 114852675792889672121417788) (lf 112155286667288)) (node (node (lf 12550643867) (lf 117661166649428) (lf 12550643867) (lf 12550643867)) (node (lf 12618104419557713788950) (lf 120952453627964) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3375389) (lf 819740897712603164)) (node (node (lf 15436529831) (lf 972882534281707562) (lf 15436529831) (lf 15436529831)) (lf 761945) (lf 3244397) (lf 100059182366760)) (node (node (lf 137451705688218) (lf 118753161838600) (lf 137451705688218) (lf 137451705688218)) (lf 8855513644349823500462) (lf 79170474704912) (lf 1135039055815114792))) (node (node (node (lf 5033517067) (lf 9150503894947532996662) (lf 5033517067) (lf 5033517067)) (node (lf 51132458639373) (lf 1062970465587003412) (lf 51132458639373) (lf 51132458639373)) (lf 2105591) (lf 1080963973643681816)) (node (node (lf 120957017759898) (lf 1117005965339295822) (lf 120957017759898) (lf 120957017759898)) (node (lf 5973385241) (lf 1062968266563715140) (lf 5973385241) (lf 5973385241)) (lf 3162419) (lf 927827290380140572)) (node (node (lf 59927477723179) (lf 14966128700) (lf 59927477723179) (lf 59927477723179)) (lf 16040911015) (lf 3416479) (lf 1116988373152940072)) (node (node (lf 1581247) (lf 129749620686856) (lf 1581247) (lf 1581247)) (lf 16980582643) (lf 918844284810657808) (lf 109963645501484))) (node (node (node (lf 1187857) (lf 9298276008120105762874) (lf 1187857) (lf 1187857)) (node (lf 1071978770998018190) (lf 93462515351594) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1056881) (lf 1135012667535654936)) (node (node (lf 1269903) (lf 122608834625544) (lf 1269903) (lf 1269903)) (lf 9224371956933029675210) (lf 3547567) (lf 9150422815860589019164)) (node (node (lf 16174817425) (lf 1062968272133914712) (lf 16174817425) (lf 16174817425)) (lf 16040943819) (lf 109960826650640) (lf 927847081589604392)) (node (node (lf 680003) (lf 120952453529612) (lf 680003) (lf 680003)) (lf 16577650871) (lf 1080943082922999824) (lf 113263120072748))) (node (node (node (lf 5838921751) (lf 1116998268757901376) (lf 5838921751) (lf 5838921751)) (node (lf 16242098387) (lf 129749620326456) (lf 16242098387) (lf 16242098387)) (lf 3350935) (lf 1117005965339246616)) (node (node (lf 270353) (lf 122608834625556) (lf 270353) (lf 270353)) (lf 8389369885) (lf 3359067) (lf 918820091528314908)) (node (node (lf 66524816023607) (lf 120952453234696) (lf 66524816023607) (lf 66524816023607)) (lf 138554573168874) (lf 79167790317584) (lf 112155823800360)) (node (node (lf 14497161414) (lf 1062960569982205964) (lf 14497161414) (lf 14497161414)) (lf 8255135803) (lf 100059182333976) (lf 131948912214060)))) (node (node (node (node (lf 4764803079) (lf 1135002771931168814) (lf 4764803079) (lf 4764803079)) (node (lf 6241755211) (lf 118753161871380) (lf 6241755211) (lf 6241755211)) (lf 139105067180253) (lf 119852807585816)) (node (node (lf 33537051025429) (lf 138551887888468) (lf 33537051025429) (lf 33537051025429)) (node (lf 135804250415303) (lf 1062958370958917692) (lf 135804250415303) (lf 135804250415303)) (lf 3359007) (lf 918820090991149084)) (node (node (lf 57728185999369) (lf 118760074313778) (lf 57728185999369) (lf 57728185999369)) (lf 1925351) (lf 3506545) (lf 112155286667304)) (node (node (lf 68723839311931) (lf 4563894280) (lf 68723839311931) (lf 68723839311931)) (lf 13577380161132323242088) (lf 1116971880478507024) (lf 95663149137964))) (node (node (node (lf 42334217707533) (lf 900825491073138746) (lf 42334217707533) (lf 42334217707533)) (node (lf 129757137707210) (lf 91264028966950) (lf 129757137707210) (lf 129757137707210)) (lf 2056431) (lf 109963645501464)) (node (node (lf 270363) (lf 981902372551442516) (lf 270363) (lf 270363)) (node (lf 14564376776) (lf 1062968266563846232) (lf 14564376776) (lf 14564376776)) (lf 3424567) (lf 1080949679992438812)) (node (node (lf 1433647) (lf 122610311200836) (lf 1433647) (lf 1433647)) (lf 1108016365720617126) (lf 3359103) (lf 918834384642424872)) (node (node (lf 1581121) (lf 120952453234700) (lf 1581121) (lf 1581121)) (lf 16913465586) (lf 1080973871396290576) (lf 1080966172666970156))) (node (node (node (lf 3422724115) (lf 1080973874617516096) (lf 3422724115) (lf 3422724115)) (node (lf 925775) (lf 972870983906459690) (lf 925775) (lf 925775)) (lf 17249050865) (lf 117661166649368)) (node (node (lf 1826967) (lf 14966128648) (lf 1826967) (lf 1826967)) (lf 1810525) (lf 3293509) (lf 864776895999770652)) (node (node (lf 16107700368) (lf 93461307031560) (lf 16107700368) (lf 16107700368)) (lf 1941613) (lf 963849490866044944) (lf 1080969471201902632)) (node (node (lf 11953940565911115702338) (lf 115454224334860) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 66527500640313) (lf 85764591550488) (lf 136352864600108))) (node (node (node (lf 48929945329673) (lf 9298276011418640646208) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933972369477) (lf 120952453627960) (lf 48933972369477) (lf 48933972369477)) (lf 3293449) (lf 131948912214040)) (node (node (lf 12953329809) (lf 122610311200788) (lf 12953329809) (lf 12953329809)) (lf 139103053766861) (lf 3375457) (lf 9150503880653881835548)) (node (node (lf 35737953443865) (lf 91263491948552) (lf 35737953443865) (lf 35737953443865)) (lf 1957999) (lf 918813493921382416) (lf 113255335444520)) (node (node (lf 14497161414) (lf 91263223513108) (lf 14497161414) (lf 14497161414)) (lf 16980598971) (lf 113254932480024) (lf 1117010363385823276)))) (node (node (node (node (lf 22541666230281) (lf 864791189650931766) (lf 22541666230281) (lf 22541666230281)) (node (lf 42336231399437) (lf 118753161936916) (lf 42336231399437) (lf 42336231399437)) (lf 16980484317) (lf 109962840096792)) (node (node (lf 51131384569877) (lf 8855365009061525962828) (lf 51131384569877) (lf 51131384569877)) (node (lf 1777753) (lf 120953259130940) (lf 1777753) (lf 1777753)) (lf 3309863) (lf 1116978477548240924)) (node (node (lf 90068884532266470469812234) (lf 14965833784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 7315726437) (lf 3424633) (lf 119852807585832)) (node (node (lf 35738221912093) (lf 129749620326408) (lf 35738221912093) (lf 35738221912093)) (lf 1990771) (lf 8855256889685120040976) (lf 864791188308672556))) (node (node (node (lf 9887797121271134789642) (lf 9298023806540972556346) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 129757137707210) (lf 91264028999718) (lf 129757137707210) (lf 129757137707210)) (lf 9445859000902036996286) (lf 1116994970222805016)) (node (node (lf 516111) (lf 1080983764853276756) (lf 516111) (lf 516111)) (lf 16644776136) (lf 3473723) (lf 7527055294175667142684)) (node (node (lf 11745452175) (lf 1004421477447696454) (lf 11745452175) (lf 11745452175)) (lf 13282196222757368004648) (lf 131948912214051) (lf 1116992771199516712)) (node (node (lf 11806492703664705601592) (lf 91266444738572) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16712130803) (lf 918813494458548240) (lf 918839882200645676))) (node (node (node (lf 46731190542357) (lf 9150503900445091135552) (lf 46731190542357) (lf 46731190542357)) (node (lf 925713) (lf 8707836073776157229098) (lf 925713) (lf 925713)) (lf 17248952513) (lf 927853678659469336)) (node (node (lf 1318945) (lf 118760074313740) (lf 1318945) (lf 1318945)) (lf 6241869853) (lf 3227975) (lf 918844285615964188)) (node (node (lf 31339772698647) (lf 118753161478152) (lf 31339772698647) (lf 31339772698647)) (lf 68726792233005) (lf 1134986279256260624) (lf 113263120072744)) (node (node (lf 118211393167559) (lf 129749620326412) (lf 118211393167559) (lf 118211393167559)) (lf 113643749955258445145505848) (lf 918820090991050776) (lf 1080976068271767596))) (node (node (node (lf 84628054252196339615170568) (lf 1080976074177642572) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 46734814781461) (lf 118754235842616) (lf 46734814781461) (lf 46734814781461)) (lf 3375377) (lf 1117010363385823256)) (node (node (lf 1368103) (lf 105014500982822) (lf 1368103) (lf 1368103)) (lf 138553297944780) (lf 3490145) (lf 963856087936303132)) (node (node (lf 11511056563710617518104) (lf 93462246801416) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 16175194343) (lf 1116971880478474256) (lf 117653516222504)) (node (node (lf 99740291179273090748661770) (lf 93462515236884) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16846250171) (lf 131948911853592) (lf 1135039055815114796)))) (node (node (node (node (lf 1188972293469110281) (lf 918844287360794678) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 5167947789) (lf 1062964968028782612) (lf 5167947789) (lf 5167947789)) (lf 1007727) (lf 918834384642424856)) (node (node (lf 85837127663781805736280076) (lf 1117004865827668044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8120901719) (lf 990902974870536260) (lf 8120901719) (lf 8120901719)) (lf 3522861) (lf 837755296490553372)) (node (node (lf 15704899755) (lf 122610042732600) (lf 15704899755) (lf 15704899755)) (lf 7047274567) (lf 3187075) (lf 918829986595848232)) (node (node (lf 532543) (lf 118754235842568) (lf 532543) (lf 532543)) (lf 2056435) (lf 8855274904083629555728) (lf 1080963973643681836))) (node (node (node (lf 5301985295) (lf 1135017069743407162) (lf 5301985295) (lf 5301985295)) (node (lf 131405532717255) (lf 972868785957175334) (lf 131405532717255) (lf 131405532717255)) (lf 8658067521) (lf 105558753935384)) (node (node (lf 1319055) (lf 14965440520) (lf 1319055) (lf 1319055)) (lf 12765696388745191309338) (lf 3408193) (lf 7527091322972686172188)) (node (node (lf 8781505959233624260750) (lf 122609103339594) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16040960235) (lf 783705503086870544) (lf 1080966172666970152)) (node (node (lf 140750441922720) (lf 4026990604) (lf 140750441922720) (lf 140750441922720)) (lf 16577880279) (lf 9150512881256066826256) (lf 1080969471201902636))) (node (node (node (lf 1677910035) (lf 9298086860234290741312) (lf 1677910035) (lf 1677910035)) (node (lf 102158438002440724053245970) (lf 108856349261880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3227907) (lf 1117004865827602456)) (node (node (lf 270365) (lf 122606686879764) (lf 270365) (lf 270365)) (lf 8389369941) (lf 3342675) (lf 1080973872201596956)) (node (node (lf 135252682399894) (lf 93461307097096) (lf 135252682399894) (lf 135252682399894)) (lf 139104396091627) (lf 7526974222785304559632) (lf 131954818023464)) (node (node (lf 117661570236615) (lf 129749620391948) (lf 117661570236615) (lf 117661570236615)) (lf 140754200477912) (lf 1080949679992307736) (lf 1080977167783411756))) (node (node (node (lf 1946378251) (lf 981897981886939214) (lf 1946378251) (lf 1946378251)) (node (lf 51132995510293) (lf 129749620686904) (lf 51132995510293) (lf 51132995510293)) (lf 3326229) (lf 1135039055815114776)) (node (node (lf 127005875364007) (lf 1004418176765280294) (lf 127005875364007) (lf 127005875364007)) (lf 138553297830044) (lf 3178857) (lf 9298140883638609985564)) (node (node (lf 94905178124558541550600218) (lf 1062942977795899400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040943791) (lf 864770297587662864) (lf 138546787287080)) (node (node (lf 129207314784459) (lf 4563861524) (lf 129207314784459) (lf 129207314784459)) (lf 68726792364093) (lf 100059182366744) (lf 918844286823923758))))) (node (node (node (node (node (lf 155655) (lf 981880382318870574) (lf 155655) (lf 155655)) (node (lf 128657491869899) (lf 129749620293652) (lf 128657491869899) (lf 128657491869899)) (lf 14020102025498287898684) (lf 113254932512792)) (node (node (lf 14698127515) (lf 119860189937748) (lf 14698127515) (lf 14698127515)) (node (lf 12618104419557713690646) (lf 6979878972) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3391773) (lf 837755296490520604)) (node (node (lf 31338833174537) (lf 1004423674591936554) (lf 31338833174537) (lf 31338833174537)) (lf 1585337443753328672) (lf 3285391) (lf 102258474057768)) (node (node (lf 1126004372998013082) (lf 120952453529608) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1974385) (lf 963849490866208784) (lf 1135043453861691432))) (node (node (node (lf 24740957888523) (lf 1080963973643927606) (lf 24740957888523) (lf 24740957888523)) (node (lf 59928551661581) (lf 765703199876530214) (lf 59928551661581) (lf 59928551661581)) (lf 2105583) (lf 1116992771199516696)) (node (node (lf 120957017759898) (lf 1135020364117213262) (lf 120957017759898) (lf 120957017759898)) (node (lf 66526426865689) (lf 8707836091368343273546) (lf 66526426865689) (lf 66526426865689)) (lf 3277107) (lf 85767544471580)) (node (node (lf 59926403964941) (lf 122608834625604) (lf 59926403964941) (lf 59926403964941)) (lf 16577781959) (lf 3473789) (lf 837769590141796392)) (node (node (lf 1564859) (lf 3758260236) (lf 1564859) (lf 1564859)) (lf 2040051) (lf 927851484065415184) (lf 918836583665713196))) (node (node (node (lf 1140957193) (lf 918844288031883328) (lf 1140957193) (lf 1140957193)) (node (lf 8781650092016033906830) (lf 972870983906426922) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8657969217) (lf 112163608428568)) (node (node (lf 1564827) (lf 122609640030216) (lf 1564827) (lf 1564827)) (lf 9224371956933029675162) (lf 3178821) (lf 9297996768450533867548)) (node (node (lf 12886327440) (lf 122610311299164) (lf 12886327440) (lf 12886327440)) (lf 16846250187) (lf 918813493921251344) (lf 105558753935400)) (node (node (lf 1459212463857246274) (lf 6979780620) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 9150697582724241866934) (lf 1134986279256752144) (lf 13422460972))) (node (node (node (lf 14429905047) (lf 1135012667535818816) (lf 14429905047) (lf 14429905047)) (node (lf 16242131155) (lf 111055641018424) (lf 16242131155) (lf 16242131155)) (lf 3178761) (lf 1135020364117164056)) (node (node (lf 532513) (lf 122609103093780) (lf 532513) (lf 532513)) (lf 51132995575837) (lf 3391835) (lf 7896125283639350624284)) (node (node (lf 31339772715033) (lf 129749619998728) (lf 31339772715033) (lf 31339772715033)) (lf 131957302051020) (lf 819734300642836496) (lf 1080976068271767592)) (node (node (lf 14497161414) (lf 118754235842572) (lf 14497161414) (lf 14497161414)) (lf 16980599027) (lf 105557411561496) (lf 136347495596076)))) (node (node (node (node (lf 2617368583) (lf 900825490804703286) (lf 2617368583) (lf 2617368583)) (node (lf 7315497035) (lf 6979813396) (lf 7315497035) (lf 7315497035)) (lf 17249050861) (lf 131948911886360)) (node (node (lf 51129237069845) (lf 1117024662405972080) (lf 51129237069845) (lf 51129237069845)) (node (lf 9076798002144061571270) (lf 990902974870536252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3490079) (lf 927827290380107804)) (node (node (lf 1400875) (lf 122610311200818) (lf 1400875) (lf 1400875)) (lf 1990887) (lf 3539313) (lf 113254932512808)) (node (node (lf 33539064438813) (lf 118753161871368) (lf 33539064438813) (lf 33539064438813)) (lf 16175194349) (lf 1134986279256424464) (lf 1116988373152940076))) (node (node (node (lf 42334217805837) (lf 7527136375461634375738) (lf 42334217805837) (lf 42334217805837)) (node (lf 14765629642) (lf 972868784883171366) (lf 14765629642) (lf 14765629642)) (lf 2023663) (lf 918836583665713176)) (node (node (lf 270359) (lf 1080981565829988436) (lf 270359) (lf 270359)) (lf 16644776150) (lf 3277113) (lf 1116978477548273692)) (node (node (lf 11142328850567594852366) (lf 12818645060) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 66528037642281) (lf 3383707) (lf 927841584031383592)) (node (node (lf 35738222010401) (lf 765703198936973324) (lf 35738222010401) (lf 35738222010401)) (lf 8121147479) (lf 1117002668415320080) (lf 1116994970222805036))) (node (node (node (lf 5570207763) (lf 1117002671636545600) (lf 5570207763) (lf 5570207763)) (node (lf 647185) (lf 93465468174378) (lf 647185) (lf 647185)) (lf 17249050817) (lf 131954818023448)) (node (node (lf 1564815) (lf 14965440524) (lf 1564815) (lf 1564815)) (lf 6241869909) (lf 3342661) (lf 8855301932278463594524)) (node (node (lf 11289920813158002606098) (lf 3758194696) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 68727060930637) (lf 981863889643962384) (lf 1116998268757737512)) (node (node (lf 1630279) (lf 118753161871372) (lf 1630279) (lf 1630279)) (lf 13872528070710259417176) (lf 85764859985944) (lf 138551887888428))) (node (node (node (lf 48932092846101) (lf 927853686846767180) (lf 48932092846101) (lf 48932092846101)) (node (lf 48933972369429) (lf 6979878968) (lf 48933972369429) (lf 48933972369429)) (lf 3326217) (lf 136347495596056)) (node (node (lf 319523) (lf 14966128660) (lf 319523) (lf 319523)) (lf 121510733389981) (lf 3408225) (lf 9298077833243826683932)) (node (node (lf 66524816023593) (lf 972868784883023880) (lf 66524816023593) (lf 66524816023593)) (lf 7584210991) (lf 927820693310341136) (lf 1080977167783411752)) (node (node (lf 1769673) (lf 91263491948564) (lf 1769673) (lf 1769673)) (lf 16846315739) (lf 5637472280) (lf 1080983764853276716)))) (node (node (node (node (lf 1188963496839159814) (lf 8855301946572114755638) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 59928551710733) (lf 120952453627924) (lf 59928551710733) (lf 59928551710733)) (lf 1153060609606910172) (lf 95663149137944)) (node (node (lf 51131384569869) (lf 963882476215369804) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973401685) (lf 1062970465587003452) (lf 5973401685) (lf 5973401685)) (lf 3326247) (lf 1134992876326158364)) (node (node (lf 129205167055019) (lf 122608834625592) (lf 129205167055019) (lf 129205167055019)) (lf 7047258181) (lf 3449251) (lf 131948911886376)) (node (node (lf 68723839311917) (lf 118753161936904) (lf 68723839311917) (lf 68723839311917)) (lf 8255332435) (lf 9150404794865009737744) (lf 918834384642424876))) (node (node (node (lf 3154255887) (lf 918844287629230138) (lf 3154255887) (lf 3154255887)) (node (lf 15839494349) (lf 972868784883204134) (lf 15839494349) (lf 15839494349)) (lf 8658067577) (lf 109964048203800)) (node (node (lf 10551816850932691550222) (lf 1135026961187029076) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 51133398278219) (lf 3506491) (lf 783712102706954268)) (node (node (lf 16040452267) (lf 1004423676470984774) (lf 16040452267) (lf 16040452267)) (lf 7315742795) (lf 702640708586242064) (lf 1135007169977434152)) (node (node (lf 96718788228421268288241696) (lf 93462246801420) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16712130791) (lf 8855355968876922372112) (lf 927847081589604396))) (node (node (node (lf 1243008891927830546) (lf 9298077853035035983936) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1728595) (lf 118753161838642) (lf 1728595) (lf 1728595)) (lf 3162371) (lf 112155823800344)) (node (node (lf 2214830105) (lf 122610311200780) (lf 2214830105) (lf 2214830105)) (lf 51133398294557) (lf 3162443) (lf 927851484870721564)) (node (node (lf 93696104730989123407757334) (lf 120952453169160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 110016824881924623630630988) (lf 702640709391581200) (lf 13422460968)) (node (node (lf 127007486189767) (lf 111055641018380) (lf 127007486189767) (lf 127007486189767)) (lf 13872528070709319761976) (lf 927827290380009496) (lf 1117004865827602476))) (node (node (node (lf 84628054252200188107210760) (lf 1117004871196672076) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 51133264076869) (lf 1062968266563715128) (lf 51133264076869) (lf 51133264076869)) (lf 3440913) (lf 1080983764853276696)) (node (node (lf 30239724216359) (lf 122606687027238) (lf 30239724216359) (lf 30239724216359)) (lf 121510666272924) (lf 3514795) (lf 981870486714220572)) (node (node (lf 33539064487979) (lf 93462515236872) (lf 33539064487979) (lf 33539064487979)) (lf 16175194319) (lf 1134986279256391696) (lf 119852807913512)) (node (node (lf 99740291233316286277107722) (lf 972870983906312212) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16846119099) (lf 136347495235608) (lf 1135043453861691436)))) (node (node (node (node (lf 2885787659) (lf 1080973873946427446) (lf 2885787659) (lf 2885787659)) (node (lf 6241755149) (lf 990910671452045332) (lf 6241755149) (lf 6241755149)) (lf 974959) (lf 927841584031383576)) (node (node (lf 85837127663780156267462668) (lf 1135019264605585484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5973401625) (lf 1062960569982206020) (lf 5973401625) (lf 5973401625)) (lf 3359023) (lf 864776894657429532)) (node (node (lf 15704998059) (lf 14966128696) (lf 15704998059) (lf 15704998059)) (lf 7047274535) (lf 3219847) (lf 927837185984806952)) (node (node (lf 516155) (lf 1062968266563715080) (lf 516155) (lf 516155)) (lf 1990867) (lf 900825488254566416) (lf 1116992771199516716))) (node (node (node (lf 11745239183) (lf 918836584202731578) (lf 11745239183) (lf 11745239183)) (node (lf 1071978770998051014) (lf 8707836071577133973542) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8658034801) (lf 963875879145439256)) (node (node (lf 1564833) (lf 122606686879752) (lf 1564833) (lf 1564833)) (lf 138003542139083) (lf 3440961) (lf 7084387479601361141788)) (node (node (lf 12953444497) (lf 1004421478253002834) (lf 12953444497) (lf 12953444497)) (lf 16846266603) (lf 819734300642705424) (lf 1116994970222805032)) (node (node (lf 565315) (lf 4563861516) (lf 565315) (lf 565315)) (lf 16577880247) (lf 9298086833846011674640) (lf 1116998268757737516))) (node (node (node (lf 1677910023) (lf 963875879145603136) (lf 1677910023) (lf 1677910023)) (node (lf 133605361377491) (lf 111055640952888) (lf 133605361377491) (lf 133605361377491)) (lf 3260675) (lf 1135019264605519896)) (node (node (lf 2214797329) (lf 122606955347988) (lf 2214797329) (lf 2214797329)) (lf 6241820701) (lf 3359063) (lf 1117002669220626460)) (node (node (lf 1107989974220062870) (lf 3758260232) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 132507057873101) (lf 7600761199080276983824) (lf 136352864600104)) (node (node (lf 126457663258823) (lf 1062958370958917644) (lf 126457663258823) (lf 126457663258823)) (lf 2056315) (lf 1116978477548142616) (lf 1117005965339246636))) (node (node (node (lf 3959660571) (lf 1080977173689270350) (lf 3959660571) (lf 3959660571)) (node (lf 1761367) (lf 111055641018428) (lf 1761367) (lf 1761367)) (lf 3375385) (lf 1135043453861691416)) (node (node (lf 12215238823) (lf 1004421475300212774) (lf 12215238823) (lf 12215238823)) (lf 1827035) (lf 3211625) (lf 9298239962830412316700)) (node (node (lf 138001260044443) (lf 4026941448) (lf 138001260044443) (lf 138001260044443)) (lf 16040911055) (lf 109960826814480) (lf 1080983764853276712)) (node (node (lf 129207314800843) (lf 115454224302100) (lf 129207314800843) (lf 129207314800843)) (lf 14020102025499227553884) (lf 102258474057752) (lf 109962840408110))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1080959575597416494) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1679437) (lf 4563894292) (lf 1679437) (lf 1679437)) (lf 16980599021) (lf 5637505048)) (node (node (lf 14698373275) (lf 131954818023508) (lf 14698373275) (lf 14698373275)) (node (lf 119311441748167) (lf 129749620391996) (lf 119311441748167) (lf 119311441748167)) (lf 3490077) (lf 864776894657396764)) (node (node (lf 57728185999399) (lf 12818350130) (lf 57728185999399) (lf 57728185999399)) (lf 843877) (lf 3457393) (lf 105557411594280)) (node (node (lf 35738222026797) (lf 6979780616) (lf 35738222026797) (lf 35738222026797)) (lf 7584211053) (lf 981863889644126224) (lf 864786790262095916))) (node (node (node (lf 24740957921293) (lf 1116992771199762486) (lf 24740957921293) (lf 24740957921293)) (node (lf 59929625468941) (lf 765703203097755686) (lf 59929625468941) (lf 59929625468941)) (lf 2105567) (lf 1135007169977434136)) (node (node (lf 14765236378) (lf 9150666037728258162766) (lf 14765236378) (lf 14765236378)) (node (lf 8120901657) (lf 8117540285406610391122) (lf 8120901657) (lf 8120901657)) (lf 3326259) (lf 963856087935975452)) (node (node (lf 59927477723149) (lf 122609640030276) (lf 59927477723149) (lf 59927477723149)) (lf 16577781927) (lf 3506557) (lf 864791188308672552)) (node (node (lf 1564855) (lf 4026695692) (lf 1564855) (lf 1564855)) (lf 2072819) (lf 109960827142160) (lf 102260219002924))) (node (node (node (lf 10035172900632860393480) (lf 927851487286640704) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 647245) (lf 93465468141610) (lf 647245) (lf 647245)) (lf 1056833) (lf 113263120072728)) (node (node (lf 1826971) (lf 122610042732552) (lf 1826971) (lf 1826971)) (lf 9224371956933029609626) (lf 3195205) (lf 900825489059872796)) (node (node (lf 16107700398) (lf 1342275592) (lf 16107700398) (lf 16107700398)) (lf 16846250155) (lf 927820693310210064) (lf 963875879145439272)) (node (node (lf 1459221259950268482) (lf 129749620293644) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 2039929) (lf 9150666003643397701648) (lf 117661166649388))) (node (node (node (lf 14362787991) (lf 9150666030031676768320) (lf 14362787991) (lf 14362787991)) (node (lf 133055538446547) (lf 115454224400440) (lf 133055538446547) (lf 133055538446547)) (lf 3211529) (lf 117653516222488)) (node (node (lf 10805813393) (lf 122609640030228) (lf 10805813393) (lf 10805813393)) (lf 68725718556701) (lf 3490139) (lf 8043699236229295472668)) (node (node (lf 66524279136297) (lf 765703198936973320) (lf 66524279136297) (lf 66524279136297)) (lf 138554371817676) (lf 864770297587630096) (lf 1117004865827602472)) (node (node (lf 1646790) (lf 1062968266563715084) (lf 1646790) (lf 1646790)) (lf 16980599019) (lf 13422100504) (lf 138546787287084)))) (node (node (node (node (lf 4765048839) (lf 7527136373262611120182) (lf 4765048839) (lf 4765048839)) (node (lf 5167996941) (lf 129749620326420) (lf 5167996941) (lf 5167996941)) (lf 17249050845) (lf 136347495268376)) (node (node (lf 33537050976269) (lf 1135039060915486832) (lf 33537050976269) (lf 33537050976269)) (node (lf 9076798002144061472918) (lf 118754235842620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522847) (lf 85767544438812)) (node (node (lf 32438747504683) (lf 129757338239026) (lf 32438747504683) (lf 32438747504683)) (lf 1990891) (lf 3252619) (lf 5637505064)) (node (node (lf 68723570860077) (lf 120952453562376) (lf 68723570860077) (lf 68723570860077)) (lf 17248952557) (lf 783705505637187600) (lf 1135002771930857516))) (node (node (node (lf 9887797112474236461066) (lf 8855301948771138011194) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 15839371466) (lf 990883183661088806) (lf 15839371466) (lf 15839371466)) (lf 2023615) (lf 102260219002904)) (node (node (lf 221207) (lf 1117010363385823316) (lf 221207) (lf 221207)) (lf 136354006221000) (lf 3359035) (lf 1134992876326191132)) (node (node (lf 11142328850567594819598) (lf 14966128708) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 13282196226605860044900) (lf 3441023) (lf 100061195714600)) (node (node (lf 70922862567481) (lf 91263223513100) (lf 70922862567481) (lf 70922862567481)) (lf 8121147447) (lf 1135017066924834832) (lf 1135009369000722476))) (node (node (node (lf 5570453523) (lf 1135017070146060352) (lf 5570453523) (lf 5570453523)) (node (lf 925773) (lf 8707755008982864412714) (lf 925773) (lf 925773)) (lf 17249018097) (lf 136352864600088)) (node (node (lf 1826959) (lf 105014500835340) (lf 1826959) (lf 1826959)) (lf 6241869901) (lf 3162439) (lf 9150449837458353291292)) (node (node (lf 1499191) (lf 4026630152) (lf 1499191) (lf 1499191)) (lf 68727060930605) (lf 1080943082922508304) (lf 1135012667535654952)) (node (node (lf 12027736546106338197510) (lf 120952453562380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13872528070710259286072) (lf 864776894657298456) (lf 927853678659469356))) (node (node (node (lf 48932092846089) (lf 112163608494156) (lf 48932092846089) (lf 48932092846089)) (node (lf 51132995625029) (lf 129749620391992) (lf 51132995625029) (lf 51132995625029)) (lf 3293453) (lf 138546787287064)) (node (node (lf 352291) (lf 129757338238996) (lf 352291) (lf 352291)) (lf 139103053766813) (lf 3440993) (lf 927827290783072284)) (node (node (lf 66524816023577) (lf 990883183660941320) (lf 66524816023577) (lf 66524816023577)) (lf 7449731119) (lf 79170474672144) (lf 1117005965339246632)) (node (node (lf 1663051) (lf 972868784883023892) (lf 1663051) (lf 1663051)) (lf 16846315707) (lf 117653515862040) (lf 1135026961187029036)))) (node (node (node (node (lf 1188972292932182022) (lf 9150449851752004452406) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 6241755205) (lf 129749620391956) (lf 6241755205) (lf 6241755205)) (lf 1056887) (lf 864791188308672536)) (node (node (lf 85837127537679366701088780) (lf 981896874993287244) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 66526426882133) (lf 129749620686908) (lf 66526426882133) (lf 66526426882133)) (lf 3162411) (lf 783712100156801052)) (node (node (lf 12483674283) (lf 122609640030264) (lf 12483674283) (lf 12483674283)) (lf 7315693637) (lf 3506553) (lf 136347495268392)) (node (node (lf 68723839311901) (lf 120952453627912) (lf 68723839311901) (lf 68723839311901)) (lf 7718199347) (lf 7600896307069098344464) (lf 927841584031383596))) (node (node (node (lf 3154239499) (lf 109963645714490) (lf 3154239499) (lf 3154239499)) (node (lf 5302214727) (lf 990883183661121574) (lf 5302214727) (lf 5302214727)) (lf 8658067569) (lf 918839882200645656)) (node (node (lf 1319067) (lf 1117024657037197396) (lf 1319067) (lf 1319067)) (lf 67626206978131) (lf 3350935) (lf 6863008536317934354460)) (node (node (lf 11745419407) (lf 972888583004946506) (lf 11745419407) (lf 11745419407)) (lf 7315742763) (lf 79167521751056) (lf 927843783054671912)) (node (node (lf 11806492703664705601568) (lf 972870983906312204) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16712130775) (lf 927820693713305616) (lf 105558753935404))) (node (node (node (lf 1243039678253408274) (lf 927847081992372288) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 50033618231379) (lf 6979813426) (lf 50033618231379) (lf 50033618231379)) (lf 3187075) (lf 963882476215304216)) (node (node (lf 2214830097) (lf 14966128652) (lf 2214830097) (lf 2214830097)) (lf 68725718605853) (lf 3195211) (lf 109961632448540)) (node (node (lf 104465886920854) (lf 6979420168) (lf 104465886920854) (lf 104465886920854)) (lf 110016382146554406048989228) (lf 702640709660016656) (lf 117661166649384)) (node (node (lf 127008023060679) (lf 118753161936908) (lf 127008023060679) (lf 127008023060679)) (lf 16712130777) (lf 85767544340504) (lf 1135019264605519916))) (node (node (node (lf 84628054252200188107194376) (lf 1135019269706186828) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 51133264076821) (lf 120953259130936) (lf 51133264076821) (lf 51133264076821)) (lf 3457297) (lf 1135026961187029016)) (node (node (lf 88859811084653856798556166) (lf 105014501015590) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 138553297944732) (lf 3539297) (lf 1080949679992766492)) (node (node (lf 33539064422427) (lf 972870983906312200) (lf 33539064422427) (lf 33539064422427)) (lf 16175194287) (lf 819734300642869264) (lf 131948912214056)) (node (node (lf 120410416455883) (lf 4026941460) (lf 120410416455883) (lf 120410416455883)) (lf 9298289549712696230074) (lf 138546786926616) (lf 819750795330633774)))) (node (node (node (node (lf 5033271307) (lf 1117002670965456950) (lf 5033271307) (lf 5033271307)) (node (lf 7315496973) (lf 118754235842580) (lf 7315496973) (lf 7315496973)) (lf 14093889000144529899582) (lf 100061195714584)) (node (node (lf 85837127663781805736230924) (lf 9298140910026889052236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 66526426882073) (lf 990907372917112900) (lf 66526426882073) (lf 66526426882073)) (lf 3457327) (lf 109961632120860)) (node (node (lf 128655344124075) (lf 12818350140) (lf 128655344124075) (lf 128655344124075)) (lf 6912794663) (lf 3375485) (lf 95663149137960)) (node (node (lf 516151) (lf 120953259130888) (lf 516151) (lf 516151)) (lf 16577880275) (lf 9150449830861283524624) (lf 1135007169977434156))) (node (node (node (lf 13892722831) (lf 9298077849736501100602) (lf 13892722831) (lf 13892722831)) (node (lf 999912930287337614) (lf 990883184466690086) (lf 999912930287337614) (lf 999912930287337614)) (lf 1056889) (lf 1080969471201902616)) (node (node (lf 1826977) (lf 14965735432) (lf 1826977) (lf 1826977)) (lf 138003407855819) (lf 3506497) (lf 900822190524940316)) (node (node (lf 16174817455) (lf 122609640210514) (lf 16174817455) (lf 16174817455)) (lf 15906726091) (lf 837748699420622864) (lf 109964048203816)) (node (node (lf 581699) (lf 111055640920076) (lf 581699) (lf 581699)) (lf 16577781975) (lf 963849490866536464) (lf 1135012667535654956))) (node (node (node (lf 3691192343) (lf 981890277923520576) (lf 3691192343) (lf 3691192343)) (node (lf 133055538446547) (lf 118753161871416) (lf 133055538446547) (lf 133055538446547)) (lf 3285391) (lf 113255335444504)) (node (node (lf 4362346521) (lf 14965768212) (lf 4362346521) (lf 4362346521)) (lf 8389369933) (lf 3424599) (lf 1135017067730141212)) (node (node (lf 35737953558569) (lf 4026695688) (lf 35737953558569) (lf 35737953558569)) (lf 139104127639757) (lf 702640712344371216) (lf 138551887888424)) (node (node (lf 126458200129735) (lf 972888576092618764) (lf 126458200129735) (lf 126458200129735)) (lf 8389615707) (lf 1134992876326060056) (lf 1135020364117164076))) (node (node (node (lf 6107144219) (lf 1117005970708299854) (lf 6107144219) (lf 6107144219)) (node (lf 12618104419557713788998) (lf 115454224400444) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3424537) (lf 85764860084252)) (node (node (lf 126456052433063) (lf 1004423674323501094) (lf 126456052433063) (lf 126456052433063)) (lf 1827031) (lf 3309929) (lf 9298275991627431346204)) (node (node (lf 104466155389082) (lf 4026990600) (lf 104466155389082) (lf 104466155389082)) (lf 16040911023) (lf 918813493921415184) (lf 1117012562409111592)) (node (node (lf 1053962173398221003) (lf 118753161838612) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 14020102025499227553852) (lf 105557411594264) (lf 918829987132964910))))) (node (node (node (node (node (lf 2617319431) (lf 1116988373153251374) (lf 2617319431) (lf 2617319431)) (node (lf 5167996997) (lf 108856349261844) (lf 5167996997) (lf 5167996997)) (lf 16980599005) (lf 117653515894808)) (node (node (lf 1286173) (lf 136352864600148) (lf 1286173) (lf 1286173)) (node (lf 135804250415315) (lf 108858631045180) (lf 135804250415315) (lf 135804250415315)) (lf 3522845) (lf 109961632088092)) (node (node (lf 57727112241161) (lf 122609640030258) (lf 57727112241161) (lf 57727112241161)) (lf 106994141370981130044981282) (lf 3482023) (lf 13422133288)) (node (node (lf 35738222026781) (lf 129749620293640) (lf 35738222026781) (lf 35738222026781)) (lf 7584194665) (lf 1080943082922672144) (lf 109962840096812))) (node (node (node (lf 42333143965709) (lf 9298276005921082507318) (lf 42333143965709) (lf 42333143965709)) (node (lf 130306960629963) (lf 91263492096038) (lf 130306960629963) (lf 130306960629963)) (lf 2056439) (lf 864793387331960856)) (node (node (lf 14765260957) (lf 9298239990318203011150) (lf 14765260957) (lf 14765260957)) (node (lf 136903762043081) (lf 8707836095766389784658) (lf 136903762043081) (lf 136903762043081)) (lf 3359031) (lf 981870486713892892)) (node (node (lf 1351139265865949226) (lf 122610042732612) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 15503777959) (lf 3539325) (lf 109963377033256)) (node (node (lf 1564847) (lf 118753161543692) (lf 1564847) (lf 1564847)) (lf 2072825) (lf 981894679593959440) (lf 963872580610506796))) (node (node (node (lf 10738606222) (lf 109964048367680) (lf 10738606222) (lf 10738606222)) (node (lf 7583948877) (lf 1062942977796014122) (lf 7583948877) (lf 7583948877)) (lf 17249050873) (lf 13422460952)) (node (node (lf 1237135) (lf 122610311200776) (lf 1237135) (lf 1237135)) (lf 9224371956382669815962) (lf 3227973) (lf 7527136358968959959068)) (node (node (lf 16107552912) (lf 91262015340552) (lf 16107552912) (lf 16107552912)) (lf 15772246187) (lf 79170474541072) (lf 981890277923356712)) (node (node (lf 1459221260487139394) (lf 4563894284) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 70926621024313) (lf 9298239956233342550032) (lf 131954818023468))) (node (node (node (lf 31337759285257) (lf 9298239982621621616704) (lf 31337759285257) (lf 31337759285257)) (node (lf 51133264076883) (lf 118753161936952) (lf 51133264076883) (lf 51133264076883)) (lf 3260681) (lf 119852807913496)) (node (node (lf 12953329821) (lf 118760074313748) (lf 12953329821) (lf 12953329821)) (lf 68725718491165) (lf 3318163) (lf 8855355975473992138780)) (node (node (lf 66524279136281) (lf 91263223513096) (lf 66524279136281) (lf 66524279136281)) (lf 138554573168844) (lf 109960826781712) (lf 1135019264605519912)) (node (node (lf 14497161414) (lf 1062970465587003404) (lf 14497161414) (lf 14497161414)) (lf 16980599003) (lf 112155286634520) (lf 1080981565829988396)))) (node (node (node (node (lf 22541666164743) (lf 7600923349557583544374) (lf 22541666164743) (lf 22541666164743)) (node (lf 59928551710789) (lf 115454224400404) (lf 59928551710789) (lf 59928551710789)) (lf 141304224653533) (lf 138546786959384)) (node (node (lf 51129237020685) (lf 927853679062138956) (lf 51129237020685) (lf 51129237020685)) (node (lf 9076798001593970114710) (lf 1062968266563715132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407) (lf 1080949679992406044)) (node (node (lf 90068884478223274941366282) (lf 12818350136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16242262246) (lf 3375481) (lf 117653515894824)) (node (node (lf 68723570860061) (lf 6979813384) (lf 68723570860061) (lf 68723570860061)) (lf 140753663541484) (lf 7084369458605781860368) (lf 837769590141796396))) (node (node (node (lf 9887797121270329483274) (lf 9150449853951027707962) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 129757137707210) (lf 1062940778772758566) (lf 129757137707210) (lf 129757137707210)) (lf 1958111) (lf 1080966172666970136)) (node (node (lf 221199) (lf 1135024762163740756) (lf 221199) (lf 221199)) (lf 136354006221000) (lf 3391803) (lf 6862972507520915324956)) (node (node (lf 11745452199) (lf 1004418178912763974) (lf 11745452199) (lf 11745452199)) (lf 13282160193960349040680) (lf 109960826740752) (lf 1080963973643681832)) (node (node (lf 11806208975238779568160) (lf 972868784883023884) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7986667575) (lf 7600977371862391160848) (lf 109964048203820))) (node (node (node (lf 15944596496403) (lf 918839882737614912) (lf 15944596496403) (lf 15944596496403)) (node (lf 630801) (lf 972870984980430890) (lf 630801) (lf 630801)) (lf 17249018049) (lf 138551887888408)) (node (node (lf 8191210140627507527822) (lf 122609640030220) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 8389369947) (lf 3211591) (lf 9298023790048298139676)) (node (node (lf 31339772796967) (lf 4563501064) (lf 31339772796967) (lf 31339772796967)) (lf 62129722466349) (lf 1116971880478343184) (lf 112163608428584)) (node (node (lf 12027736550504384708614) (lf 6979813388) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13872496543862660726840) (lf 109961631989784) (lf 112155823800364))) (node (node (node (lf 84628054252200188107210772) (lf 981896882375311436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 51132995624981) (lf 990907372917112888) (lf 51132995624981) (lf 51132995624981)) (lf 3326221) (lf 1080981565829988376)) (node (node (lf 417827) (lf 860280998456541222) (lf 417827) (lf 417827)) (lf 139103053652125) (lf 3473761) (lf 8855364982673246896156)) (node (node (lf 66524279021593) (lf 1062940778772611080) (lf 66524279021593) (lf 66524279021593)) (lf 16175194347) (lf 1080943082922639376) (lf 1135020364117164072)) (node (node (lf 50033081294923) (lf 93462246801428) (lf 50033081294923) (lf 50033081294923)) (lf 16846250203) (lf 119852807553048) (lf 1117024657037197356)))) (node (node (node (node (lf 1188972293469052934) (lf 9298023804341949300790) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 7315497029) (lf 990907372917112852) (lf 7315497029) (lf 7315497029)) (lf 1007735) (lf 109963377033240)) (node (node (lf 85837127663781805736280084) (lf 1080976068271833164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 48934106603545) (lf 972888576092618820) (lf 48934106603545) (lf 48934106603545)) (lf 3309867) (lf 819740897712635932)) (node (node (lf 128655344124075) (lf 118760074313784) (lf 128655344124075) (lf 128655344124075)) (lf 1892455) (lf 3539321) (lf 138546786959400)) (node (node (lf 68723570745373) (lf 129749620391944) (lf 68723570745373) (lf 68723570745373)) (lf 2023667) (lf 837748701165731856) (lf 963870381587218476))) (node (node (node (lf 3154239495) (lf 1080973874214862906) (lf 3154239495) (lf 3154239495)) (node (lf 5302181903) (lf 91266444918822) (lf 5302181903) (lf 5302181903)) (lf 1056893) (lf 927847081589604376)) (node (node (lf 1319063) (lf 1135039055815114836) (lf 1319063) (lf 1319063)) (lf 12765696388745191374874) (lf 3375425) (lf 7084369465202851627036)) (node (node (lf 16040452263) (lf 1004423676739420234) (lf 16040452263) (lf 16040452263)) (lf 7181262891) (lf 79167790186512) (lf 102260219002920)) (node (node (lf 11806492703664705568800) (lf 93465468026892) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16712130743) (lf 8855364976076177129488) (lf 963875879145439276))) (node (node (node (lf 1243039678521843730) (lf 9150512907644345892928) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 63228026200147) (lf 4563894328) (lf 63228026200147) (lf 63228026200147)) (lf 3219847) (lf 1080976068271767576)) (node (node (lf 4362346525) (lf 105014500835348) (lf 4362346525) (lf 4362346525)) (lf 6241820749) (lf 3244363) (lf 981894680399265820)) (node (node (lf 135252682399910) (lf 129749619933192) (lf 135252682399910) (lf 135252682399910)) (lf 110016824868412175078228012) (lf 900805697044971536) (lf 119860189937704)) (node (node (lf 127008023109831) (lf 120952453627916) (lf 127008023109831) (lf 127008023109831)) (lf 17249018073) (lf 981870486713761816) (lf 113255335444524))) (node (node (node (lf 1269787) (lf 113263120121934) (lf 1269787) (lf 1269787)) (node (lf 48933972254741) (lf 1062970465587003448) (lf 48933972254741) (lf 48933972254741)) (lf 3277077) (lf 1117024657037197336)) (node (node (lf 88859811120682653817520134) (lf 122606687125542) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1135028616763637916) (lf 3309923) (lf 1134992876326518812)) (node (node (lf 94905178124558541550665754) (lf 93465468026888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943823) (lf 837748699420786704) (lf 136347495596072)) (node (node (lf 129206509478091) (lf 4026990612) (lf 129206509478091) (lf 129206509478091)) (lf 2072701) (lf 95660598984728) (lf 864786791604420654)))) (node (node (node (node (lf 2885804043) (lf 918834385179476022) (lf 2885804043) (lf 2885804043)) (node (lf 59929625468997) (lf 1062968266563715092) (lf 59929625468997) (lf 59929625468997)) (lf 2105595) (lf 963870381587218456)) (node (node (lf 10738704538) (lf 1080977167783460942) (lf 10738704538) (lf 10738704538)) (node (lf 8120901717) (lf 118754235842628) (lf 8120901717) (lf 8120901717)) (lf 3506479) (lf 918820090991181852)) (node (node (lf 33538124898317) (lf 118760074313788) (lf 33538124898317) (lf 33538124898317)) (lf 16040911047) (lf 3391869) (lf 1080959575597105192)) (node (node (lf 516143) (lf 1062970465587003400) (lf 516143) (lf 516143)) (lf 16846315731) (lf 9298023783451228373008) (lf 864793387331960876))) (node (node (node (lf 13892968591) (lf 1080966172667183162) (lf 13892968591) (lf 13892968591)) (node (lf 1071978770998050958) (lf 1062940778773151782) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8658034753) (lf 1116998268757737496)) (node (node (lf 1269911) (lf 14965833736) (lf 1269911) (lf 1269911)) (lf 138003407790235) (lf 3522881) (lf 8855274910680699322396)) (node (node (lf 16174669969) (lf 122610042863704) (lf 16174669969) (lf 16174669969)) (lf 15906726059) (lf 864770297587499024) (lf 918839882200645672)) (node (node (lf 614467) (lf 118753161838604) (lf 614467) (lf 614467)) (lf 16577781943) (lf 981863889644453904) (lf 112163608428588))) (node (node (node (lf 5838675991) (lf 1080969471202066496) (lf 5838675991) (lf 5838675991)) (node (lf 14631485651) (lf 6979813432) (lf 14631485651) (lf 14631485651)) (lf 3326211) (lf 1080977167783411736)) (node (node (lf 270361) (lf 14965833748) (lf 270361) (lf 270361)) (lf 6241755165) (lf 3490135) (lf 7600977378459460927516)) (node (node (lf 35737953558553) (lf 118753161543688) (lf 35737953558553) (lf 35737953558553)) (lf 139104396091597) (lf 8855139796094808195088) (lf 927853678659469352)) (node (node (lf 126458200178887) (lf 990902974870536204) (lf 126458200178887) (lf 126458200178887)) (lf 8389615675) (lf 2953117720) (lf 117653516222508))) (node (node (node (lf 6107389979) (lf 1135020369217814606) (lf 6107389979) (lf 6107389979)) (node (lf 12617969311018801217558) (lf 118753161936956) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3490073) (lf 783712100156768284)) (node (node (lf 15436464295) (lf 1062954526560845862) (lf 15436464295) (lf 15436464295)) (lf 1827023) (lf 3342697) (lf 95660598984744)) (node (node (lf 137451705688234) (lf 4563861512) (lf 137451705688234) (lf 137451705688234)) (lf 16040714415) (lf 927820693310373904) (lf 1117024657037197352)) (node (node (lf 128656686547147) (lf 120952453529620) (lf 128656686547147) (lf 128656686547147)) (lf 14020102025499227422780) (lf 13422133272) (lf 927837186387722286))))))
set_option maxRecDepth 524288 in
private def p17715 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c25a4c19516912d560c78b5496cb01ec1ef817896c70cfc08b4b619562100427184b896bf04340bc4b5d89ba0a0a5adc3e716b3020c5a04b5196a20ae25abc3af00c20a0a5aac3df05c210dc5a9c4eb09c60ffa117c1ed045d2d4626d8480969f02141624b4d8802121e2438526969701fc15c4b4988722ac25a3c32703b92d160608046968701f416a83dd0571149625a8524968307d4162451d83ea08fa057c3df080202bc28e849b02552cfe0e8823c967b0744120842b05192c3e06b8aed88862ac21bac375071d2ba62228ab095872b5404c4abd807a2cda406c07b0131188e22984c288ff11fc25e45e180fa0f7458d450989e21422296c36d025914ae1ee82b68a530c0c200852189c613aa28fc233045a07d417a451986e60902289c373071d14360e8828c8a0f10dc282c2e10605140e0dd8abc89e70a7c58744e7887a2bb2022c0d50089044e0d3811287cb0f9440644e58bc2188a260c19915d1128e0918ac2837b06f425141b7833206da095c19f0255043e076810e839f06f40e74153833a054a07bc0eb01ed03d607580f4825b067c09641f1837e07c20d9c199036506c60cc81b0835f06640d741c5837607120e4c1bb039109660e08258839b06f40e644898982122225fc4c1097d12662608498816713cc059448589e6121225ac4f309c911fe279847e800b12d4002446f896a11ba235c4b508d5129625a84a488db139c23644f78a0e141224ec5070939137628984dc89c7148428f44e18a42138a257c521095d122e295848a88bf14ac22f44db8a56138226bc52b09b512b629584ac894f14ac25344ab8a0612aa246c50d09ad114e28c8452883b14b420e448b8a521072183c4f7060d02ce24580b289131234059445f891202ca002c45f0009116e22d800488b31164002445388a6001259dc233040105de0cd817682f3066c0bc41f3837e07ca139c27704e52c960718b249633068c58c4b0b83422c2a586c1a316192ce62228aca95670bb45594139834e04e2160c2fb058108f617f823c84770bfc11d424185fe09020abc1a502ad056e0d2815a82ff068c0bf417d834605f2147c2fd051d0a3617e828c82ab06940aa4159834a0562145c2fd051506e60d081b8966f0dcc05842c785f60b1a161c2fb05850b1617d82c489f7069427d4b3580de2cce276847d8a2611f2598caef03cd2cbe1938ada89bf13cc26f44a98a2612a2596c081013d2cae098811896530d641874b27864e077a0e3c1bb038d2c9622283028b5f09342d74b09964a2c242f2815f0e4d2c260b48b08964b18cc40581630e792c8e0c882db0f552c8603d8096963f10f414f82db0c2a036427a8097090f13042434b1d812e049404a47ab81c61eaa58dc255056d2c661f4817e8227044c0bf4b1793da28cc04689ae962b0dc41b7830e961f036416d843d15da0f2c4e4c4ed0a23144c288461581b20b6c18145e18c2a27242f181610bc127260b681670e4918560b7816502d6185231fc63f1392024404989449393258404689528c7f25744a6808f1319188e31f86228e631cc436686c1030a1aaa40ac9c9134a09c44e347ab888a0c0c5668ab08e632c3c3dd81870f5506060d181808c7f18fc0b4815f0e6118fe3a581631029188e31185f302ba18fa589c2fd05552c4617d82fd04b90c9619283210861052e077814a961f062c0c8882e961b0fa40c0480d88922032585c44b03712c2630b815d0c652c1e18c80090662005c582c4fd08d3139c2344b0181ca0bbc58041838346060a581c1a307d2060a580c08101452bfe1a3811a95fb0c4c1984afb86fa0de418741c38376070a088c0ed0036044257cc5a10da200943df4af78bb6153c012860c934f269c03680691345269e4df8067134d2bd618981c69533086c10c820d15312bce4b889ef00d2290a578c427083e0f62264c4e70991255e2658479896a11e210fc21f0442255a577c32702012bb614f83028bdf0b442f74aeb8896104a0dac4370332038c0c981b495d310e40d94ae78376085c18a81c49587006c5614ae595a6111c2184ae385fe0bf40ef44a18a321282570c03d008d119623284c495bf0a4c14d8652959706645654add807e077a56dc13701fd2b66149829b0cd916be12882490b5d2b5e25b849b8a56126a065c0bb0196011a56ac4eb090714842414ad387ca2b461f1830e87030d041c04acf80fa0ae211fc2ff007e08fa566c4bd09e313cc2784acb81c606da564c1a307e220361b78430814f0bec0d183f30861029605280b5014d146e0b481631019119628d8464958f136c295847a958b041c5154ac3843a010c0174ac18242297255fc33502460d5255ec1c506ae2aee26385018a1a140255cc383028d2ade11189be89f70f04031815889f303640598303091214ac27444778a0611da26ac47f09e61452269c34703fd123e26a848e847f0dfc11f424385fe0dfc121449385fe08fa230c4610925133628c84d288ab115426644d58a3213e224ac5190929133e26784d489470c640e6445788ae13ea22ec45d0945133e22b84ce956b1464247447589de141c23a4ab387ce020c16140b185f607d411f40af816202bc1ef8179080212b4295851c956306640da4045804a0112338c2a1053e0a4c3384aaf817203040514aad94be0e1c5304aab84a2168250bc24f0b5109ce1348273142d) (ReplayFast.packedGroup 6 0x246c1fc8067021213342f5831917e224bc13888f6899b0c5c57143f985fa0bfc4608b2711750f2e17e82ff12262c9c4794357956a118a17bc8cb03930bec17f81c905ee0d4e19e820285ef07240f788ed06a6198c46d831111be088c17b435383de23b40e4866311b623a446f8225066a048c188850307f2237217bc1c5066a048c00d822305ed0cce5c381c4860f132c23788f0801b08d400642f785f6132c263846f0a0200c41ab80870ba503d618d8007020e03d212bc3130389084619f811a83e7038c22281b7159a2c920f8cb8b038907260f788e3003a072446f8313042207142618455099a08d40068bd303e22364476833717ba236a0e4c8df0796238c0f982ff05fa238459388d901d600740df81ef12360c4c10881c509920bdc476833306a60c1c1fb83911622239412b81c885ef0c4c0e284c508ae132c23782ff05fa2c9c46c891b05f60bdc197841105ea021c128802c86a7131c280821106260ccc1c3835285ef041c45c41c98796238c0f782110626072426184cd003a07c4265846f05f60d2411688fb05ed07ce05e80c5013e237c0f7801d062608440e284c3099a07cc19988ed05f6104417a491b85fa0bfc18d831911b22c9c47048fb810e092c01648f785fa0bfc18d831911d723dc593892291930bf417f88fb164e24c2396c8fd164e24ca20ec33f06c10f2e5f880bd018a0bec47488e30142239415983cb0de609b446f43cb91d2024c46e431d8796144420e41cd8e86057c396400d801a0c740e641ef83de246c464806711d5116622c848d17a524b606f8921887a0c0c4e483d091ab017c06f829b086e2cd4181405580aa132a33ac2fb0dee0b44459466385f60bfc2ebc3470405174e1fb82f483df07bc17d867507ee0bd405e80c5013d10be12282490cad1096328824d0cbd07be0f7842f084a23ac1c785d317e624b22e9c2ff0cba092433441ef91d6198c5f78939124223ac05e80c505f60bfc46a809f011a17442eb81ef0ba5198e33a892d11aa198c1778bf3124202342ea4663819a02f417f86630496011c2a8467592860bec59d893d175e0b441708674927b0bf417d83a7074a2c44155893d127e099c33382d10ba92cee05e80c501452b2e01c8b3a86db1114565803906da2e7a5f9c27117e224f2279c3ad09e52fc61cd8b1097df0bec17f833d03f9100e21b840297db1bdc5f5c2cf0de52fa61f9808503052d8621c83dd16c12f9e16c84e713920f325d7cbaf0bad2f9622683d897c72e1c19743c986260f240828330968b02d45a2439387260e540bb4be188560e3a160c3e705812f7e19f836297bb04bc5d04bdb867a07fa5ecc2a50ca52f5e178808305f12f4e00e833317a52f1618c8bc497ab0c6c07b4bd3842607c202ac47900a90a3e1e0828e88b7035c22d47ad80d2005a28bc4bf0a2d1ad635a80f30d05007e21f83cd0a2e12fc0db400b832a1eb2002c0eb003e002c0024bd1861a0ea2230c46109952f3e1868364978b00245e24bc7802a2c141974bc5846a073234cc06b00a9133e5e38698892f0c64197446d899e07c2088c111092e11b45e24bcd873609825e5c109099613142358457002e059c57e4bc986120d925e3c1a5034e03ea47fc00911eb019c00b48f1803600ba08ec347023923be19b81f091af00e405948cd8a76058429f479f878a0ac2398c18f0f3d1a6646688f1034602ec06181a5034223d447788d7013e023434b86990d3605840c48731074e1ab2477c125023e23fc4778b638346069c5b14bc5803600c2088c173066a04420e7c3190012073a12cc395009a09625dbc29d176d16a625384b68b4716a412882490b4516a62d4824b10f52f0e1ef8400857301dc15c4bc181ca028a5dfc007002e2ef623281c296a710dc5a94bbb875e01840a94b65832e04345b24bb985c202625dbc05f07560a025dac2490c052d360c78b4c9407261c0348a0290fb222c124887c9587036403e82d115860c0a259c0d909652ece0b3805d075a054a5d1cba30c991fb65d987ed05a21ab25d9c2cf05c21a9a5d8c34d08050a3e031828e975f0b3c2ee4bad81be01ca5d5c299053619325d4c3ab07991e5e02e805f0f2d2a8e55189e504222a825d3c2dd05be0b3437c4ba5974a0b7417085d0974b196c16f85dc910f0a844434ba3853e191a574c2dd05be0b5c37b48a585b20a843d545c588820d341ee82cf080116e62dc85c5049622922dcc251049216e2257c37f007e090203fc0e3021a06141f0807f15d205e425784b897430cfc08c4b9f95ae04aa5cec0e315d12d2e1f08b4a96b70ba45ad4b9b848a093c2d14b99810a2d3c0c144b380f60f8416881790966026207bc00701ed2e5e063815a972b0f742004b9385b2037c5c9428d80c60a325c9c2a116a72d4c18140af821a02ba5c8c487013112ce24284b2969b01ec1ef8b4d01312e3e06082c4971b00bc5c5c46f09952e261988b8788ae13125c2c0e515c12e0e1508b24970300f41b981d104812dfe290830296fb064422d4b7b88fa12ec0db4b7388920d7c5b94b4187ce2d025bcc37316ef0d7c1c74b4f823204541a38b4e96eb07440f04b73882610a41c74b7180a2025222ec4e109d5116e5588099090a12f202cc05b00b2052c22e845a96df01740394b6d8106028a5b5c08116052da6210842708252d9e1dc843096770db409542319676)) (q (ReplayFast.packedGroup 6 0x317e39e875b02c21c9a62ec73d0eb605b42f24c5b8ce225de2f582a50eed259614f8b2288af115c3e3495592ee04144b2494792aa04144a345e78bce1cfc0af872893431c142ef816d0e2925be51f89a1020a25ba51fc109020628fa62cc987145e0d5c53c4c5798ae1c4a04dc09b0ed5315e124870a8417082c10e821713a53156124875e98a725f4513810714bd31465a2893e989f1cf438381910d0d31363bf874902da17c2161c2c30c953096612887091df00844774c4b98321ee23d2c7b50d46061c3d24afb874a311c57d4c4984921a82623c0e916151f5e3f082490fad31162f3876502da1cfa621c10713d12bee57d814486430c8407f4adb86422b6a1abc10706ad310610b856a90ef22141248876879f0cac1e74c3f874a2c5261ec7ab0e0930ee42181690c8530e65158a71020e260261bc759186b09243a8487b849a091443d4c338e9e09343ac4c318eb60a7c3a94a9f86220c5454f438184720e0200cc019038912c625886c50f5e062c4144c2f85a22252258c4b10322061c3d044b18d3a061435e449d896212745654c2d8dc20a842e84c2b830e06443d143cf887e0f3c0db4c1998321aa40c286be985304345654c27888606da612c24910d5308e1778c21968a2f0246dc05111b52dc60698b70983f13dc1c44c1d80d227da456c8ad053619aa60dc1f5047930660c881870f51305e152829f1801305605b80c7008d304e0c881870bf52a2e0f28c0d03d510062008215041229ea200ca8b040e2a0204bc09708012ff61d28afa908b0a7c16c8b528a2f092c42243cf8a2e0f3a26ac05f09aa2ea2282c433054a141223cc47909fd0fee27183fa919b2e6c2d0459397fa06022c7c593119a05b40b3858e8b2716742a7815f0b252dfe1708b7e96fb037c5be4c11850a0792607c31f03bd30360e882aa981700f411e4c0981c6036406f85cc980f0b4416d88828ad70c545594403880615ac1228568980b0b7c3b04c0384e223da600c2990cc92ffe5868bfd817e05625eecbdd10852fee0b682a505be06c25f3c05105ca10dc1508be697f30f7c0c6892697730b4403e84f8925f0b845dc892e85870924322425b84b60ba41614b1f87a602b40288b1e97770a842ff4b6b96d61c0a5acc0f31775130602880dd032a0b9426084bb097a11f42428b5897ef01ec46b4b3396660c0a5fac0df10f12fce19c836097df02040c04be781a60c0c27684eb08fa120c5accb5900dd2cd619c836291b30dec46c4ac78d5206543f842a38f9217fc15187c2956f29cc55b8a66882b181416c860e87a70a8406f8051166a18521e7c3d3082a0f3a145c2630515121e5638bac812f121c04b4be38c8609143224bdd848a21125bfcb7f17852f563e082450f7d01d6028807491d7009c34e4403849e23aa140c0d308660b841528b7f08050186030828097a70944124857e97732b541814bb1887a1dfa5d7c4e308052e8e21b82d906052e7e12a828097330b840ca81b0972700ac16f8b9181b220360c5880c97170eac141447b80ba01ba055c0ab08f52e1e0f282a7164d2e0e14d88aa89ab13540394b7d854a10f403984d507991386031815a894f0a943f440ab894e054a054c4e10971027603e8b911729026e122876280eb026c054809c80e301d4055807096b302b404b4b498ade09242b54b4182de18f2589c5f10e92057c3974b118be20a843ba450b912e0d3444d44998932142a232cb110cee0a8445a401988ca0062247c00715650cbe18d80f5091e0cba2d4c43f01ba16a22dbc5b7048a16ca588c2a5053e19a2587c3ad10f1221e4438ba2899b0a942664b078532181a3f4c60d05361fa22d4cbb30b5206ca57ac16702de1c02566c7010e2a059c2ef41b1964a2b340d84ae38bbe0a6c38747d984961f62559c01508ca07124abc4c904ad250e3ea87a303121ec21abc00701ea0d5c00a493f81ca027a49ec31b12732f8c0e2446184ae118407a49338e9a065c3424111824a044243cc43310f124c621a8bb0925f03645dc4927886e2e4a491c3f31731237606c88dc81330b4404c43c986360f2246bc19f11ad221e15288868bc30b4c2f0410f8246043a48dc191161d244e0838bd491f7035c5a448f985d22d021f8c2eb16b1044e1f8811291ef06ec57a41b1888a06c2479c03d0a3123b617d8ab291d7092c3af410f80360cd408748e985962e0a146c3c1051921e614f8be68b4f169c125887891cb020c16148e385fe00f406748e181ba01ba46fc32715a52376168830291770a6445d48db85420b6c50d48d986ee0c3a465c0d9088a2df2464c0e70371026603e80989183036404b409981b2026245dc43d17510fe61fc82f688af09243e043f987f2115c1e581cb05fa079c45d88c105362202460c457118a019c48c48bb88ae0f2c0e581e707f2191a45cc76904921dd222bc4570795015e4ab80568d33092434544d789ae143a266c43d1585131644f824b0b810fe626283cb17e224941898277127624541fc88c2898b0f2c138826b124e115e0e582fd03ca0aa21fccb130212019c1e28b0687970bdc5f884cd038222e434c8af5098a115c45d8b1307f20c641e28afd02120f2a45dc3f9119201a40f5864691732fc426682710d330bf417f88ea8bdb17b414985ea8ba7012c13586988a0702342e444cd85fa0bfc47c8b27125d0c6618d83190796) (ReplayFast.packedGroup 6 0x2e2a507c29b141d2a8e1ea83d7086129be13c827114dd2a76128824d0af90ebe1d9832880c30ebc0304a9b816e06e254bc3b702b5298e21b830294670eb45194161875a05841e64a3382ce2fd2030c25500c1148621b8193164a14845ca4a0f80be23824eec451119126f60c78b2082ff05f40bf80b5083e06e21fdc3fb09d525de1358a9c84cf099c507445b832a116a1ffc3dd08720ffa4a0c0c50861084e1db815682e306740cc8170841f2a8c1078a970426275249ec4371771083e107822313b918b60ab8155084e18b249bc9af024a28ca49ac043134d17860d48148815f0634057445d85c2036421b82930bc21174181492f869a2f0a495c0b50371247e05c813892170dcc11d4243807e090a484c3b7034a05640ab80c915b610c2481c05f08fa1374470826f04fd24060b7816b0c81098e21882bd04c5103e207840908611d9e3448b990ecd1bce16682df05ae1bca475c2a907b1239e5d784b886730ce419d843091a70a9402e81671759234614f8976918f1bd442f8b99116d1f663ec85868ed7092c3b546b58856108c1ec43a187420c3a357c44f118d19ae19183b503bd199610c81c48c730c4c49e4221824e18e202bc22104f2015c0e2465f8496197a243c29902de017c2438b8a8a5f00f464243478e0e15ec00885fe83e30744641417391d615ea08ecb05066104461a381188177057c5b740318a5e242447388d1006225045b18901034602ec06181a7123e027c04681730d6a1aba018c90911a2088c01889010222247c04688e68223044448f4031923e069c0d1811d126a239c107831511a2049400e808d03e200c232ec2fd16cd10be01e8c151679109621784248c5b02fc0c0445b887201f416a845a824f049c2a3862d04961972316c62d024e151c48186690cca19ac227851306be234a316c1270a8e181448585d5004a240c33486650cd6113c06a866d086e0b84125865d06e6093c329838f06920d6c04e8b4d0762199c053862c8ccb199422581270a8e0944127824b0cd2194c5bc865c921f040c08383d08ccb19b430289030cd2242c2ea8197024e151c01282e1049e092c329865d0c8e0dcc332823b03da07d4333807d07ba2d4404c4665921617541708605032e10cc0938547004a03540e581d10cca2a6c1d58303125e13b40568b5c9207049c481452387d22baa093c605027624a433581270216242c2ea8613021a18b40a08be90cd2199c21d836b125619b44878197069a2e542f585230656307a495c12702162c62494c44f1239049e302813b0c260504334836b188e19b421a80e9121617540cb834d0372113c33585eb0656049a24cc1d11815049e09384990711247607481b8921f242c17085d492172324228866904a2151c1248b850cb92416464841f17dd240e128854691fb039c58542ed81060bb40514263873a098a469c24f0ca5231e1db83d8872b03745bd404d809a0e5245dc33d0401219606e801e841b08344dd82071379083610c820d14c50d4e1158353046520f641e87d503121e8a41ec193030a20f2396c16b16811c9633b816910c90d461a78351116d1c8e12a8aa6851b0a344ec84e08cc70edc0ac452f83422414267890f029e068c0d2852f0e461c9433187008d6b133c0d181a50d69198e0c2891c8a5f133c082892a85ff12ec288816d117500be37082e11135008e46388d3008602f40668047018a028417b872d121607bc17e82ff125206ec331831304ae2acc26184cb020e11bc47e802f164e079429785570046114a331c21911a500be01788f1003a240c3318936971b2e340e2472d85fa0bfc00380090e59242e024890a96a70b8406c8b5286fb069c1be84309913113c1ec43fd8a4e0ff2209c44907ce104a1f9c08507e60602293c527097e2ac2286c3b5054e14325c7c37b03ae0902114c1f905d20d74114423d847608f42148b8e990f0d2411643ef87d60fbc1874c8586e6124a641c03d0481320609789d898ff0cf41874c7d871610c263dc28903bd31e61b98bcb889a0e3a1cac39502952e6e18d800709862f2c55a80f6919b23345cd824b10d531de0d283b7086123ae01488ea873f0c9c0ed439d873e0e7421845a18c861684008874e872f0e641cb84309233064c558452d807214b248bc919122e033a63ac0e3003d0ec61d983b1061d11fe0b4847e98e7113c4644c7187560a741e84c65876a074428680c7048111fe0088bad08fe2ce200fc3ab003d2e2e02f829d17150f8e01f837f18ca08fa145c3e707c6109c153828b03aa2b4a637c1d1095d31b60b68b3898d703940234c6988920e3a633c3230861319657f813887372f441b0425d87360972631c30906c10f3e0b583ce813b03540cb802501393186214841f071d317e1fc81ee988b110421b8866960f0eec0ac44e1878213824ecc32701fd016602e8058915b0dfc1b981449017317c456816502d6202a456c81d02ba212a3f4c16902d619aa253c7e9094e2c1a105c20b13b121466228c61115a2142630c16b02de18d262acc55042e08744dd4c5594da08644e24c01887a0c0a183c307038922b60b486588ce319c44568a9b854a30024f0c60505361f7a303c2930542181a4ecc9d9041a086454d49d993b2081c4f0409b8136093462a4afb987e2bea562cac513012e0e5c18669052619ba5c1c2a11705204e40981630c79))) (q (q (ReplayFast.packedGroup 6 0x245647f89c4922704fc0a088f30842107c224844d12232d14488811103ca305448a89131061245608881e5182a23fc489c159101524460f2822d04161fe4435846d021604340c18832906326cc09089b88d9f0c2c1d4446d8ff2210c43a8acb15ae06d219bc16f02d21b32103c2a5125900860b78169109500361038337004208d4236800c8d8730ec3a746bb90621b0c35d818d0d9d1d7e4b98719824625321b6c73f0ebe0db438c490d8bd6178c59185c891d70edc47547558bca0a6c3aa4907824a04844838949020e26aa483c125024226da47fc8ff024a047c52348ff94c2048c52048f794862b04539485394c226e41118a5680c7069403183c1019e05ec075483d82aa1392361c18503261b0a415c83d1056063442948318322065c0c5883090df0d64569887e80ff21bc3fc884300fe20ca462c33d0925230e0b781670ac518ee2b982d90ad9174e295815887db18ec2e941a3834603ac08e83ec84c3112413080ea9183081c4ef48bf85f60d8245ec2fb07e9098600b81dd07722ca20f7c1ef04c1220614482aa90ff14ac075482d888e071a3d6c2e111a91dc629a815f0ac51d460af87328def05c408046e581d605c429581008daf0cec1f6c3ed061d1b2632e83bd061d1486167852081930324110829b10b5032615080c88d6f037c29f4675849216d2207c40f12c601ac4cd463b934e251403589508bdb08b417585d68ba7269c4a545b790be19a40af88228b37005c0ed452b877e0eec187452585122c9a28bc5af0a2d14661a180ea8a2f093c2db44ff867e0c3a27ec289078513e60cb864087f301b41fc44d995f62fca269c017165112ae365818b105912960cb86b6892f2b441b241bd837a298223ccc070da911de01580290aad0bde17d82f706c9119e269820a88a7019c4c84431818202e404f4397872e0d82207c06d00ce287a1fcc06714110f964be8c1d14b906f60de8a94879725cc03389f0856729ec5408a05056629f21bec3cb06fa1b121e5c19303221b721e4c3c90326064437b43c990c6065c36443c7926606440c98692873b16b40c9859a872f0ec40a84393881607221bec19710990ce61898938856f001c18d8bc684ff0ec45f2427d89da13a426e84db04fa09fc20b80ad056d09662bd824b0f81080e1a1820282f3159c125875082ef145c2cd40998b5a092c43f405985c20b3c36b404d8eb2159c6418c34800b0f8406c82a5180213a426d8acf037e01f415b84eb090612b427684a9033610f404c88c102f205dc1c9801d009e016412c84f909b200142528bb30099095e5ca85250a55091e0978110837b28344c881091512002419c846308d6115426584ff037a2a1412b8313048e125a19cc10911fd0cc601f8518864b0f7c0c78b52802f005c5b64319802e2dea17ec01715450bee00b833884c7005c13142f7802e103a138c01706f907be00b839c8393005c1cb41c7802e31da0e0c01707c905c600b832482a3005c572411d802e2b22075c0170861033e00b80ce819b05ac14f81f281930a4c31d40c58bda0a8414d8770817b005c202840b06ba0c941874079974e1b92029c16d18e9012e06f83ab124100d614982a10c91008e440829b0c8d005e0f782f7017a244417b83f9018a041c1e58bf100ce005c2318ab51226053c48383f9020e0bdc03383cb002e118c55a8913029e119c23b81c900460bec02585d300a600d4043831105ea104448640358096070403383f9020e0f2c07583190392005c231846708d62ad42298477095613fc48980f5006a014c0b8833102a201e41e384f8818b0bdc45f80bd87f20c645f882fd062602f445e88c30792041413881c7055502f6189831905fa0f2c083811d017a0aac1e28afd09fa11a4264801711ee019c1388914817b033406480bd018a245c49d8b4d18050f2645e88c3118a0f2423c85d2838f0f145c481c6823b07bc1e5831905fa0bdc3d68c170239015e04780568393072433a82fd113b0e9c15541c985fa22743388c5f019207bc06680bd018a245c08281c8913b0e9c33a41c98392227417d868d05a21dca467cb4d04ad07265f888cf124a2fc446782790391233e13782f68ceb227456f88cf0ce92b7e16582fb0df30b6c16c86f8919f227417d82e117d507260e488ce913b0b2459d465595be195415088928dcb225437582cf0dc9225616882e111390ace159826f11292e6e5cd82db185d2e6e37282cb0dc10f2e003800907952e6614f86148b2706042c98159083e2a6a5bfc44f1536198a5bdc38d18f92de61ad830e96bf0d741d84a1b87460c3a468c8d10eee0a842f9441982821392095c12b08322d7a509ca1b04e6284a24ec10d093a2d924f0c2eb01062f02303c60713c1027616a809c8e8b1eac3a24b7781ce0bb25b7c9d9047e0e7a5b6c31f18cd188e0fa8b24837706ec311866491970b444654b6795f62b6a5aec3b5054e2f924a0c0c312812d4615581e881df0364077492f831a24ba484c44f12112d360818b9a96830a9c6324b3d888a3112077c43716fd01660778058963f10f458f450581a6141212dc3eb04b516a60af85a8964b00f424948ef85a22b3a246c48d11dd2c8615081f2957304a455c4b05853e2e8a56dc44916ed2a9e1758b6c80e30044038492f886a24ba1bcc379027124ae06c82e11801060621384211256060226bcc7109ae) (ReplayFast.packedGroup 6 0x11f416b84cf170212245b986090c06024416f806f00ba1e4a267c1ab0566129c16b800d02820cb459c84bb095211f40f981af027e133c2fb8609834a11240d7800d15f62d9c1c7886f077e2ffc30182df1855180e35082450d3d12260068b67091117de16480e30bee024416886030f2e01ba301cc13124618222fbc6a50d2a2d6434b44cf83560acc25382d7089223cc0e98513074a2ca216bc00d02820cb459c84bd09e207cc071844505ad0c2e18584cf0f1a1f743b3879c899f06540b0869685af06bc0a0800d05ad129e0068141065a13f2244c601048a180a159c00d02820cb409f8291094e0a345c08b39096e126c18582a5056617da185c78b0f3603cc18541ab801a05045ae81ab0bfa1edc02f848918a21a6c26783a70f79133e21b83d30f6912265ae87b70536037c22681630f2206941db8371074e03ac1c787b50f7a0f6c1a482d9174610dc1fd41ab835e00340a084890356133c1d381ad9812111459c81f3097a13c416b41ab889a05a40ae81ab035a17e41b883a7071e071c302860f06920f6c16c83fb1745133e27e848996ba133a044c05f01be04fc00681410f0a067c0d785050f5a13b427a808909ba12245c58039039623cc3d9491390f21ed2486c43f08721fca45ec60f032a172a061c0c31282020445e48658f96065434e47a5848a1ec227ec1f309830b2405242d78fda0fcc3d2861517461ab2159c6030ece17e20d7c1af001a177c0068141035e1c1416b8715087e0e0c02080dd02da2ac425b849b09820aca16bc00d028206bc38285df09fa30f438682d7114a1c2438b837115b5202e150870c835f21940a0800d070601043d7880b0bfe05a40d74865827e0e0c02087f910170acc3e2c7c5131e040c51b47c5821204144b442a3801a0a8a3e0c33d06c9087610b821d138d1e1e2ff829b0f8906be0a0813f001a03c44ec88f30f8217fc3d781af0f0d1fe64ec81e48fb70c6417d840506c91306006813f09821bfa27ec00d05222f941da8ae2835f03742968ad7035d133e0068606898303c44ec852d11e61c2a200cc1502b50ef619682a30f7e1f2c16e815685e305b4178432d865a1eec0b4860c865b05ac0b785fc86171e2c29687da85e31c1438a85df10ca1c3a130c7050bbe057c380417181e203f42678170823b0c2418683c30239077600b81dc82b31f2c2ff87af0d3a13043e1405980b2055e0f987ae81970aec178407f801a129a025c4a70f6e1eec02585fc801b055c09f814117422d140ac830b127e2c0c258815706160d7c1ac8159019604fc5d0838d02820e2c03f84270a5609844798bdb07621bdc4058a5914b6289c52b800d148101fe0ab8b45027e2e841858b0306be0564065838d02820e2c18c82f707ce22ec03f430b82b22d140a08913182a04fc18580ff01f60c242e9430b982a0c2c0ac814102aa139462983bc80430084319816b0c990c2e0ac8c1502820e0c0208a9716120ace5138a5f12fa295c18982b682b307ac0f282b30b360cb40ac42b382ae0564065886a84cb2a644eb415982ae2d140ac893f027e2e840a0817d0d75056609f815703ca27640658b45071a0e2c1c1893f02b20d7c27e830b062e1fe40ea8323002e2f6c17b83e70802099437982b3146a26345488107067113f60ac832d82ae032c1c6838b03922ca20accb45127e04fc0f289d903d605041c18159040a13f4185831707520a441e2832d121a245419c898f1416019c52f49159312295c0338a04865b0cb4335c98f146e040c52f432d865a26240838a3089fb055c0ac835b01960e341c581c9061d056609f815703ca27645e4836509fa0cf427081588a5f28a4083897e89fb055c0f281eb01960e345e48bcf06ca0cf417d852f0cd613f2489c93f06f91be616586f880ff100403f491181d61b24155486b86b20ec42028318908729744df811f1485205e3a68163102d206660a86628ff3074c4794529886e14a2199c1d711e50cb618983330659085657081de8413086c104821513a51d9e079852c8de71bcc5cd45a98b521a2416b868c8b530b6c602459b83aa0aaa1dec73d0bca1d74452875286530ef4194446d842a08644e0436d8ece1cfa0e0c2f506a5016602c8c070db9056629781de82af10641b681c1039e04fc0ac89d9028224540ab84e486db070409f815913b2050408581110a5e08b41058851130e28bc53c810706d907060e08419889a0e3c1b8c36f06e2286a0e0cc15039e04fc0ac89d902b607020e7c42117c1070620c8159027e044429781cf03d607640ef82a7038107661848118838304fc0e781eb019605641448119061a07041d441cf827e0444105822d0a5e042c065815913b205040e781d901ca1384236844d18c2166a236c85106da2f745f187f910e61b4440c819101e616a220cc41911fe20c2214cbd91131073e02381db06122caa0acc1cf071e0dc41b788f3028204fc21481e508da24842158a1b02b110a60e7838f06e20dbc4798141027e10a42158a1b15f62442236c10b022208b41058afb08da21aa15bc107056d11562f4876d02da1d020e7c13f02821084224844d122607940ac89db039e044448b4159982a05620e7c22d041621cc421887501c606d425e84f1160a21b20acc1e502b2202c4c389c514f229b41898665098611540e7827b17560abc539492193b6245e526811f1511)) (q (ReplayFast.packedGroup 6 0x49453647dd948a25c40838a228f9b270c4a5810713591e4e47f883113890f963c983e5081d1e4e1f687b7074e10743c941e3921213ec0f143e587ca04941f641e7910e19c40f387bb89f62bba3dbc1eb110d1e6e4ac811f12b91e4e3db8af2881f103c50141e382921e4c0ef81e285670acc593461f91a21e6c58883a7018a187c1da834d07b2113c3dd85eb0bc60b640da819311cd1eee15084fb027d1e6e1d380c516220ed41ec844f0c3e0c043cd85e28f6f047c1f247b3827a27623d8c2510a9d1eb60a180e50076011a140c34d032e0a023d2cb7917951e6e15087428f2f0ed4303479391b22c923c6c2490c350c0659c84b909c6064c1808930828b06840a24787889e1e1a3c5c621069a18923c3c44d02910aee4a8898b023e25d213ac8d9047509ce1288570834f08645424145834e050e0a2814284cf09cc15d827504cd0aee13989771425080e119822d0576080a3c2c3e910591dae18683608b8f212c19588488b77171c12482510b750a2e1da8afb088e0a2c075437582860dd40a44145801a0512039c073013d1d9e56c88ae8eab0a6c4544751881610142fb472d86fe303a395c1d303ee0c3a392c24b0f651bc629f824b0c6d197e5e4836504222b741bc45458a8a094432f46c9962609240ba45c78b8e092c453466195ea058c3cd44ab983212ac625436386c60d9a32ec163104d117e11b845e8c931c1c3e4832b0f8d190617d840506c1187e3bc82a10be907f61a081fc8b670d0410045198c6e092431e4341868214622d7c5af0b66092c448461d849e09342b74619838e1bda2a2c54d04921512304c54304a2195a301c1a5076e0bea2fec8650f5d17de0d2887e8bcf05a40ae86248bab0be4061426182de058c41240ef81de03c2031c06304c116760b487128afb13ec15545078a0e04fa296cc4d0e5a1c9228dc755019205a432382930c91141e06480c502d20574149861e80c7018c3c881630bf913f654e87d089b30eb402e8b7c82eb17a4395815f0e8104fe0ba813f1022058c11041418282179a267c251112d1306378829b0ba9129e1d38c62891331fc115446d8dde092c2af446796921dac1288b48887f236412043bd8ec609442b443b98dce092436f4021804231721b1c40b05f60d8a1b6c8990ec20cac44b433381f20c3a00fc0dd003d0cbe00684d8865b0b7c44a4161887e0582185c0d90a0d0bc621e8b98852b0a5c481401f852a007a029c29d00a50b5e083832e856708fc4ec42a38afa092c3e6428d96aa300213bc16f0b3909a602c87ba84cb0814233421b865a26820e1c88f049616c202ac05503850826134827713f5050628d81408187082406141cd82da1a120d7c85106d906ae3bb874302da17aa0c4c16b02d21982085c46d0216086c4dd4175839a17aa0a0c63502ba186209fc16902ba1872085c46d14d103c640b864081df1d442fa402f95d200bc16c82db0dd5030e1328a99118102462248b2915a61972002c2d10009022636480ea8107063c077407f917a17f2039c0830185018e0b4815d0bf1012e5dd87c2801b01cc006814100961c140d785df01221c5c22480890cfa061c3818b1907d22c3457d80b5018220b4031871500fe0bc2044c00d0282012c38280910e2e022463683a70e290226025800d01221c5c57d844902821c1406e8073034a12f425b84f10936022402f870f078203ac1f3871111d21c32048c00d0282012c38281af032a062433e870301ca2cb2039c04b001a1c042ef805d02821c140af80dd088a2ce425e84b7093601cc044867d07a61c32044c00d027e012c37f81af170a1c2c56588d7021605d45b54073809600340a08705035e1c5c0ca867d0e02177c0af880b09f9016635581950fe5002e0c3800a8097003402581410f5e012c0a0800d00e60cb415180f100b202240d58449035e05041b983330a262ca41dc81a30961022602c804b00e60a8c0068141065a024447981aa80b305040788c09009601cc151800d065a06bc09f890d011206dc25d84b70a22126c02c830b05620a3202cc04b054600340a0832d077a2af402c41ab83e60b245b98bd481e3012c03982a3094d0246006814100e60cb402582a3055e29c409f89d9158901ce02581af001a050422683a700e6302445e816901120ed41ec829102b1022645e8169167212f427887870f96141c34e4073889a012c006807302d205742fc84fb11d501ce03981f305923082039c04b001a0a445f283b50f0d012e0a0813f001a06ac19680910f7617f43c282a501be01cc34d80890f7a0acc600804b09d22e04078849b0a5a1eca159c2c905be1222025c141001a1edc2fe80df0f760a9409f87851802012c27687b309ba23cc0e58b8a81130a9409f800d02821e14495808909da1edc25484fb01e22ecc3c840738282003404885fd01be06ac3dd843d054a04fc3c282b30f7a2e143d982d701e214b424f84f100e60c0a244cb730f610b5e0068141012206ac15987bd170a1ecc09f8785009601ce1648b730f49012e2fe87b700be037c3dd82a5065a300402584ed09d211f424d8073020e14b2159c141001a17f406f87bb087a0a9409f878505662e043d980f10a5a127c27884c1060503c607880f309c21e42159c141001a17f406f87bb065a1edc1d58912812300340a081ab065a06bc15980e3167207cc25384bb0592) (q (ReplayFast.packedGroup 6 0x71c097c12504c1012e1168aff07e6175a01ac1cf08a206e446480d1016a02dc0ad849118c2060c289838f06de09dc61f812f03fe09dc102828d001a00d401183be806b0aec01a812700960f941fc8692806b00d457b804b02c60ecc41342bb84120aec09383e500950a361c18793077e071c3ee826103ce0cd4180835515761992097c183001a082c11682f9058a0a340978792851b1a7c3e987d50f460cb4146449188a20e3c1b7813d023111a6415894288c3297c52b8639144d0b5e52f897d05ae289a229c0e101b214ca214c1b902850fe6012857287cb065c0c68682868f062c420404b80960d1c22943b3832e063436043478096019c3af42bb8ae6092c3b742778522003a107c42905420a7c32c41e39402310c4ad41c7930e28bc0838a78835706ac3f4822102de21820abc15702d209da0abc53f02d6153a090c1890c6d03c6307871702c61e72077c0f10bce03ba014c121005600a42ae41218dc200942d840f5938a29b453c8a2f041e261a025c9f1134a048c506403188a2144a007c00f038e04841d38af10d6a012c018800f01da186422781eb02ae018c33180bf016e027c07a85fe82af29c453389bf14a627f4189804900ae055a090c00f0242071e0f5870683032e2c0e581e88243012c07e800f03d6078c3248a708097003c0f5804a81fb003c09082bb089a1ad457881c7030203f40314181801a0d1a07ec2bb17ca0ecc22686b515e2071c1d38121001e04f463980fd01da06041dfc67d0e2e0c943814347930207ac1a342bb8242003400781eb068e260438381e38bfe05bc3e4415984961c2a090c00f0f6e1e5c5f24117820e28ba07ac7af02d2056201fcbb50c1500b6330860d02ca17e2011c661006a1832007c02d001e008c09086b515e20e9c1d18c63083a31fc421880b007e0aec07a81010212078c2f2402d805a045401182bb108600fc08480f503d6179207ac84307ca0aea01fc9e3151a047c527402d807e008c0078121077e03b407a832f0f36311c07481b903d61084133802d02b602fc49f40f588c20cfc09d811703d6164c133403f801e051c0948149004604841df80ed007e23f458580b901ea0fb65ef8b35027103d610283ed07f203d44af898b011a07ac34340f58992001c07a820f0922284423488f489932c5c4f680670b910fe64cc8a8d143a019c28143ed92a2278c4ea88cf135d00fe090800f028e008c076841d06c20de401f846687cb0fb41fc8067023e27ca1ecc02b0052154a1dfc0ed130229c44df8a2b14ce001c189820f0252051c0a18041188e2acc1028366841f03d41ab84910052255a0ddc56704a21d62090c0230c360efc0208023037619341ec8aa913362a8451d85d306260f94094820f022204821ecc02303760efc02083d90c9911860f5802087b32a7c09084c9126e0f64230850702520f94088820e8c9b26045398ab714ce28ac0038a9f15650efe011800f028e04a41df861b822a04821dfc023077e13242e9caa913362a844f28a3b06260f94014835689932a7c1ec893708c20b5c07a84910992141c1a781c48a0f27540928a7e88c32544092898a87cb2d340e243d993c6049454643bf930229c455b8a6708c228aa0ddc0ed022a0f9447b81090d5e141a076cc390ce219344b5402d8eb217943ad875d05021a1a00dc37f077d003e0078af106e2113401180310c32186a007c00d0046186c08a8121071a07ac0078021027a03fc07d83091536174a007c1eb130229c44df8a6713fa290c1ec831304320714076801b0086132c2a0846f001e00b402781ba8d5f278c0918a4e8c37008c30d4671820a040c4cc461b801a07ac30d83830ce226644c9895112d60c6c0828219067119c630d864d0bca24d42b3464d8212040c51c463384222e8409e861f8c5a139230dc981145629c408383d884cf099c2f241f982c605bc40e412f825e07e43b281670e5114be4c08a2b14e2299c28dc1070c71141e55481091335103e0a184e5018e04e2090c121081e294408f8a8e881f04940918a48824326d44f2812113950f964cd8951024625d21ecc981137e010c2b343bf807e04e21dac5350ae205b42b242678e4e059c3ad40c789c2031c56e83bf02b509863e68209928e042408189b083f304bc0b78163104104be0fc86588047008c3db4115825e19340a18593022907e601a81278a6a092c2f4403582de059429d824b0c35008e01a844d00460e9c5f28af1076a0edc1d88bcd0a0e31cc0dc8181027a02d408a8633024e099c17c82f503f20b1a011c035089a05141d18b1517ca2bc41da8619018a2f340f580230412079e2978a6a806b187c01a83d90ce2119427d81e709ca0984093829f07ca0e6c3c543e5988e1ec21ecc03507b21abc27d81eb0a350f6601a83e5076a0f6422781eb16110f960a280350d6a2bc442583a70a0e24a41f2880b083a103a425c6191662113c584478b8f16103e036806b081e0fb4092895c8f171e2c4b74831961602d4581464d825e03ea30bc61702ca1932130c2a104c12096075801707851e2e1a6878b02ca19ea1f2c12705260f92408c9290285202e3cd844f125206e448f814680ab000c02a479b8286052401d81388c6701b4035879b07d90f962a482510cdd0c06189831514f100d61f281eb110e192c1d386470c9e00d418083b5191218ca3f9c9bb14ae) (ReplayFast.packedGroup 6 0x25021a3c01b02850afe42a824910bd08065348a6f13fd040e15f820081eb03d44ce81031479073e36c824d0da1004e5de8012820b073c08286dd031a1af20e7c1cf0f950ce6213841f0c81016602c819303221bf219ac75705a21a1a190c0e306410cb619181de843b0ecc1a386fc834f08740d389d08653074413a432181c21ada18dc145117d0c5e0a2808885f7065c294426f84de299217bc3a1076209c216bc245049e16d2163c1e513b2008a00fc16d003d05ee1bd817a858b10e448c429d853a135215dc6f917d90aa626282510ce90a8e5e987d880e305bc03841d583aa17220bec46d04a205f42364287804a0a160cb89cc84cb09442aa4263804e1602121c4fd049e09342c3423981be114a0abc42102ad089636b8182843f00bc3d5421383a60dec11d41ad847e27640d6421191b2124a0ffcb970925078e008848683b31e0c170869083af05fc1268a16838310f41e6417982f221320d7c87b184905e60bc86c4835b0c8411d41a5850a2c9a0d1c5170b5d067611c81e4831318741de417f955621c20bec2490ab505ee0eb832882f3020c414417595de2cbc2fb4173849a1d820abc427085610b4044401b895e2bbc00d413f80362bbc121413184a20a4c1508548824f05ac2ed41218312215c0b78120823b087c4cb8225129d04160c58197107103d6082810912d903c61f782c681df092c36940ed823e23c2063c0c715f1034606880f10b9903460c884f8805b00b456640a186fa17f203bc49f016601dc05040c788ee05ca061c157076901ce1438262806b05144354023806a084c0114035828a00d2032c193114900d60ff8023089a030c13b8023089a00341b883a7018e0e8c0ff803500ca0d6c5bc827f075e034415481d700e503460118371075e074c0068072819f10e41fe40c38fb60f54007407382ea092c08e4065869203b4077813f05fa0f541ed82d9024e03440398c08806b07fc0638023001a0e9c22682770706019401a80c307aa1f6c102846103460e742bd403580ca07fc01180c7001a0e9c2268277070607ac1ea87db040a068c31d803480cb07fc01180c7001a0e9c1b8827701da314c17e833b14360ebc03282a903ae03060bb825903260262032c023001a0dc40ff827701da0bf419d8a1b075e11341ea87db018e050c1308c53074e2d740e980f500ca030409c87dd0862047c0d687bc818308441f98353059207cc2cf824b10b10196032814304c2314c06781390fba0304218811f02fa099414640cf87b6050c1a4821102620fcc0bd80cf06a603441648127886e0fec53140f58de207cc164841501260294078c1930bb9031e0ff802318e6003c09e800d074e0dc4226827705fa0f5419d87db1436078c07a80c70e02177c07883bf0cfa158437f819d00ba029c019893d0e21031e011800d06e2003c17e833b14360ebc06382a903ae05e2063c023001a0dc400782fd0676286c1d78317089a0f543ed820507b631cc09e83a707062d740e98127034a07640bf8bcd035e0f2c0e080c7004a205207ac1d902fe03d20f1c20500460cec50d83db074611340dc80b9016a31cc09e83a703c60a8c38085df0cfa1c3438b805d086e0f4a151c02318e600341d383830346069429a41e38676003462981d904c205f43ee83f5023e2cdc146808d03c50a362aa824b0d4109960c78093011a23543d3420d87b21a24012856883ff106401140f58f8a03d407881ff02c61a5c0c7878e83ff172c0c785fa839f1a740c787a0834b15cc2a9856d032e249a08ec7710ac9042e0708a6281fb088c4ca40f584121f1408f81ce8187299c4df82190a5d008e01182b101f900d60068383034607cc2b240238046081407a803503ca0e341c5810b023a0d640ff81a510de14ac2fb81d305ee0f9c0fe80c283ff0034127858e823b00d40f280f50046042c102861f02861394270865e821708140f2838d0716068446481c902160d64594811d03a607fc061410b840a0d94102833d0ba9008e01a80f503ca0e2c319840f01ea00d4319838b071a05140e481e5001a06e446480b70172008c085835f1652074c201410b801a042c1b288c50805042e08581ea83ab1a440b386808383070419c89148047003410487c5039e047c011800d16f20c3c46282a28047074c191815b0045073e4aa8109020628920d7c24b035d07064c78a371506282c0338bbe835f1a2c0cb876e834706bc0d1804312fe18e44b341a3834626b20d7c9850086270a0d1c31b04c9042e155835b03ca07440ea808903820fac5bc40f5806a03d4102820d02160cf408ec14503d60e341c583650812244207ac035028a07941c6838b039e00d40f281eb071a0e2c1c1828d028604a40d780f5179211a4316836503460a2408e428d828a00d40f281eb071a0e2c0dc80b901ea2f241b2833d05f6124c63d40f5806a0e2c1c681450392079407a81ea84cb270c19c89ba839f0e4c20284d2835f297c52b831305ad03d62cd8b78818f19fc086868280970824483811f147e25e201ac03503ca318413b800d06ea050c2118449009604e406080b9018e060c2728c55013e0a32025c035028604a40068375089207940f5804b181a00341c18265035e214407a82a2835f17b411940f58fe603d418082d7024a09844e186391359012e13b800d15160994025885118aa012c0d782a318a6))))) (q (q (q (ReplayFast.packedGroup 6 0xaac0c04151801a05441d3846482a300343348169167212f427884bb09ba111401d81f302a2227c0bf889718d61bd446e88b115f60b241f3800d007631ac37a8b390976137423e84b70cd206a441688b507f622ac1148233168a022412d83330f350fee06e819900be283c5c5808b08bd0546006866906fe31bc25788ab0396074c5c5815111690dbe00688850192038c1b781690c8d0dbe00680c900a61fec43b8c270972138c25e837f06de22241fd824d10d90fee1bf84b50886188c592888307f60dfc59281ed0c46220c00d83fd170a11e21fec1f31696221c3c2883487f713c457f8b010daa23741d3888686df064c12685c510da188c441405381921e243e1870d001a18140b4803b00a631ac1b781f30c0e31bc3eb40538c0a00343eb8c6f0fbe0e9c02987e2857f119446341fd81d60f9c0fe41ab84921ffa064c1ab07f624a43fb800d07fa0afc06483a706fe00ec635800d10be218c1a6822101be0f24126837b109e188c42e43fd83560fec49487b48193003406483fd108d06ae0d5813b001a2014074824915c21ffa0d5c7f7108e0f14201885b03561d0c110800d10be10ec19584d7039612bc00682be880700341fec85f18de092442a43fb90c204ec40343658e4a15e2048c0910d8505160a2836480e7051403943f9828a16ca145c14505150ce60a28338868305141a041fd828a07f21fac1450c310d8e0a283628777051437b4393828a0e4a1cbc145072d02f60a280bc802f051400b4319828a0c6217ec14505f907260a281c8872b05144714151828a0542075c14501d50e462ac824b0dbd0e3e03e88ca86eb051437242bb91be05d2159c8b1116e217c22d86f484fb0aec16882db05c222ca005c6bb001502ee06e80ba801702c4005838e84c7171c39e41af835e0034466422381a611ea108c14504fa2f92103c3a5061d05363958210800728144ae8003141a0c544d28223038a132c23784a313e204544f58a0b0006283418a89a5044607145a689f6829725740208003141a281418a81c5099611bc4d284a313e204544f5800704c6041c505400392ba26945058a050626010c33282190986132c250846b13ee04244678ab3040e27ac0018a0715de0c9c0a682b3067a0c3c1c8814b13e90ace27d82b283c31a3c0128712805300a40f080b0837f0e54470401d837e007422c435586aa2f5a169c00d0be10ab614c8c00848b039c04f4231801a115a0ffc19717cd07be2ff86110c8a193c2e7849d0c51077640d8593106d04b602e80f300660044022847308e212a424d8153083604b20dbc0dd036d0676169819c823304645a741a185b20682044c00d011103461dd81fe80e701cc0f7407f81a201fa0d0c0df0542298a0bfc24d06e9055e12682450ddd04ce124880e8207055c1d882ae8113040c20e83a7081610145b1833f072603ac04484ff0646003c5a882ac82071074205891d0266050a063c3a710a1028e20282f6812302441fa817e81230fd446683f910ea024436880c716161efc1fa80b50b4225340c5813d17422c0c419409186b20dcc22881a101ce0bb409e823113b202440ee842708122abc051810309250fe61fc83f50b4231cc3df86d1018e065c4a643f98e9e0fd443989dd0c861684063816f12950fd60068c4706cd02be21a80ae87d723ec25e84f106150dbe058836f05c21f921f2c54104a2192a000c313156600045c643af8086123a1bdc3dd059e14a20e6c1cd0d210dde1bb85f50e66059c3c1437786ee197433d437782de05943124369801a1c4a057c36b069a02ba19dc0d317ed05ae0b5816902de20ba0b5c63102d6189a17dc52d049a214215ac00d0a310a362f882490bd109f617e833b092d099617082fa84c7088c2b5408d811a02c2103c0090029015602183ae8027015400941e184c61f3a0cec07d163502c60f086a9049a1a7c1f585550d3a07843548207033a0924350827d007a02c43f64207840e15540ce83e504a21a7c56d86a8840f1a7410386a2836f05a40db4207801a1aa40ce83e504921a7c350827d007a0b2c05886a6833b067414686a8833b1a74132800d0d52081c12486a1007a067459f420798921a941b4837306fe1aa434a819f08820f94128869f0aaa00f42e583770d5619f41d5832b02de31c410384d70a2a143c0e584df0916306c5db82b50d4d0dde14686a904921a841bd837714350a360068373051909f61f2869f07ea07d435381e10d5211041288555190607c42e581cb0d4a037c14d830304fa095435143f5964a15541f5c2510d5207861f285cb001a0a3434e869f03c21a74006828d0d3e0fac0f2869c87d719f41488373001a15540e581d103a61a9402f81e308fe1aac34d844f0f4a06840e441e183c22dd435241e183c219f41b9800d0aaa072c0e981e30d561e94186827e87cb093412786a9001a15521ecc1f310910f362208bb0877f03a457043bd8352050a118c8bb047501e6164823100f105ee3e382510af502460bd8090804f03540138094876b07cc3a44345887a0ed208cc34502310ed622087ee8767318c20e822480b3016443481970d990e0618f838086a30d4428543af870e0ada1d1cac70f710e761558c11056100fe006803e871f1cc43de4375848a227a081c10312810dc634386db06561b621b7c2db05b21ab21b2c405081620921aac40d080e) (ReplayFast.packedGroup 6 0x4ae063860901d2031c57084248193031c32b80c9074e196430080c70cae04ac31a826d006a246c25e84f105e2194a136cb85018e09b2137c0c70c1104ae0638657188e03261288542818f194c063800d0a86032432c8c73006a0b6c3008025074e196c17c8284819304ac21e80c9018e11440068543119206e43008035017204f416d80250c2a13ac2418b91049618ac3288c85022220c2095c00d0a86031c228865b05b22324300803505f20a1a063c6430c6a194c0c080c70cb60b643d581930c01031e063800d0a86092c3288373025631a41ac844902860cc415d8022825718d4064812b03e5032610786550c8600342a1824b01921942095c12b0cb509b632b82490ca103ce24d84ad01e5077e1ea83d7063502ee05d814283b7076c15381de83870b5c0e141c983ae242c466415182f631bc15141458562003a09fc4390a4e0ffa05ec17d00a21512051cb0b0172112c05e814706fe028c2028393027e1d4418b8145095d04fe19f833d035a0de2051c147017a112c051833f067a180c09f40a3828e112c05140bd817a311c0a38bfd08962c2c05c814707da0d7420282f7062e054205ecc470346051c09b844b039202f2134c0a50c7e00d211bc251111508d622083030a120e2202ac31100a908061008a6f04dd082e3b78735015e1c6a02cc05904d1047e20f88e4821f08b4105803481db2afc55c810e800327e44d189f714020c4c4ad8235038a132c23780430002041c4f4811501da27ba000c3130002123c08f89e9022a27ba11ac2191345087e5e28235091a1342108c9010bea05b43a641cf80be2e7a0b0c3a702c20bbc052416191fa0584428824f018506de11b8b6882c3003447e82fa82af101c20680ea82570b6432940f380f6043409540358ba200d407986e3036e00342ac86890022055c02f83ab16f9055e136803481e71b4401a81570ab203cc36385d102da0a9412881f304961b9c36f81d11216073c0b086b8839f07441b983c1051e1bcc01782bd089203aa0b0c0f30d8e00d42e88c6d09761444152816081e706dc22881570ab200d434485d100220e441b981d118de242c35880ab0d720f0414780eb057a0fe2055c16f075a234c02e80f3015506de373815704a215620abc689001a055c01a85d1054a037c37383bf079e1b1a01ac1b70dd200d43738251125215620dbcc2d001e1b1c37485d1006a1b9c0ab8251039e156415386e10dc61a2422081b702d212ec0f98295005e072c57d8c82806b1744374821f0d1209fc13b86df06e631e401a8bc9042204f41db86b101fe1ae40b180f312cd09fe00685590022174210fc27f04ee1b7c36386e918f202c401a86eb0326087a0d5c373089a31e40a1833103a6084421383b7035509fe13b86df0dd20a4463c8be504fe0edc19f834684ef0034125855884db17440b7868884b703ac1f783f882a716240a9857482af055c1dc40ef81de155a11bc411014908c6128871283c70e9446c41bf94ee0e1c53a4153887a14dc15280df00ba059c0f1815309da30040df858b046202c41e985808463039c1768585059616020dfc3ad037d054e1d6816700ba10f4152847d095214445d68153121e15820f1c2a50af2078c2bc84bb18d9078e2888160837f21e42c041b5846209620d5c3bb004506665f982fd0735061620882fd0751060632a8b5d041d05ce5a2824481c70034409800d02d2057431040c584da286205dc12900a5022e029858d0c26036c04580bb0fee113c128824f04961fec40287fd0ffe0314071837306920d6c1af88010f120ec4404829b01d60f6c13288c90d6502ee3fd80bb1002038e04580530b1a094412588050ffe03261b98b40818b022c029858d04a2092c4028c790ffd02ee02986130b1a017c14d847f0e39022e029858d0116036c309408b8c26022c40087fb100e014c2c6871d03c6072c5a8408b80a6163404584ed08fa02ec008871c8117201c3fd808b054a014c2c6824b1802093c3ff82c90ffa0dcc0e8823b03ea200c1678b73101102ee40388d309f61fd2045c14700a70324006805301161c743ba80bb0ef203140c881850d1a1cdc5808172818b00343ba8173001a1dd42f580dd15da12f42788753088622e401d8c6b0d1a31bc28e80c511ba1dca05dc5eb01ba00343ba844307ee064c16282490ed209340d58752811702ec064805306de022c0718443035206d40c08191049a06640a181ab8972138c63781bf0ece19542e2851d0eaa199a0ccc0c90116060402980bb036a12f4278836f0492228c185829103d506060458199035600ec0c041998176022c1b78053019206a40a181b501c6110c0d48c6f033206fa0dac443036e06d433641bf897a13c418181bf04532e1401741bf807631ac28e827c83331eb42604181849231ac37640bb874e09dc064808b01c60f3c1b7808b100e02ec0a8c2ab001d02ee63782491141022e006880500760324334816906de06a404580bb170631ac46340bb819200341b78805011600ec3348169035231ac15f82a7001d022e006866902d20544411808b04ee00343348169167212ec28884a908fa111405d828b116a2ecc1d6890e81170034334805d167212ec26e84bd088a00ec06e8199170622ac0f981bf16ae072c257889f046e02cc635808b0de90546006866902d22ce425d84dd02a20edc1e088b51156)) (q (ReplayFast.packedGroup 6 0x16c401980c70022114444d80451132083c055881f0b26232441d8325006901166398035005e060402284750215036e637814281a308fc0a14095846e16aa03dc5cd024e1722032c07b0be21dd400f809500ca2fe43a485930e71025600f807b0be21dd4068856f023e02540a88b1318e61a3c0d0819715aa036a0a8c11f012a03440a4801f00f617c43ba8c7303fe1a3a08fc72f00f617c4519877481b70b94012807480f7047c2f887750f02054434780d10ade036c16d815f016a0e9c04a84e709d6120c586873900f607845b8415f96161e020a8c0d102a2112c0c481bb08ce0bbc0db8147095e0dfc0e98ad301d5054658881610eea03442b783b5049e0b2c3b1846716b61dea096c2cf0215047e0a480d1825a1a3c08f878101a21d24169801f1252025409d82a50a0a1c7c27684e90a2212b45b287390b261cbc1d68167038104b608f878101a21d241698929012a007c06f89050e720f7c0c688450ee9047e0688c470e9103463ba82d30542034408f868e81a30b4c06881610f02019438940d1825a034416c82db0ec61e04611868e825b2c84169411f96461c4a08ec163025903c6186833d04e902fe10c83ae810f09241054027801e02fc006802718c6021c1b0833d01e208ac62882f481e32d141ce80f0817f009c00681df001d009e0138929088e021c1ae800d16be0e8419c82710285009e007808706ba003419c840b004d021e00681eb03ca0ce41b18b3505fa2202013cafb062e0aaa00fc027023e1f4408e87e105c6021c05f8929003d009e08f8242803f047c3e8811d0fc20b8c305805101a605443f3805f0fde007c3dc8345055a0f4c275816709061e642c987a900f626f401387f1188e161a08ec0b1023a06743f7411d8162057c3f8811d11fa1ee208ec15f0fe2058408f87d10c1605443f38c6d03d212ec16684dd0fd604745db415f887a182c06f81510fce047c3e882dd02be1e640b381d882bf0f1409fc57d001d047e30581510fce0a6c0af83ab042a1fc43f081a1003e28cc27687b90f3213742c98bb7027e1ea412987eb064a02c446482eb023d08563f0821502be0f1430581510fce007c15587b9043e2ddc46d80b0843f182c0af81510fce0f14155821505361fac12a82cb04ba2a9210ac1510fce057c1d5860b0536037c16482e918021f843f584ed09ba04fa0afc7ef02be0e9c3f8415f8fde0674058815f02a21f9c305829b064a05443f3860b05360c2c276847d089e017c3d48593123a1e642c3871302c600445d6419d98e6057e3dc860b02be16740f4415f874e057c3f840bf8f7205443f3860b05361eac05f81e8829b053421f415182a2182a0afc2d90fc105460af8151028d057e0af819d02e61ee20cec15f03521eb20afc0b1033a1fc410a87b909f61e640af82e103d108563f080b1033a1fc417080d303420a8402884ed09d611f424189bd0f5202c402885930f32088c0b18712833b0e9c3f780b1054a1f8402882f109da13d423e84bf18da1ee4623819d0b0d07c60b3822283d307cc3f082a10c1502fe3dc84ab07462c3405f860b02da057c3f786630f310676038871282b30d443f2834b0f9d02be2a685510a6e14f4057853881a30b2405282050b5102a647d80a9168503260fa8498807b0b240ce81e90e120ba40648561001a315c28e81f51816188c01e870702862cfc18f80e90429032638b870d03d21c2405880d904a20564383871303ea0324109890b06e6072c0e8870f0526298c27684f509ba12fc5ab88fb0e021c1422880d116f2144a0f4c24f049a0da42b0419d81621c4417a81e90ac2177c386800d0e261104150861509da13a426e84db033a1c3c6238c570e0e22b40f841e983d208c20cec19d082e04fa0f4c2f305ea0d7c224851302b1047612988ec81fb04744a980fd133d076614c8ba913920ab20e7c2170c710236092808c80ab289c52f897d00aa29820cac97d14b6290452f821f14b106160b384d8827f0a5c0e7412b81b20992064c1f5035902b604e876b06ce318c244409d88221dac19c8184812b02b404a809d0e9604ac064800d0eca093c2b8409d812a1e0c0568691027e1dfc00685710e2a00940cb81d9027a1c84019809d0e762e440798480813b04fc3bf800d0ae2092c3b68451027a065409f877f012a1e0c0568691001a15c438a824b0eda114421b8be90efa09dc04e41959742144a09fc273049203a4570876c819302b404a81d90f061a4409f81e90ef9025638a80ad0d2209bc04a877f04e602541e6877f015a1a4406c819509ea03241814195897e246c623874a812b00342b88195012902b6056877f001a15c4127824b0eca1db41b9823b15b61e0a11dc0ad0efe00342b8824f0eca09b411d874a815b09b41c180ad029109b6056827304d909de1a4851284db27743bf423b847609b2056c00d0efe09245c2876c812b093c3b2406f89da13ac23e848300de02b404a426f85b61dda136c777114a17ca11dc1950f06064c38a419586be112400685710496144c3b6413f801a15c40708195027d07a6006857103d21e0c0ca87ab04961d6c3b6837303ea08ec0e88c5a83d30d7c174841282571dfc3c1874b0d2206540ec82510ae21eac064c2911862316c124842f0ed9031e06380c90cb604ac31a826d006a2e940ca87ab084a0a4432181e903a21952136c26d04dd) (q (ReplayFast.packedGroup 6 0x305454b809100ab01544dc4091834e00ec02380e5001a1f14364851f028101e60f280270076011c072800f0252305404883a7054e0f541eb8663078e002c39680a715de044c17a807901ea023a048c1e5004e003c0948c15012220f404740918afa2bba047c04118b204944a589c306ae26b2042c7931372045402a4083870e073a03dc0cb05f901de13381f90c2d010e04781f2802724a4016400980122a544c780691506297c0078003139e019c10c8043002609e4548801588222fcc04e40099506297c0048a4b022a263c18a8a370f8a02fc4e74009862a085c4c781c5099611bc03b4007931e001c5418009004e297c4e782190121002654a8a83139e2b9c265846f062a085c02084a31496045451b866b091d001e4c78009150628dc00382050082297c3e2848f002a0c142318ab501ee053c52a4009801200346438a95001e08ac197809c8013002403d898e801300340048a95067a297c1b08c47074e0082004c009131d01ee541802703ca2a5457384cb08de01ea004ca83062a085c0e284cb08de002403dcc81149601de25189ce80132a0c4c78041150e0024620866b131e2a0c57384cb08de0d244e7822d0946091c525406d80d21062035c07b066e0732029c31700a501a6035806903c901ae007806d06b60d7c148800d004601dc042845100d603bc04c8451071604f4041800d04b20d241ed812a810b0d7c0348143095e0034077809907d605da041c5f702e101de03682910106277403b408393ba01b4034838b01060d4c036822b001a01b41ad810306420d7c0fa80c102ee02641a4831907b6033a041caaf048101de1af8069001a0d2411382eb1216169c12c80990a4205da036c069035e01b45e484af01fe008a036c069035e0dcc00681c9117603c422483e7020603aa035c06906e6090405c84af085101a6035807700d22f3c007806d1792076c1d4407780da0e7c011406d80da008c3dd8b4680db008c03580690f661f04068406b88920d6403583730046237c1ba406b8046003c29288df063101a601181e5071a0d6c193817507320c3a02dc4af01f5014e157800e809f0a841ec4039801a007c37d819110cd00de19c8198803b007423340338402000200ec54502de16e2008c0110b0231cc2ae83a70b8606a41108239000a065c1a682a90b4a113c0dc80b70a1a16f414d808306f6165c1f985be80230944002c669000a01942e08011006600740c288b4806700cc45b801d116a019401b86f5000a17044118669007213ec455403982de004421980d5053900ce00e88b500ca00142e08669002200cc0c28822803b00741d388b6803b00dc37a801d032e007a00ec0050b8222141548437003a00a401b86f5003e051c0128c6f0a3a2e0c56188b0806f001401b85e110bd00de442804f116e00142e08039006e0aa4637823f0a3a2e0c0f688b1025a0b3c1ee84e909b60ae4122404f91fa217c00285e0807300140a3403780520076002824f0b81001600e800500522e140bf401d803a02ac42f401d803e1bd44428027000a00a462388b706a20b9c0cb82f91525001600e8c470009007644288b70cd2037c0028027007222c4167801d116a119460084e909b605cc45888b70dea0bd41178b42803b24a4002c00501ca2a9c00e4005803a007c334885f01ba1bd400288b7058a12f427880370615001642f801f0dea064400e8053173a12dc24d804f113e30a441f8885000a01a2027cafb0c4500de5c180051109007600f885f11621eb437a8191003a0b443d58b8308ca0a2c442401d91621bd403e885f003e0644029866901ba067c29888b705660b1405482d5097a12dc5b084850936048c58e8acb009e007402d8037016501a60298129003e248c42f82c905d60ba41e48b830f5500e6002805301d22e0c00f803905d60ba437a88b7061613a42568b65107e01ac034889e80d7021460a8394807303a400f866901be0014455805f00a604a408c8be9107e00e4570889e8073014c0cf8669007230a424f833b00ee1bd2002c0c9113e02ec01380050592278408586f4800b007c064889f000a0bac17486f5116e01a6029849d07e620fa002c9e1021a01a437a8005016a231a034c66900da01ac034898280db25840368000821b278437a80f3113e009c085c0d7116e014c094801f1246127441f40d787ce2baa002c85f00a604a4334828b116a05b40028923107d001642f844501ae09ec0c38bfb000a06cc0d88029116212dc164849b110a03cc44f82a900a630a43f040f383a207d411e40b589f616da045c37f168100ce019812900a60524019801f0cd204a402985c111fa164c58586f5107e02d4012818b011622c42668b7f1169022e0948053055204a402985c111f2093c014403381160ef442f88fd0b262c2c62386f5107e02d42e0801f021a00cc0c5802501e6092c2598481113e22c45c988f9005102ae0d480ba808b05a4032402990da00a40a1812900a605243b080c70252014c42781691672070c0d58c6f11320bfc44940298f9e031c3b080450896042c006813d0b62022c055881f0b2623241d3883b006a00a444c818b02de26e2055c0110156047408f410b899e311c2d840458f9e011444b8159021609442d8411f913231cc01a410b9252225c029836b018e037c107836d049208d4114888e808b1d8409e808b001a) (ReplayFast.packedGroup 6 0xa440d287b319020284164879303e602b2050c23300660282018c1eb00d200c463c80db0555001e0038152816b001c1f240b3800e02f204ac00701290076003801c8023001c00840af800e02ba051c007014502b600383648157001c3c340a7800e05ea050c0070385027600381d68137001c2a24099800e04c2049c00703750246003820c811f001c11c408d800e030a044c0070b75021e00381a2810b001c0be4083800e0aa203fc007118501e600385a280ef001c2dc406b800e052202fc007028d0176003854680b7001c2a64059800e158202bc0070ac50156003858a809b001c29b404b800e1622024c0070ae9011e00385988087001c2bb4041800e14f201fc0070b2900f6003857e8077001c2a84039800e16b201ac0070a6900b600385828053001c2a44027800e14ea010c0070a9d0066003855e8027001c299400d800e1642005c0070a7d00262a5800798a20034003800f052200246198c3700262b84074873d02861eac28e833480130034003806504923144013803d0016050c004801918de001c0078c51004e00f444e83c680331a640c887408017001c0068c15168a03a41ca809b0276009c00781e5045a08cc10180470702044416480eb0896060c0104009800e003c6288027007a002c0068065049a0924148814300121a643a08b2311710026220829118de00640048034803308fc0f684af0396037c28e823305921eac18187450d0a1d1c27684e900be137426d8283082e23ba005c00d000e01941268c51001e0a442ef85c9018e002c57080e90286178c28e81910bde1eaa009c0070e0e31443438197189e311c3ae400b801a0a32004c73f164600a2003cc51001a00640058009003e001c577805b007e058c0094007903200240058019043600b409d8c470b26276400381e50209002600c8039000f002408480068073002c00c803912522064577805b009200ea01cc00b0032010401c813b01f600640058041007203a40dc842302762764641800d0b2608740b781e5058501060078c470afa1392005c0190f8a002c0208c4704361394035862d031605aa020c00b00321f1401c80e90372108402084010059010600c87c5001600e407481b908421004020896f004e01da020c125041100e6006821b00b214b4035807f05020842005c0190f8a0e9c494807f001605a40b1862d102e12943c84019801a010c00c808900720e9c4948bf30f3500e600c8043004e003c14883a7125202845a2804d10210066021801900720e9c4948aad0142002c0f289d9064e044c50d40398032003403c801e8033010c00683a71252079c0418019003e00e40cb81930d95006602183a71252079c04180570082050c0948c59001a2cf4005862d00fe003c148824904c2147c00c804b0f29010e02e8043010a01540438387022d021e02e81e70086020c53c8261011a0002042c05d03ce010c041800d003e021c042812f14f1021e02e800d003e079c0218083130e04944a54085801a007c0f380830602010415b812f145d020e0038853144e0024556851a808700340138089168a011419780430f3603a45858ae1020a21f4195800880bb003c02e80270561017602e8079822a1e4a02ec00d0082007c02e8a6d06020454523824d060e271202ec00d003e01041c38a6b022a0c0410b8a45060e270a02bc00d005e0be44c18a2d037e29d40838064809305a40ae878d01c500560908454800f25f400a89911312085c0048311038a130c263894d000e125428080ed12e604544b487c50105005600a806912fa019400789890f8a001c0a48147014604dc056401592f60e0c001804900120e1c4c889890626003c4a68057002a2632027c0fd04d101160a28085008a192c02780790db2001421b8be707a6063c02e81dc80f331cc0a2404f808a00143258145009e0b6404240458c9601140a28079010b0e9c44640798c96001403c86d900a20b6c06f81a109d6120c4de88370b26206c0b1806480f30514639864b008b0114424406393522704033895280ab261c1c38984807b003400f803d049a08cc384404b8162034c04680931666088a01dc00d0d920ad40718163026500860068c57010e0192009c2490f29001e0038019004230540038013152e086a009c063000f008460a803b00263054010803b125201dc013804b0f8a001a025cc15004200ec4948c4706ee2d141228077004e04ec0cb810f03aa0444025404785120cb201dc15b08422472010cb45001a045401080e902762b8407f80fb13b21fe41848593048a311c1b0810503de000c0de83cb00ce1c640da4021803230540318663043500660108142800f010400381a7010a0c4c01d801900ce052a01dc991010625a2010cb45182a04a401d804701ca015401084b1008601e408a808f107a0e9c1be407989622d14581837c808700340448b030765008602a803b008e03940078291168a0034003807901120cbc001879b009a00841318371008626e2026c32f01120d240068041094e0e9c112839706ce05e419e820516de08fc026819502d20b0a03ccc15010a2c24331802080ab009c0f28079000e024404c809d09ca015204ecc1502a9026601381a7001e0a4401d8c15001a04545778793160e14b44288249070e08cc4c882c902121eac0a68740812307940138c15074e02443318aee8123)))) (q (q (ReplayFast.packedGroup 5 0xb640024013800a002c063801305b60b2c05980928027002c063801f074e02d403c806f013600240708037000a02ec06084e709d6120c0098093004a0e3c406806d017a112c2c983e90a460e9400b81e301d6084c19483c28027058447e81f300d9002e1278009819202bc00482f3005500260108027001602bc00480c90026033c01b83f701520bd4117402180ba0084013800b0052033401a4027804e0132014c0af001203241688012804f0324009805b005200e41c2838700ba0e9c010803b0082164c2798026807702bc004819b07c2032a014c0370192004c06c80b500fa00ec04d80af0012016c220805d0132237427684dd0186062c02085230b260e9400b80270652018401440c3806e0e9c54780970555026605a809b00b6026404bcc6f00bd01f60648013015e0024168805b088201f41ee819704ae14a404b826b00b902be02d80c3015e017401b804d0192004c17483a701ae00844b2800a815f0324009805d05b6016c126809b018e14741f980ae805700dc02680c90026016c063802b069e0b7c4f3407980f2026a067c3a70075032606480308197016c21d829f063a0eb41d5802709f600a2064c05f019223f4026803918e6232420f80370042017414f809b016a31bc1f880290556097c39180088193030c02d40b381362d6c05940c3849a031a059c00904a201ba03cc1f505d20b040798bcc80a7072c26b404791fa00c2000c00101050116257805e807300ec1a6805a803b00741a68044803b00e41288044802f005c03c8017008e101c20683a703ee078c0294001803a02cc0004017881a101c061801703c9030e1038341074e079444081ea813b094400f4047808e027404381e303f6055c103832303c9011e179840d119200c200ac015008d02b600a80ac8037005400d4045802a011205ac015016902ce00a80b2812b005404a401d802a0072008c0150021001600a800480cb005403240af802a02ba00fc015003d029e00a80a6813b005404e409b802a026a044c0150111021e00a8086810b00540424083802a020a060c01508c902fe00a8b8280f3005403c4077802a01da02dc01500b502f600a862e8177005433b4019802a006205cc0150cdd028600a8620812700542ec400d802a0032046c0150ddd01be00a867280db005431e406b802a19e202fc01500bd00c600a806a8047024c00ac06d0046003c01882c7027a0052036c06d028900c60188b86802b00c4050808d04960052034c0d300dd00de0348037001d02b633c818d0c5d011e00f86bf004a011a051c43b0711006e00d807880d301a4051806a806f01a401b40a180d200c401181eb03ca) (ReplayFast.packedGroup 4 0x65c00a4017925e0924128803e802b01d402889bd00290036009800d012e0212006c00d00be31bc04d400d81b20a9c148805f0042007400b843d00a20b6c27384ed09de11f428884f703e20034128805700fe0cac58f806907a2049420d80a2801b0194038800c803b007402f40218002138200ecc6f00ed004e0738013013e31cc023808117a2046a009c4311192108c0008012803700041f1401798de020a001c00f0f3e02541d3801d004600dc000896f038d00060018037000208b2001c001035a021a000c05f048e0004055813f002d0006001805f026e00c412388c9037202dc00b80f9160e0c3c1a181f707ea000200bcaef03ca006a001c00f0006017c09a8137006200dc0108017004a112c1558b6903fa2e3c12d40258d9e15f40804017802e0be2010c8c9014a09142108354800700c405583a700be04dc01b8247001e01ec6398793009e002c0398011005e019c0108063024a000a005c00b018d008651080c51429004e09c805e800b004c03580210126001400580c7013602d402f851d18de01bc22e80b880430084009806b003e00940a1806d03261eac04d80b5017e022c060402598e6004c035800901c2001400f80bb004a02b42c980a1161e05940324025800a02ec00480e1108a0f741ef806f07e602f2010c01300d6)) (q (ReplayFast.packedGroup 2 0x120c170805901b2002405382a7002200b402889bd11aa010c0b185930091000600181eb006200341558005074e0044006801307e60bd413e825d006e00041198033001603d40488062800b003415583a7001a004c14882ab011e004402f801b01122e8c16c84eb0906138c00b8005002a0064125808c802b) (q (ReplayFast.packedGroup 1 0x3c00183a7013a15f400340038006027402c801f00960cac2208009000e05bc124803d09f60114029802c8007027402a8031052231cc058830b09d6) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17715 : (runProg 6 (evenMask 217) (s17715,get4 s17715 0) p17715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h36 h40 h48 h70 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u114 114)
  have u66 := (R (R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86) u114 114)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s17715 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5488 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R (R Z7115 u74 74) u92 92) u116 116),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z3201,(R (R Z4943 u76 76) u86 86)⟩,⟨⟨(R u79 Z647 79),(R (R Z5768 u36 36) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2212 u47 47),(R (R Z7693 u94 94) u98 98),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3451,(R Z5060 u84 84)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z6330,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,(R u48 (R u40 Z2465 40) 48),Z3813,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R (R Z1496 u89 89) u94 94),(R (R Z6824 u68 68) u92 92),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2855,(R (R Z4792 u86 86) u106 106),(R Z5311 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5623,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1942,(R Z7168 u74 74),Z1942,Z1942⟩,(R u127 Z3249 127),(R Z4988 u76 76)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z5821 u106 106),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u48 Z2255 48),(R Z7761 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3553,(R Z5080 u86 86)⟩,⟨⟨Z1085,(R (R Z6524 u94 94) u116 116),Z1085,Z1085⟩,(R u113 Z2633 113),Z3875,(R Z5220 u84 84)⟩,⟨⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6881 u68 68) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u122 Z2992 122),(R Z4859 u36 36),(R (R Z5353 u36 36) u86 86)⟩⟩,⟨⟨⟨Z353,Z5707,Z353,Z353⟩,⟨(R Z2028 u104 104),(R (R Z7423 u92 92) u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 (R u48 Z3272 48) 63),(R Z5011 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z5996 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2342,Z3620,Z5136⟩,⟨⟨(R u88 Z1228 88),Z6682,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u113 Z2738 113),(R (R Z4741 u36 36) u76 76),(R Z5260 u84 84)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6978 u70 70) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3063 127),(R Z4886 u106 106),(R (R Z5374 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R Z5736 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u106 106),(R (R Z7641 u92 92) u94 94),(R (R (R Z2133 u73 73) u97 97) u106 106),(R (R (R Z2133 u73 73) u97 97) u106 106)⟩,Z3328,(R Z5034 u76 76)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z6136 u74 74),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R u48 Z2364 48),Z3733,(R Z5158 u106 106)⟩,⟨⟨Z1401,(R (R Z6744 u68 68) u74 74),Z1401,Z1401⟩,(R (R Z2801 u86 86) u114 114),(R (R Z4768 u84 84) u86 86),(R (R Z5278 u84 84) u106 106)⟩,⟨⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z7014 u70 70),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,(R u63 Z3140 63),(R (R Z4924 u76 76) u84 84),(R (R Z5400 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z5493 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u40 Z1926 40),(R (R Z7123 u74 74) u94 94),(R u40 Z1926 40),(R u40 Z1926 40)⟩,Z3211,(R (R Z4947 u76 76) u86 86)⟩,⟨⟨Z677,(R (R Z5773 u36 36) u106 106),Z677,Z677⟩,⟨Z2223,(R Z7703 u94 94),Z2223,Z2223⟩,Z3460,(R Z5064 u84 84)⟩,⟨⟨Z990,(R Z6430 u89 89),Z990,Z990⟩,(R u113 Z2530 113),Z3831,(R (R Z5199 u84 84) u86 86)⟩,⟨⟨Z1504,(R (R (R Z6829 u68 68) u94 94) u98 98),Z1504,Z1504⟩,(R Z2881 u24 24),(R Z4797 u86 86),(R (R Z5320 u86 86) u106 106)⟩⟩,⟨⟨⟨Z263,(R Z5653 u36 36),Z263,Z263⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z7333 u92 92) u98 98),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,(R u127 Z3254 127),(R (R Z4992 u36 36) u76 76)⟩,⟨⟨(R u15 Z726 15),(R Z5838 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z7846 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3575,(R Z5085 u86 86)⟩,⟨⟨Z1129,(R Z6556 u98 98),Z1129,Z1129⟩,(R Z2645 u116 116),Z3880,(R Z5238 u84 84)⟩,⟨⟨Z1606,(R (R Z6897 u70 70) u74 74),Z1606,Z1606⟩,(R u122 (R (R Z3012 u106 106) u114 114) 122),(R Z4865 u36 36),(R Z5360 u86 86)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5714 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z7439 u94 94),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,(R u127 Z3292 127),(R (R Z5015 u36 36) u76 76)⟩,⟨⟨(R u79 Z753 79),(R (R Z6020 u68 68) u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2348,Z3639,(R Z5141 u106 106)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z6716 u68 68) u70 70),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2753,(R Z4745 u76 76),(R Z5265 u84 84)⟩,⟨⟨(R Z1737 u2 2),(R (R Z6986 u70 70) u94 94),(R Z1737 u2 2),(R Z1737 u2 2)⟩,Z3091,(R (R Z4904 u76 76) u84 84),(R (R Z5380 u36 36) u86 86)⟩⟩,⟨⟨⟨Z580,Z5752,Z580,Z580⟩,⟨Z2138,(R (R Z7648 u92 92) u98 98),Z2138,Z2138⟩,Z3357,(R (R Z5039 u76 76) u106 106)⟩,⟨⟨(R u79 Z792 79),(R Z6156 u74 74),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2382,Z3758,Z5163⟩,⟨⟨Z1411,(R (R Z6768 u68 68) u94 94),Z1411,Z1411⟩,Z2806,(R Z4775 u84 84),(R (R Z5285 u84 84) u106 106)⟩,⟨⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R Z7056 u74 74) u92 92),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,(R u127 Z3154 127),(R (R Z4929 u76 76) u84 84),(R Z5406 u86 86)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z5601 u106 106),Z158,Z158⟩,⟨Z1931,(R (R Z7132 u74 74) u98 98),Z1931,Z1931⟩,(R u122 Z3220 122),(R (R Z4956 u36 36) u76 76)⟩,⟨⟨Z690,Z5793,Z690,Z690⟩,⟨Z2242,(R (R Z7727 u94 94) u116 116),Z2242,Z2242⟩,Z3505,(R Z5071 u84 84)⟩,⟨⟨Z1048,(R (R Z6456 u92 92) u98 98),Z1048,Z1048⟩,(R u49 Z2542 49),Z3860,(R (R Z5203 u84 84) u86 86)⟩,⟨⟨Z1514,(R (R Z6837 u68 68) u94 94),Z1514,Z1514⟩,Z2912,Z4835,(R Z5341 u86 86)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5662,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R Z7343 u94 94) u98 98),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,(R u127 Z3263 127),(R Z5000 u76 76)⟩,⟨⟨(R u15 Z738 15),(R Z5844 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3594,Z5093⟩,⟨⟨(R u88 Z1158 88),Z6584,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R Z2671 u36 36),(R Z4661 u106 106),(R Z5245 u84 84)⟩,⟨⟨(R Z1628 u24 24),(R (R Z6929 u70 70) u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z3045 127),(R Z4869 u106 106),(R Z5364 u86 86)⟩⟩,⟨⟨⟨Z472,Z5723,Z472,Z472⟩,⟨(R u48 (R u40 Z2050 40) 48),Z7481,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,(R u127 Z3299 127),(R Z5021 u76 76)⟩,⟨⟨Z758,(R Z6082 u70 70),Z758,Z758⟩,(R u48 Z2352 48),Z3645,(R Z5148 u36 36)⟩,⟨⟨Z1349,(R (R Z6726 u68 68) u70 70),Z1349,Z1349⟩,Z2773,(R Z4750 u76 76),(R (R Z5269 u36 36) u84 84)⟩,⟨⟨Z1796,(R (R Z6990 u70 70) u94 94),Z1796,Z1796⟩,Z3096,(R Z4912 u76 76),(R Z5387 u86 86)⟩⟩,⟨⟨⟨Z589,(R Z5758 u36 36),Z589,Z589⟩,⟨Z2145,(R (R Z7679 u92 92) u116 116),Z2145,Z2145⟩,Z3392,(R Z5045 u76 76)⟩,⟨⟨Z917,(R Z6246 u92 92),Z917,Z917⟩,(R (R Z2395 u106 106) u112 112),Z3762,(R Z5172 u106 106)⟩,⟨⟨(R Z1415 u26 26),(R (R Z6781 u68 68) u92 92),(R Z1415 u26 26),(R Z1415 u26 26)⟩,(R u127 Z2837 127),(R Z4782 u84 84),(R (R Z5292 u84 84) u106 106)⟩,⟨⟨Z1894,(R (R Z7071 u74 74) u94 94),Z1894,Z1894⟩,(R u127 Z3165 127),(R (R Z4934 u76 76) u84 84),(R Z5416 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R Z167 u2 2) u36 36),(R Z5608 u36 36),(R (R Z167 u2 2) u36 36),(R (R Z167 u2 2) u36 36)⟩,⟨(R u40 Z1937 40),(R Z7161 u74 74),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R u63 Z3238 63),(R Z4982 u76 76)⟩,⟨⟨Z695,(R Z5800 u106 106),Z695,Z695⟩,⟨(R u48 Z2248 48),(R Z7744 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3534,(R Z5076 u86 86)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R Z6476 u92 92),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,(R u49 Z2597 49),Z3866,(R Z5213 u84 84)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6875 u68 68) u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u122 (R u113 Z2943 113) 122),Z4846,(R Z5349 u86 86)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5671 u36 36),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z2015,(R Z7389 u116 116),Z2015,Z2015⟩,(R u63 Z3268 63),(R (R Z5005 u76 76) u106 106)⟩,⟨⟨(R u79 Z744 79),(R (R Z5960 u68 68) u74 74),(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2319 u47 47),Z3615,Z5118⟩,⟨⟨Z1181,(R Z6620 u116 116),Z1181,Z1181⟩,(R u113 Z2727 113),(R Z4736 u76 76),(R Z5255 u84 84)⟩,⟨⟨(R (R Z1655 u92 92) u94 94),(R (R (R Z6971 u70 70) u92 92) u94 94),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,(R u127 Z3056 127),Z4881,(R Z5370 u86 86)⟩⟩,⟨⟨⟨(R u15 Z513 15),Z5731,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z2107,(R (R Z7634 u92 92) u94 94),Z2107,Z2107⟩,Z3321,(R Z5027 u76 76)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z6108 u74 74),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u48 Z2360 48),Z3706,(R Z5154 u36 36)⟩,⟨⟨(R (R Z1390 u89 89) u92 92),(R (R Z6733 u68 68) u74 74),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2781,Z4759,(R (R Z5274 u36 36) u84 84)⟩,⟨⟨(R (R Z1813 u67 67) u97 97),(R (R Z6999 u70 70) u98 98),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R (R Z3122 u92 92) u116 116),(R Z4918 u76 76),(R Z5394 u86 86)⟩⟩,⟨⟨⟨(R u15 Z620 15),(R Z5763 u36 36),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2154,(R (R Z7685 u92 92) u116 116),Z2154,Z2154⟩,Z3420,(R Z5055 u76 76)⟩,⟨⟨Z961,Z6272,Z961,Z961⟩,(R (R Z2400 u106 106) u112 112),Z3793,Z5186⟩,⟨⟨Z1471,(R Z6791 u68 68),Z1471,Z1471⟩,(R u127 Z2847 127),(R Z4788 u86 86),(R (R Z5297 u84 84) u106 106)⟩,⟨⟨Z1905,(R (R (R Z7108 u74 74) u92 92) u98 98),Z1905,Z1905⟩,Z3197,(R (R Z4939 u76 76) u86 86),(R Z5464 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5489 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7116 u74 74) u92 92),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z3203 u58 58),(R (R Z4944 u76 76) u86 86)⟩,⟨⟨(R u79 Z648 79),(R (R Z5769 u36 36) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2214 u47 47),(R (R (R Z7694 u94 94) u98 98) u116 116),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3452,(R Z5061 u84 84)⟩,⟨⟨Z978,Z6336,Z978,Z978⟩,(R u48 (R Z2477 u47 47) 48),Z3823,(R (R Z5196 u84 84) u86 86)⟩,⟨⟨(R Z1497 u94 94),(R (R Z6825 u68 68) u92 92),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2859,(R Z4793 u86 86),(R Z5312 u84 84)⟩⟩,⟨⟨⟨Z255,(R Z5635 u106 106),Z255,Z255⟩,⟨Z1943,(R Z7295 u92 92),Z1943,Z1943⟩,(R u127 Z3250 127),(R Z4989 u76 76)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5822 u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z2258,Z7810,Z2258,Z2258⟩,Z3559,(R (R Z5081 u86 86) u106 106)⟩,⟨⟨Z1086,(R Z6536 u98 98),Z1086,Z1086⟩,(R u113 Z2634 113),Z3877,(R Z5235 u84 84)⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6889 u70 70) u74 74) u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u122 (R u90 Z2995 90) 122),(R Z4860 u36 36),(R Z5354 u86 86)⟩⟩,⟨⟨⟨(R u40 Z366 40),(R Z5708 u36 36),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z2029,(R Z7429 u92 92),Z2029,Z2029⟩,(R u63 Z3273 63),(R (R Z5012 u36 36) u76 76)⟩,⟨⟨(R u79 Z749 79),(R Z6008 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2344,Z3632,Z5137⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6692 u116 116),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R u113 Z2743 113),(R Z4742 u76 76),(R (R Z5261 u84 84) u106 106)⟩,⟨⟨(R (R Z1734 u2 2) u36 36),(R (R (R Z6979 u70 70) u92 92) u116 116),(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,Z3068,(R Z4888 u106 106),(R (R (R Z5375 u36 36) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R Z5737 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u106 106),(R (R Z7644 u92 92) u98 98),(R (R (R Z2134 u73 73) u97 97) u106 106),(R (R (R Z2134 u73 73) u97 97) u106 106)⟩,Z3351,(R Z5035 u76 76)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z6140 u74 74),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,Z2366,Z3735,Z5159⟩,⟨⟨Z1402,(R (R Z6746 u68 68) u74 74),Z1402,Z1402⟩,(R (R Z2802 u86 86) u114 114),(R Z4771 u84 84),(R Z5282 u84 84)⟩,⟨⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R Z7028 u70 70) u116 116),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,(R u127 Z3151 127),(R (R Z4926 u76 76) u84 84),(R (R Z5401 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z5598 u36 36),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u40 Z1927 40),(R (R (R Z7125 u74 74) u94 94) u116 116),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u122 Z3214 122),(R (R Z4949 u76 76) u86 86)⟩,⟨⟨Z678,(R Z5786 u36 36),Z678,Z678⟩,⟨Z2236,(R Z7708 u94 94),Z2236,Z2236⟩,Z3465,(R Z5065 u84 84)⟩,⟨⟨Z1023,(R Z6436 u89 89),Z1023,Z1023⟩,(R u113 Z2531 113),Z3832,(R (R Z5200 u84 84) u86 86)⟩,⟨⟨Z1508,(R (R Z6834 u68 68) u94 94),Z1508,Z1508⟩,(R u88 Z2889 88),(R Z4798 u86 86),(R Z5325 u86 86)⟩⟩,⟨⟨⟨Z267,Z5654,Z267,Z267⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R Z7338 u92 92),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,(R u127 Z3257 127),(R Z4993 u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z5840 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3585,(R Z5086 u86 86)⟩,⟨⟨(R Z1153 u24 24),(R (R Z6558 u98 98) u116 116),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2665,Z3881,(R Z5239 u84 84)⟩,⟨⟨Z1618,(R Z6917 u70 70),Z1618,Z1618⟩,(R u63 Z3024 63),(R Z4866 u36 36),(R Z5361 u86 86)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5715 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z7441 u94 94) u116 116),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,(R u127 Z3294 127),(R (R Z5018 u36 36) u76 76)⟩,⟨⟨(R u79 Z754 79),(R (R Z6032 u70 70) u74 74),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u48 Z2349 48),Z3641,Z5145⟩,⟨⟨(R Z1259 u26 26),(R (R (R Z6719 u68 68) u70 70) u92 92),(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2767,(R Z4746 u76 76),(R Z5266 u84 84)⟩,⟨⟨Z1765,(R (R Z6987 u70 70) u94 94),Z1765,Z1765⟩,(R Z3092 u58 58),(R (R Z4905 u76 76) u86 86),(R (R Z5381 u36 36) u86 86)⟩⟩,⟨⟨⟨Z581,(R Z5753 u36 36),Z581,Z581⟩,⟨Z2140,(R (R (R Z7649 u92 92) u98 98) u116 116),Z2140,Z2140⟩,Z3359,(R (R Z5040 u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6160 u74 74) u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2383,Z3759,Z5164⟩,⟨⟨Z1412,(R Z6774 u68 68),Z1412,Z1412⟩,(R u63 Z2815 63),(R Z4776 u84 84),(R Z5289 u84 84)⟩,⟨⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116),(R (R Z7057 u74 74) u94 94),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116)⟩,(R u127 Z3162 127),(R (R (R Z4930 u76 76) u84 84) u106 106),(R Z5409 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u36 36),Z5605,(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,⟨Z1934,(R (R Z7133 u74 74) u98 98),Z1934,Z1934⟩,(R Z3227 u94 94),(R (R Z4959 u76 76) u106 106)⟩,⟨⟨Z691,(R Z5796 u106 106),Z691,Z691⟩,⟨(R u48 Z2243 48),(R Z7728 u94 94),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3506,(R Z5072 u84 84)⟩,⟨⟨Z1064,(R Z6460 u92 92),Z1064,Z1064⟩,(R u49 Z2544 49),Z3861,(R (R Z5205 u84 84) u86 86)⟩,⟨⟨Z1515,(R (R Z6843 u68 68) u98 98),Z1515,Z1515⟩,(R u49 Z2929 49),Z4836,(R Z5343 u86 86)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5663 u36 36),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),(R Z7348 u94 94),(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,(R u63 Z3265 63),(R (R Z5002 u36 36) u76 76)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5846 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,Z2300,Z3595,(R Z5095 u106 106)⟩,⟨⟨(R u88 Z1159 88),Z6588,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u49 Z2706 49),(R Z4733 u76 76),(R Z5246 u84 84)⟩,⟨⟨Z1629,(R (R Z6934 u70 70) u92 92),Z1629,Z1629⟩,(R u127 Z3049 127),Z4873,(R Z5365 u86 86)⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u26 26),Z5724,(R (R Z480 u2 2) u26 26),(R (R Z480 u2 2) u26 26)⟩,⟨Z2083,(R (R Z7573 u89 89) u92 92),Z2083,Z2083⟩,Z3317,(R (R Z5022 u76 76) u106 106)⟩,⟨⟨(R u15 Z759 15),(R Z6088 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2355,Z3661,(R Z5149 u36 36)⟩,⟨⟨Z1366,(R (R Z6727 u68 68) u70 70),Z1366,Z1366⟩,Z2774,(R Z4751 u84 84),(R (R (R Z5270 u36 36) u84 84) u106 106)⟩,⟨⟨Z1797,(R (R Z6993 u70 70) u98 98),Z1797,Z1797⟩,(R Z3097 u58 58),(R Z4913 u76 76),(R Z5388 u86 86)⟩⟩,⟨⟨⟨Z590,(R Z5759 u36 36),Z590,Z590⟩,⟨Z2147,(R Z7680 u92 92),Z2147,Z2147⟩,Z3394,(R Z5048 u76 76)⟩,⟨⟨Z922,(R Z6248 u92 92),Z922,Z922⟩,(R (R Z2396 u106 106) u112 112),Z3763,(R Z5173 u106 106)⟩,⟨⟨Z1452,(R (R Z6782 u68 68) u94 94),Z1452,Z1452⟩,(R u127 Z2840 127),(R Z4783 u84 84),(R (R Z5293 u84 84) u106 106)⟩,⟨⟨Z1896,(R Z7077 u74 74),Z1896,Z1896⟩,(R u127 Z3166 127),(R (R Z4935 u76 76) u84 84),(R Z5417 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R Z5614 u36 36),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u40 Z1939 40),(R Z7163 u74 74),(R u40 Z1939 40),(R u40 Z1939 40)⟩,(R u63 Z3241 63),(R Z4983 u76 76)⟩,⟨⟨Z696,(R Z5801 u106 106),Z696,Z696⟩,⟨(R u48 Z2249 48),(R Z7746 u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3536,(R Z5077 u86 86)⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R Z6484 u92 92) u116 116),(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,(R u49 Z2598 49),Z3868,(R Z5214 u84 84)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R Z6876 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u122 (R u113 Z2946 113) 122),(R Z4849 u36 36),(R Z5350 u86 86)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z5673 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z2024 u104 104),Z7390,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3269 63),(R Z5006 u76 76)⟩,⟨⟨(R u79 Z745 79),(R Z5968 u68 68),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2329,Z3616,Z5127⟩,⟨⟨(R u88 Z1216 88),Z6656,(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u113 Z2731 113),(R Z4738 u76 76),(R Z5256 u84 84)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6972 u70 70) u92 92) u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3057 127),Z4882,(R Z5371 u86 86)⟩⟩,⟨⟨⟨(R u15 Z517 15),(R Z5732 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z2121,(R (R Z7635 u92 92) u94 94),Z2121,Z2121⟩,Z3323,(R Z5028 u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z6112 u74 74),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u48 Z2361 48),Z3716,(R Z5155 u36 36)⟩,⟨⟨(R Z1393 u89 89),(R (R (R Z6736 u68 68) u74 74) u92 92),(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2782,Z4760,(R (R Z5275 u36 36) u84 84)⟩,⟨⟨(R (R Z1814 u67 67) u97 97),(R Z7007 u70 70),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z3124,(R Z4919 u76 76),(R Z5395 u86 86)⟩⟩,⟨⟨⟨(R u15 Z621 15),(R Z5765 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2189,(R (R Z7689 u94 94) u98 98),Z2189,Z2189⟩,Z3432,(R Z5056 u76 76)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z6276,(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,(R u127 (R u79 Z2443 79) 127),Z3794,Z5191⟩,⟨⟨Z1493,(R (R (R Z6807 u68 68) u89 89) u94 94),Z1493,Z1493⟩,(R u127 Z2849 127),(R (R Z4789 u36 36) u86 86),(R Z5304 u84 84)⟩,⟨⟨Z1911,(R (R Z7112 u74 74) u92 92),Z1911,Z1911⟩,(R Z3198 u58 58),(R (R Z4940 u76 76) u86 86),(R (R Z5466 u36 36) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z5491 u106 106),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1924,(R (R (R Z7118 u74 74) u94 94) u98 98),Z1924,Z1924⟩,(R u122 Z3208 122),(R (R (R Z4945 u76 76) u86 86) u106 106)⟩,⟨⟨(R u79 Z660 79),(R (R Z5771 u36 36) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2217,(R (R Z7695 u94 94) u98 98),Z2217,Z2217⟩,Z3456,(R Z5062 u84 84)⟩,⟨⟨Z979,(R (R Z6410 u89 89) u98 98),Z979,Z979⟩,(R u49 Z2509 49),Z3829,(R (R Z5197 u84 84) u86 86)⟩,⟨⟨Z1502,(R (R (R Z6826 u68 68) u92 92) u116 116),Z1502,Z1502⟩,(R u40 Z2862 40),(R Z4794 u86 86),(R Z5316 u86 86)⟩⟩,⟨⟨⟨Z261,(R Z5636 u106 106),Z261,Z261⟩,⟨Z1944,(R Z7304 u116 116),Z1944,Z1944⟩,(R u127 Z3251 127),(R Z4990 u76 76)⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z5835,(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u48 Z2261 48),Z7833,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3561,(R Z5082 u86 86)⟩,⟨⟨Z1096,(R Z6548 u98 98),Z1096,Z1096⟩,(R u113 Z2635 113),Z3878,(R Z5236 u84 84)⟩,⟨⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6890 u70 70) u74 74) u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u122 (R u90 Z2998 90) 122),(R (R Z4861 u36 36) u106 106),(R (R Z5356 u86 86) u106 106)⟩⟩,⟨⟨⟨(R Z374 u24 24),(R Z5709 u36 36),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z7431 u92 92) u116 116),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,(R u63 (R u48 Z3274 48) 63),(R (R Z5013 u36 36) u76 76)⟩,⟨⟨(R u79 Z750 79),(R Z6012 u68 68),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2345,Z3633,(R Z5138 u36 36)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z6713 u68 68) u70 70) u74 74),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R u113 Z2744 113),(R Z4743 u76 76),(R Z5262 u84 84)⟩,⟨⟨(R (R Z1735 u2 2) u36 36),(R (R Z6980 u70 70) u92 92),(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,Z3071,Z4901,(R (R Z5376 u36 36) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z5750,(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7646 u92 92) u98 98),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3352,(R (R Z5036 u76 76) u106 106)⟩,⟨⟨(R u79 Z786 79),(R Z6148 u74 74),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2367,Z3739,Z5160⟩,⟨⟨Z1403,(R Z6764 u68 68),Z1403,Z1403⟩,(R (R Z2804 u86 86) u114 114),(R Z4773 u84 84),(R Z5283 u84 84)⟩,⟨⟨(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),(R Z7029 u70 70),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116)⟩,(R u127 Z3152 127),(R (R (R Z4927 u36 36) u76 76) u84 84),(R (R Z5402 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5599,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u40 Z1928 40),(R (R Z7126 u74 74) u94 94),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u122 Z3215 122),(R (R Z4950 u76 76) u86 86)⟩,⟨⟨Z688,(R Z5787 u36 36),Z688,Z688⟩,⟨Z2240,(R (R Z7724 u94 94) u116 116),Z2240,Z2240⟩,Z3467,(R (R Z5066 u84 84) u106 106)⟩,⟨⟨Z1025,(R Z6444 u89 89),Z1025,Z1025⟩,(R u113 Z2534 113),Z3854,(R (R (R Z5201 u84 84) u86 86) u106 106)⟩,⟨⟨Z1509,(R (R Z6835 u68 68) u94 94),Z1509,Z1509⟩,(R u88 Z2900 88),(R Z4806 u106 106),(R Z5326 u86 86)⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5660,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),(R Z7339 u92 92),(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,(R u127 Z3259 127),(R (R Z4995 u76 76) u106 106)⟩,⟨⟨(R u15 Z731 15),(R Z5841 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R Z2292 u76 76) u106 106),Z3589,(R Z5087 u86 86)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6560 u98 98) u116 116),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R Z2668 u36 36),Z3883,(R (R Z5240 u84 84) u106 106)⟩,⟨⟨Z1619,(R (R Z6920 u70 70) u92 92),Z1619,Z1619⟩,(R u63 Z3025 63),(R Z4867 u36 36),(R Z5362 u86 86)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5716 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z7459,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,(R u127 Z3295 127),(R (R Z5019 u36 36) u76 76)⟩,⟨⟨(R u79 Z755 79),(R Z6038 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u48 Z2350 48),Z3642,Z5146⟩,⟨⟨Z1341,(R (R (R Z6720 u68 68) u70 70) u94 94),Z1341,Z1341⟩,Z2768,(R Z4748 u76 76),(R Z5267 u84 84)⟩,⟨⟨(R Z1788 u36 36),(R (R Z6988 u70 70) u94 94),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3094 u58 58),(R Z4910 u76 76),(R Z5382 u86 86)⟩⟩,⟨⟨⟨Z585,(R (R Z5754 u36 36) u106 106),Z585,Z585⟩,⟨Z2141,(R (R Z7650 u92 92) u98 98),Z2141,Z2141⟩,Z3378,(R (R Z5041 u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6164 u74 74),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2384,Z3760,(R Z5165 u106 106)⟩,⟨⟨Z1413,(R Z6775 u68 68),Z1413,Z1413⟩,(R u63 Z2826 63),(R (R Z4777 u84 84) u106 106),(R Z5290 u84 84)⟩,⟨⟨Z1871,(R Z7063 u74 74),Z1871,Z1871⟩,(R u127 Z3163 127),(R (R Z4931 u76 76) u84 84),(R Z5411 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u36 36),Z5606,(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,⟨(R u40 Z1935 40),(R (R Z7135 u74 74) u98 98),(R u40 Z1935 40),(R u40 Z1935 40)⟩,(R u63 Z3233 63),(R Z4980 u76 76)⟩,⟨⟨Z693,(R Z5797 u106 106),Z693,Z693⟩,⟨Z2245,(R (R Z7730 u94 94) u116 116),Z2245,Z2245⟩,Z3517,(R Z5073 u86 86)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R Z6472 u92 92),(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,(R u49 Z2547 49),Z3863,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨Z1516,(R (R Z6844 u68 68) u98 98),Z1516,Z1516⟩,(R u49 Z2932 49),Z4841,(R Z5344 u86 86)⟩⟩,⟨⟨⟨(R u15 Z314 15),(R (R Z5665 u36 36) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u40 Z1978 40),(R Z7349 u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R u63 Z3266 63),(R Z5003 u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z5850 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2301,Z3613,Z5115⟩,⟨⟨(R u88 Z1161 88),Z6610,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u49 Z2707 49),(R (R Z4734 u76 76) u84 84),(R Z5250 u84 84)⟩,⟨⟨(R Z1630 u24 24),(R Z6941 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z3050 127),(R Z4876 u106 106),(R (R Z5366 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u26 26),(R Z5725 u106 106),(R (R Z483 u2 2) u26 26),(R (R Z483 u2 2) u26 26)⟩,⟨Z2084,(R (R (R Z7585 u89 89) u94 94) u116 116),Z2084,Z2084⟩,Z3318,(R Z5023 u76 76)⟩,⟨⟨(R u15 Z760 15),(R (R Z6092 u70 70) u116 116),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2358,Z3663,(R (R Z5150 u36 36) u106 106)⟩,⟨⟨(R (R Z1388 u89 89) u92 92),(R (R (R Z6728 u68 68) u70 70) u116 116),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2776,(R Z4752 u86 86),(R (R Z5271 u36 36) u84 84)⟩,⟨⟨Z1799,(R (R Z6996 u70 70) u98 98),Z1799,Z1799⟩,(R u122 Z3100 122),(R (R Z4914 u76 76) u106 106),(R Z5389 u86 86)⟩⟩,⟨⟨⟨Z591,(R Z5760 u36 36),Z591,Z591⟩,⟨Z2149,(R (R Z7682 u92 92) u116 116),Z2149,Z2149⟩,Z3395,(R Z5050 u76 76)⟩,⟨⟨Z940,(R Z6250 u94 94),Z940,Z940⟩,(R (R Z2397 u106 106) u112 112),Z3764,(R Z5175 u106 106)⟩,⟨⟨Z1455,(R Z6788 u68 68),Z1455,Z1455⟩,(R u127 Z2841 127),(R Z4786 u86 86),(R (R Z5295 u84 84) u106 106)⟩,⟨⟨Z1899,(R (R (R Z7096 u74 74) u89 89) u94 94),Z1899,Z1899⟩,Z3175,(R (R Z4936 u76 76) u84 84),(R Z5436 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R Z5615 u36 36),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u40 Z1940 40),(R (R Z7164 u74 74) u116 116),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u63 (R Z3247 u47 47) 63),(R (R Z4984 u76 76) u106 106)⟩,⟨⟨Z697,Z5810,Z697,Z697⟩,⟨Z2252,(R Z7755 u98 98),Z2252,Z2252⟩,Z3540,(R (R Z5078 u36 36) u86 86)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R (R Z6494 u94 94) u98 98),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u49 Z2610 49),Z3873,(R (R Z5215 u84 84) u106 106)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6878 u68 68) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2952 113),Z4857,(R Z5351 u86 86)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z5679,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z2025 u104 104),(R Z7392 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 (R u48 Z3270 48) 63),(R Z5009 u76 76)⟩,⟨⟨(R u79 Z746 79),(R (R Z5984 u68 68) u92 92),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2338,Z3618,(R Z5128 u36 36)⟩,⟨⟨(R u88 Z1217 88),(R Z6664 u116 116),(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u113 Z2732 113),(R Z4739 u76 76),(R (R Z5258 u36 36) u84 84)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6974 u70 70) u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3061 127),(R Z4883 u106 106),(R Z5372 u86 86)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R Z5733 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7638 u92 92) u94 94),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3324,(R (R Z5029 u76 76) u106 106)⟩,⟨⟨(R u15 Z764 15),(R (R Z6128 u74 74) u94 94),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u48 Z2362 48),Z3719,(R Z5156 u36 36)⟩,⟨⟨Z1399,(R (R (R Z6737 u68 68) u74 74) u94 94),Z1399,Z1399⟩,Z2787,(R Z4761 u106 106),(R (R Z5276 u36 36) u84 84)⟩,⟨⟨(R (R Z1815 u67 67) u97 97),(R Z7011 u70 70),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u63 Z3127 63),(R Z4920 u76 76),(R Z5396 u86 86)⟩⟩,⟨⟨⟨(R u15 Z622 15),(R Z5766 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2210 u47 47),(R (R Z7691 u94 94) u98 98),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3434,(R (R Z5057 u84 84) u86 86)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6280,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R u127 (R u79 Z2446 79) 127),Z3799,Z5192⟩,⟨⟨(R (R Z1494 u89 89) u94 94),(R (R (R Z6818 u68 68) u92 92) u94 94),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R u127 Z2850 127),(R Z4790 u86 86),(R Z5305 u84 84)⟩,⟨⟨(R Z1918 u97 97),(R (R Z7113 u74 74) u92 92),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R Z3199 u58 58),(R (R Z4941 u76 76) u86 86),(R Z5474 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z5492 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u40 Z1925 40),(R (R Z7119 u74 74) u94 94),(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u122 Z3209 122),(R (R Z4946 u76 76) u86 86)⟩,⟨⟨Z671,(R (R Z5772 u36 36) u106 106),Z671,Z671⟩,⟨Z2218,(R (R Z7702 u94 94) u116 116),Z2218,Z2218⟩,Z3458,(R (R Z5063 u36 36) u84 84)⟩,⟨⟨Z980,(R Z6428 u89 89),Z980,Z980⟩,(R u49 Z2524 49),Z3830,(R (R (R Z5198 u36 36) u84 84) u86 86)⟩,⟨⟨Z1503,(R (R Z6827 u68 68) u92 92),Z1503,Z1503⟩,(R u40 Z2871 40),(R Z4796 u86 86),(R (R Z5317 u36 36) u86 86)⟩⟩,⟨⟨⟨Z262,Z5652,Z262,Z262⟩,⟨Z1958,(R (R Z7332 u92 92) u94 94),Z1958,Z1958⟩,(R u127 Z3253 127),(R Z4991 u76 76)⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),Z5836,(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨Z2276,Z7835,Z2276,Z2276⟩,Z3572,(R Z5083 u86 86)⟩,⟨⟨(R (R Z1098 u18 18) u24 24),(R Z6552 u98 98),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,(R u113 Z2636 113),Z3879,(R (R Z5237 u36 36) u84 84)⟩,⟨⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6896 u70 70) u74 74),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u122 (R u90 Z3004 90) 122),(R Z4863 u36 36),(R Z5357 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R (R Z5710 u36 36) u106 106),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u40 Z2033 40),(R Z7432 u92 92),(R u40 Z2033 40),(R u40 Z2033 40)⟩,(R u127 Z3291 127),(R (R (R Z5014 u36 36) u76 76) u106 106)⟩,⟨⟨(R u79 Z751 79),(R Z6016 u68 68),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2347,Z3635,Z5139⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z6715 u68 68) u70 70),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u113 Z2745 113),(R (R Z4744 u76 76) u106 106),(R Z5263 u84 84)⟩,⟨⟨(R (R Z1736 u2 2) u36 36),(R (R (R Z6982 u70 70) u94 94) u98 98),(R (R Z1736 u2 2) u36 36),(R (R Z1736 u2 2) u36 36)⟩,Z3089,Z4902,(R (R Z5379 u36 36) u86 86)⟩⟩,⟨⟨⟨Z579,Z5751,Z579,Z579⟩,⟨Z2137,(R (R Z7647 u92 92) u98 98),Z2137,Z2137⟩,Z3355,(R (R Z5037 u76 76) u106 106)⟩,⟨⟨(R u79 Z787 79),(R Z6150 u74 74),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2368,Z3756,Z5162⟩,⟨⟨Z1404,(R (R Z6767 u68 68) u92 92),Z1404,Z1404⟩,(R (R Z2805 u86 86) u114 114),(R (R Z4774 u36 36) u84 84),(R Z5284 u84 84)⟩,⟨⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R Z7032 u70 70),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,(R u127 Z3153 127),(R (R Z4928 u76 76) u84 84),(R Z5405 u86 86)⟩⟩⟩,⟨⟨⟨⟨Z149,Z5600,Z149,Z149⟩,⟨Z1930,(R (R Z7131 u74 74) u98 98),Z1930,Z1930⟩,Z3217,(R (R Z4951 u76 76) u86 86)⟩,⟨⟨Z689,(R Z5789 u106 106),Z689,Z689⟩,⟨Z2241,(R Z7725 u94 94),Z2241,Z2241⟩,Z3498,(R Z5070 u84 84)⟩,⟨⟨Z1046,(R (R Z6454 u92 92) u98 98),Z1046,Z1046⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3858,(R (R Z5202 u84 84) u86 86)⟩,⟨⟨Z1510,(R (R (R Z6836 u68 68) u94 94) u116 116),Z1510,Z1510⟩,(R (R Z2906 u104 104) u116 116),Z4827,(R Z5340 u86 86)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5661,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z7341 u92 92),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,(R u127 Z3260 127),(R Z4999 u76 76)⟩,⟨⟨(R u15 Z732 15),(R Z5842 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R Z2293 u76 76) u112 112),Z3591,Z5090⟩,⟨⟨(R u88 Z1156 88),Z6580,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R Z2670 u36 36),(R Z4009 u36 36),(R Z5244 u84 84)⟩,⟨⟨(R Z1627 u24 24),(R Z6927 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u63 Z3037 63),Z4868,(R (R Z5363 u36 36) u86 86)⟩⟩,⟨⟨⟨Z460,(R Z5718 u106 106),Z460,Z460⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z7480 u116 116),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,(R u127 Z3297 127),(R (R Z5020 u36 36) u76 76)⟩,⟨⟨(R u79 Z757 79),(R Z6080 u70 70),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u48 Z2351 48),Z3644,Z5147⟩,⟨⟨Z1343,(R (R (R Z6721 u68 68) u70 70) u98 98),Z1343,Z1343⟩,Z2769,(R Z4749 u76 76),(R (R Z5268 u36 36) u84 84)⟩,⟨⟨(R Z1789 u36 36),(R (R (R Z6989 u70 70) u94 94) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z3095 u58 58),(R (R Z4911 u36 36) u76 76),(R (R Z5383 u86 86) u106 106)⟩⟩,⟨⟨⟨Z588,(R Z5756 u36 36),Z588,Z588⟩,⟨Z2143,(R Z7674 u92 92),Z2143,Z2143⟩,Z3380,(R Z5044 u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6234,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2394,Z3761,Z5169⟩,⟨⟨Z1414,(R Z6777 u68 68),Z1414,Z1414⟩,(R u127 Z2834 127),(R Z4781 u84 84),(R Z5291 u84 84)⟩,⟨⟨Z1873,(R (R Z7070 u74 74) u92 92),Z1873,Z1873⟩,(R u127 Z3164 127),(R (R Z4932 u76 76) u84 84),(R Z5415 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u36 36),Z5607,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u40 Z1936 40),(R Z7159 u74 74),(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R u63 Z3237 63),(R (R Z4981 u36 36) u76 76)⟩,⟨⟨Z694,(R Z5799 u106 106),Z694,Z694⟩,⟨Z2246,(R Z7743 u98 98),Z2246,Z2246⟩,Z3524,(R Z5075 u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6474 u92 92),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2594,Z3864,(R (R Z5207 u84 84) u86 86)⟩,⟨⟨Z1520,(R (R Z6846 u68 68) u98 98),Z1520,Z1520⟩,(R u122 (R u113 Z2940 113) 122),(R Z4842 u106 106),(R Z5346 u86 86)⟩⟩,⟨⟨⟨(R u15 Z317 15),(R Z5669 u36 36),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u40 Z1984 40),(R (R Z7350 u94 94) u116 116),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u63 (R u48 Z3267 48) 63),(R Z5004 u76 76)⟩,⟨⟨(R u79 Z743 79),(R Z5851 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2318 u47 47),Z3614,Z5116⟩,⟨⟨(R u88 Z1162 88),Z6616,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u49 Z2719 49),(R (R Z4735 u76 76) u86 86),(R (R Z5251 u84 84) u106 106)⟩,⟨⟨(R Z1631 u24 24),(R (R Z6943 u70 70) u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3051 127),Z4880,(R Z5367 u86 86)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u26 26),Z5730,(R (R Z484 u2 2) u26 26),(R (R Z484 u2 2) u26 26)⟩,⟨Z2089,(R (R (R Z7633 u92 92) u94 94) u98 98),Z2089,Z2089⟩,Z3320,(R Z5026 u76 76)⟩,⟨⟨(R u15 Z761 15),(R Z6106 u74 74),(R u15 Z761 15),(R u15 Z761 15)⟩,(R u48 Z2359 48),Z3665,(R Z5152 u36 36)⟩,⟨⟨(R (R Z1389 u89 89) u92 92),(R (R Z6729 u68 68) u70 70),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2778,(R Z4758 u36 36),(R (R Z5272 u36 36) u84 84)⟩,⟨⟨Z1808,(R (R Z6997 u70 70) u98 98),Z1808,Z1808⟩,(R u122 Z3109 122),(R Z4916 u76 76),(R (R Z5390 u86 86) u106 106)⟩⟩,⟨⟨⟨Z618,(R (R Z5761 u36 36) u106 106),Z618,Z618⟩,⟨Z2151,(R Z7683 u92 92),Z2151,Z2151⟩,Z3417,(R Z5054 u76 76)⟩,⟨⟨Z941,(R Z6256 u98 98),Z941,Z941⟩,(R Z2398 u112 112),Z3773,(R Z5177 u106 106)⟩,⟨⟨Z1470,(R (R Z6790 u68 68) u116 116),Z1470,Z1470⟩,(R u127 Z2846 127),(R Z4787 u86 86),(R (R Z5296 u84 84) u106 106)⟩,⟨⟨Z1900,(R (R (R Z7107 u74 74) u92 92) u94 94),Z1900,Z1900⟩,Z3177,(R (R Z4937 u76 76) u86 86),(R Z5457 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z206 1),(R Z5618 u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1941,(R Z7165 u74 74),Z1941,Z1941⟩,(R u127 Z3248 127),(R Z4985 u76 76)⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R Z5820 u106 106),(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u48 Z2254 48),(R (R Z7760 u98 98) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3542,(R Z5079 u86 86)⟩,⟨⟨Z1084,(R Z6514 u94 94),Z1084,Z1084⟩,(R u113 Z2632 113),Z3874,(R Z5219 u84 84)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R Z6879 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2955 113),Z4858,(R Z5352 u86 86)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z5690 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z2027 u104 104),(R Z7395 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3271 63),(R Z5010 u76 76)⟩,⟨⟨(R u79 Z747 79),(R (R Z5992 u68 68) u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2341,Z3619,Z5135⟩,⟨⟨(R u88 Z1218 88),(R Z6680 u116 116),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u113 Z2733 113),(R Z4740 u76 76),(R Z5259 u84 84)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6977 u70 70) u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3062 127),(R Z4884 u106 106),(R (R Z5373 u36 36) u86 86)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R Z5735 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z2131 u73 73) u97 97) u106 106),(R (R (R Z7640 u92 92) u94 94) u116 116),(R (R (R Z2131 u73 73) u97 97) u106 106),(R (R (R Z2131 u73 73) u97 97) u106 106)⟩,Z3327,(R Z5033 u76 76)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z6132 u74 74) u98 98),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,(R u48 Z2363 48),Z3722,Z5157⟩,⟨⟨Z1400,(R (R Z6743 u68 68) u74 74),Z1400,Z1400⟩,Z2793,Z4765,(R Z5277 u84 84)⟩,⟨⟨(R (R Z1817 u67 67) u97 97),(R Z7012 u70 70),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u63 Z3128 63),(R (R (R Z4921 u76 76) u84 84) u86 86),(R (R Z5397 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u15 Z634 15),(R Z5767 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2211 u47 47),(R (R Z7692 u94 94) u98 98),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3437,(R Z5058 u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z6286,(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,(R u127 (R u79 Z2447 79) 127),Z3800,(R (R Z5193 u84 84) u86 86)⟩,⟨⟨(R (R Z1495 u89 89) u94 94),(R (R (R Z6819 u68 68) u92 92) u98 98),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R u127 Z2852 127),(R Z4791 u86 86),(R Z5310 u84 84)⟩,⟨⟨(R (R Z1920 u69 69) u97 97),(R (R Z7114 u74 74) u92 92),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R Z3200 u58 58),(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z5481 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17715 ok17715)
