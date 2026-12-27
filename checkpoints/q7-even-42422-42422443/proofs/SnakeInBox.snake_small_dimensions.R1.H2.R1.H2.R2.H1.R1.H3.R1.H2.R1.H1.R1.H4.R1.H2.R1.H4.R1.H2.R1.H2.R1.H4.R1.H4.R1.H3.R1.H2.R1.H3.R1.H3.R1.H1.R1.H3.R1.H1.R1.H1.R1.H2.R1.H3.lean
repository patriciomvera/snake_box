import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s23275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864770297587728400) (lf 57349) (lf 57349)) (node (lf 11745452175) (lf 138551351017536) (lf 11745452175) (lf 11745452175)) (node (lf 1513271052548505616) (lf 1098993765584724050) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 136905775554777) (lf 1098986069003403332) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 81000834017453136398098436) (lf 1135009369000722456) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103916399583387) (lf 9298276025712291807322) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865689) (lf 1098993765584617480) (lf 66526426865689) (lf 66526426865689)) (lf 17249050873)) (node (node (lf 85771907383428) (lf 117653515960364) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681079912863791333380) (lf 122605478920212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 972858889278521364) (lf 1990887) (lf 1990887)) (lf 3506491)) (node (node (lf 121508719730829) (lf 12885426228) (lf 121508719730829) (lf 121508719730829)) (node (lf 120410282221707) (lf 107758515421240) (lf 120410282221707) (lf 120410282221707)) (node (lf 925807) (lf 972875381952938034) (lf 925807) (lf 925807)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 8043708236831480463376) (lf 1409392645) (lf 1409392645)) (node (lf 63225878437907) (lf 138551887888456) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089988771729391762) (lf 76969572139016) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16846250203)) (node (node (lf 5301723147) (lf 138546787287064) (lf 5301723147) (lf 5301723147)) (node (lf 68723570860077) (lf 122605478772744) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733439179) (lf 765688906225369100) (lf 121510733439179) (lf 121510733439179)) (lf 3326211)) (node (node (lf 48929945329673) (lf 105558753935404) (lf 48929945329673) (lf 48929945329673)) (node (lf 127007486189767) (lf 1004423673115541524) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986815079) (lf 882786897804951572) (lf 7986815079) (lf 7986815079)) (lf 3162439)) (node (node (lf 1319055) (lf 16912449588) (lf 1319055) (lf 1319055)) (node (lf 6241755211) (lf 882808887433527356) (lf 6241755211) (lf 6241755211)) (node (lf 16846315699) (lf 891820483057057848) (lf 16846315699) (lf 16846315699)) (lf 3449251))) (node (node (node (lf 13355901063) (lf 927827290380009496) (lf 13355901063) (lf 13355901063)) (node (lf 33538930286613) (lf 9298276018015710412876) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610181) (lf 103358119854088) (lf 64327403610181) (lf 64327403610181)) (lf 1153060609606975676)) (node (node (lf 9731956877) (lf 864776894657495068) (lf 9731956877) (lf 9731956877)) (node (lf 105565801365660) (lf 122610311200776) (lf 105565801365660) (lf 105565801365660)) (node (lf 51133398229021) (lf 846753702739410956) (lf 51133398229021) (lf 51133398229021)) (lf 3375389)) (node (node (lf 14698111123) (lf 14630469676) (lf 14698111123) (lf 14698111123)) (node (lf 4899528713) (lf 122609640030246) (lf 4899528713) (lf 4899528713)) (node (lf 876619) (lf 846774590507466790) (lf 876619) (lf 876619)) (lf 3162451)) (node (node (lf 2214797329) (lf 119858981978166) (lf 2214797329) (lf 2214797329)) (node (lf 120960038027460) (lf 1004423676336767044) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135043461982863588) (lf 118754235842616) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 548916))) (node (node (node (lf 10403029131) (lf 100059182432280) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136309) (lf 1117010363385823316) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 882808885621522440) (lf 119311441649815) (lf 119311441649815)) (lf 2056431)) (node (node (lf 14161436819) (lf 9298077833243826683932) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705568800) (lf 1004410478438940684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778331) (lf 81367618863124) (lf 778331) (lf 778331)) (lf 3457325)) (node (node (lf 85837127663781805736230924) (lf 117659421818926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13490503876) (lf 1004423674591936554) (lf 13490503876) (lf 13490503876)) (node (lf 13429788190295175299116) (lf 1098993765584617510) (lf 13429788190295175299116) (lf 13429788190295175299116)) (lf 3473755)) (node (node (lf 32438747504683) (lf 9150566947541339553850) (lf 32438747504683) (lf 32438747504683)) (node (lf 1071978770998050958) (lf 1099000917913403462) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 1098981670956892220) (lf 16577880247) (lf 16577880247)) (lf 79170474541072)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7084369458605781860368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 113263120072776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 63228026183699) (lf 118754235899992) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905708437720) (lf 9002984000946279481426) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 86321394720901) (lf 1135012667535654936) (lf 86321394720901) (lf 86321394720901)) (node (lf 9224227824150620029082) (lf 105013293342740) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691900403601361141784) (lf 134148204068872) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 17249018049)) (node (node (lf 10470203524) (lf 864791188308672556) (lf 10470203524) (lf 10470203524)) (node (lf 112713432342661) (lf 1004406080929234964) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 7231970434992514236436) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 8117414157133615939724) (lf 13422362676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8634058124478226456770) (lf 115461539381304) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 7305793456577180106802) (lf 1990771) (lf 1990771)) (lf 3244397))) (node (node (node (lf 1155205) (lf 8043744265628499492880) (lf 1155205) (lf 1155205)) (node (lf 92487031319405306755432466) (lf 9298086866831360507980) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48933972369477) (lf 990868890009567240) (lf 48933972369477) (lf 48933972369477)) (lf 8389615733)) (node (node (lf 13892722831) (lf 16107044888) (lf 13892722831) (lf 13892722831)) (node (lf 68723839311925) (lf 122607492284424) (lf 68723839311925) (lf 68723839311925)) (node (lf 138003407855819) (lf 6936777489418304241676) (lf 138003407855819) (lf 138003407855819)) (lf 3293449)) (node (node (lf 84628054252200188107210772) (lf 1135012667535654956) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 127008023109831) (lf 1098959680724262932) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 8117477200926966628372) (lf 16040911047) (lf 16040911047)) (lf 3293511)) (node (node (lf 1269903) (lf 105565330604086) (lf 1269903) (lf 1269903)) (node (lf 5167947789) (lf 122608163815484) (lf 5167947789) (lf 5167947789)) (node (lf 68727597867123) (lf 990899676335603768) (lf 68727597867123) (lf 68727597867123)) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 1134992876326060056) (lf 40133852274697) (lf 40133852274697)) (node (lf 11363716799950966136882) (lf 1080977167783460942) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51132995510293) (lf 972870983906312200) (lf 51132995510293) (lf 51132995510293)) (lf 1056887)) (node (node (lf 1543675923) (lf 1134992876326256668) (lf 1543675923) (lf 1543675923)) (node (lf 532543) (lf 134153237331976) (lf 532543) (lf 532543)) (node (lf 68725718556701) (lf 7969876222341210996748) (lf 68725718556701) (lf 68725718556701)) (lf 3490077)) (node (node (lf 8043618171440365453450) (lf 1135039055815114796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047028805) (lf 134153237332006) (lf 7047028805) (lf 7047028805)) (node (lf 16040943787) (lf 111055640920102) (lf 16040943787) (lf 16040943787)) (lf 3424597)) (node (node (lf 12953329821) (lf 9298276005921082507318) (lf 12953329821) (lf 12953329821)) (node (lf 990904631520952460) (lf 1098986074036666436) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 138554908754148) (lf 7453367414664683094076) (lf 138554908754148) (lf 138554908754148)) (lf 113255335444515))) (node (node (node (lf 13624270987) (lf 113254932578328) (lf 13624270987) (lf 13624270987)) (node (lf 35737953542169) (lf 16643981396) (lf 35737953542169) (lf 35737953542169)) (node (lf 8191327264458147414166) (lf 1098981670956531720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023647)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (node (lf 565315) (lf 945832893937762316) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 1098959680723795988) (lf 1827031) (lf 1827031)) (lf 3457327)) (node (node (lf 103914386186381) (lf 864791188308672564) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663051) (lf 1004406082942500914) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 909820588183715882) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3244381)) (node (node (lf 128655344124075) (lf 112163071557696) (lf 128655344124075) (lf 128655344124075)) (node (lf 5302231057) (lf 990902975072010314) (lf 5302231057) (lf 5302231057)) (node (lf 9150697582724241866934) (lf 9002902928456405270596) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116971880478343184)))) (node (node (node (node (lf 1138823) (lf 8855301925681393827856) (lf 1138823) (lf 1138823)) (node (lf 12953444497) (lf 1080973869248577608) (lf 12953444497) (lf 12953444497)) (node (lf 102158438020455122562727954) (lf 120953259155548) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 9003002018643323879512) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 112155823800344) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35738222026805) (lf 118760074371160) (lf 35738222026805) (lf 35738222026805)) (node (lf 16644776150) (lf 6936642381429482881036) (lf 16644776150) (lf 16644776150)) (lf 3187075)) (node (node (lf 5838921751) (lf 864793387331960876) (lf 5838921751) (lf 5838921751)) (node (lf 1026930679425286276) (lf 891794096455729172) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 958565) (lf 8117414150532183326740) (lf 958565) (lf 958565)) (lf 3522881)) (node (node (lf 778273) (lf 1135019264605519924) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 122610311200824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 1098976173398753330) (lf 7718199347) (lf 7718199347)) (lf 3285391))) (node (node (node (lf 1613957) (lf 8855419019271705673744) (lf 1613957) (lf 1613957)) (node (lf 133053122240658) (lf 1117004865827668044) (lf 133053122240658) (lf 133053122240658)) (node (lf 64327672045651) (lf 846758097832804360) (lf 64327672045651) (lf 64327672045651)) (lf 8389369917)) (node (node (lf 13892706439) (lf 85765396987932) (lf 13892706439) (lf 13892706439)) (node (lf 33538661785629) (lf 107764957872136) (lf 33538661785629) (lf 33538661785629)) (node (lf 9224371956933029675162) (lf 909804095509299212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453)) (node (node (lf 3959660571) (lf 1117004865827602476) (lf 3959660571) (lf 3959660571)) (node (lf 8486430125394151096454) (lf 122607492284454) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 9002956945263654748180) (lf 66528037642313) (lf 66528037642313)) (lf 3244363)) (node (node (lf 1564823) (lf 112162400469046) (lf 1564823) (lf 1564823)) (node (lf 6241755205) (lf 909834889686761540) (lf 6241755205) (lf 6241755205)) (node (lf 66528305913909) (lf 972888576092618808) (lf 66528305913909) (lf 66528305913909)) (lf 3359103))) (node (node (node (lf 9740205143287027277830) (lf 112155286667288) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 93696104730989123407855638) (lf 119860592590926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 891810587452260360) (lf 48934106587207) (lf 48934106587207)) (lf 974943)) (node (node (lf 10134659219) (lf 7527136358968959959068) (lf 10134659219) (lf 10134659219)) (node (lf 1581247) (lf 1004384090159480844) (lf 1581247) (lf 1581247)) (node (lf 121510733389981) (lf 7969903243938975268876) (lf 121510733389981) (lf 121510733389981)) (lf 3473695)) (node (node (lf 51129237020685) (lf 7084369475098456277038) (lf 51129237020685) (lf 51129237020685)) (node (lf 57729259970569) (lf 1004406082405629994) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389533773) (lf 6979780646) (lf 8389533773) (lf 8389533773)) (lf 3539287)) (node (node (lf 352291) (lf 9150449853951027707962) (lf 352291) (lf 352291)) (node (lf 7449731147) (lf 945864779774967878) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 882808888037507132) (lf 8121147447) (lf 8121147447)) (lf 14362894422))) (node (node (node (lf 1155085) (lf 136347495333912) (lf 1155085) (lf 1155085)) (node (lf 1531963) (lf 119861129461846) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 990899676335603720) (lf 1777753) (lf 1777753)) (lf 9445859000902036996286)) (node (node (lf 46730922074117) (lf 819750793317302316) (lf 46730922074117) (lf 46730922074117)) (node (lf 1614019) (lf 990868890211549196) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 765693307493105684) (lf 876647) (lf 876647)) (lf 3375413)) (node (node (lf 103914654638229) (lf 12214255668) (lf 103914654638229) (lf 103914654638229)) (node (lf 99739700883462732043010058) (lf 972875382422962226) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 7969840210036866383914) (lf 16040943823) (lf 16040943823)) (lf 3162467)) (node (node (lf 4094009387) (lf 12885590080) (lf 4094009387) (lf 4094009387)) (node (lf 7583932489) (lf 1098989367538212938) (lf 7583932489) (lf 7583932489)) (node (lf 66528305946681) (lf 8117513256112264724548) (lf 66528305946681) (lf 66528305946681)) (lf 702640712344371216)))) (node (node (node (node (lf 1089541) (lf 7600977371862391160848) (lf 1089541) (lf 1089541)) (node (lf 131954281660560) (lf 117661166649416) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605092909203) (lf 134153237332072) (lf 133605092909203) (lf 133605092909203)) (lf 16980599003)) (node (node (lf 918820095354028164) (lf 13825064984) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33539064504365) (lf 105012755791880) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398278219) (lf 666609717644263436) (lf 51133398278219) (lf 51133398278219)) (lf 3260675)) (node (node (lf 14429642887) (lf 12482723884) (lf 14429642887) (lf 14429642887)) (node (lf 98530627489893313900199942) (lf 945837291984273428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 7453367392674450538516) (lf 2007269) (lf 2007269)) (lf 3227973)) (node (node (lf 778263) (lf 14362001460) (lf 778263) (lf 778263)) (node (lf 5167996941) (lf 134153237332024) (lf 5167996941) (lf 5167996941)) (node (lf 16443662515) (lf 972880879511109688) (lf 16443662515) (lf 16443662515)) (lf 3309941))) (node (node (node (lf 4764803079) (lf 85764859985944) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864371) (lf 119860458373196) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158293) (lf 990873288056143880) (lf 64327135158293) (lf 64327135158293)) (lf 141304224719069)) (node (node (lf 1140973577) (lf 10469343260) (lf 1140973577) (lf 1140973577)) (node (lf 106115557187741) (lf 115455096930312) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398294605) (lf 76972793724940) (lf 51133398294605) (lf 51133398294605)) (lf 3277077)) (node (node (lf 10537361547) (lf 131948912214060) (lf 10537361547) (lf 10537361547)) (node (lf 4899528773) (lf 107758515421222) (lf 4899528773) (lf 4899528773)) (node (lf 13282196226605860044872) (lf 9003001981259928535060) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3244369)) (node (node (lf 8191210140627507527822) (lf 113261912113206) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 121509793849541) (lf 1004418178778546244) (lf 121509793849541) (lf 121509793849541)) (node (lf 112434528969722038816768052) (lf 990907372917112888) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3506559))) (node (node (node (lf 5033271307) (lf 136347495268376) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974220161174) (lf 136353267253326) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311441748167) (lf 107756703383560) (lf 119311441748167) (lf 119311441748167)) (lf 2105583)) (node (node (lf 12013723795) (lf 9298023790048298139676) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 122604942196748) (lf 1581121) (lf 1581121)) (node (lf 121510666272924) (lf 972854492306014220) (lf 121510666272924) (lf 121510666272924)) (lf 3260711)) (node (node (lf 85837127537679366701088780) (lf 105564793733166) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 57730333745161) (lf 1004411579963850794) (lf 57730333745161) (lf 57730333745161)) (node (lf 8389238829) (lf 103361072824358) (lf 8389238829) (lf 8389238829)) (lf 3277145)) (node (node (lf 10846928735012479320070) (lf 9298077849736501100602) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405532717199) (lf 990900776048754758) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130791) (lf 8117540273311982485564) (lf 16712130791) (lf 16712130791)) (lf 702640708586242064))) (node (node (node (lf 81000833945388945089052676) (lf 1080963973643681816) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 94905178124558541550600218) (lf 138552827412566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106505241) (lf 108858631045128) (lf 48934106505241) (lf 48934106505241)) (lf 8658067521)) (node (node (lf 83418980732527781374738436) (lf 105557411659820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1613893) (lf 122604942589964) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 7969795161945964691476) (lf 1925349) (lf 1925349)) (lf 3424567)) (node (node (lf 121508719763613) (lf 12482723892) (lf 121508719763613) (lf 121508719763613)) (node (lf 120410416455883) (lf 122607492726834) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040714415) (lf 882798992432857130) (lf 16040714415) (lf 16040714415)) (lf 3178857)) (node (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (node (lf 1513271052682756168) (lf 990907373118521426) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 113643749955258445950812216) (lf 972885278631592004) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9297861653864642740240))))) (node (node (node (node (node (lf 90117) (lf 79170474770448) (lf 90117) (lf 90117)) (node (lf 16040452267) (lf 9298239982621621616704) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1099000918718709842) (lf 1728595) (lf 1728595)) (node (lf 141303956283609) (lf 972886378143219782) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 86321394720907) (lf 918839882200645656) (lf 86321394720907) (lf 86321394720907)) (node (lf 138001260109995) (lf 136355548954736) (lf 138001260109995) (lf 138001260109995)) (node (lf 66526426767385) (lf 990910671452045320) (lf 66526426767385) (lf 66526426767385)) (lf 17249050865)) (node (node (lf 10470203538) (lf 119852807651372) (lf 10470203538) (lf 10470203538)) (node (lf 97926681115941660810297348) (lf 1004396185324437524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 990873288056438804) (lf 1990891) (lf 1990891)) (lf 3522875)) (node (node (lf 6936696433977169445004) (lf 1116998268757737524) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 129207314800843) (lf 122608700391480) (lf 129207314800843) (lf 129207314800843)) (node (lf 8657969257) (lf 97863514652722) (lf 8657969257) (lf 8657969257)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 113259361976336) (lf 4630618117) (lf 4630618117)) (node (lf 92484965266054652776169490) (lf 9150666034429723279432) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970752647314) (lf 846753699786227720) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16846250171)) (node (node (lf 5301723143) (lf 14362001432) (lf 5301723143) (lf 5301723143)) (node (lf 68723570860061) (lf 12818104328) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003542139091) (lf 7969759128750899150860) (lf 138003542139091) (lf 138003542139091)) (lf 3178761)) (node (node (lf 48932092846101) (lf 12885426220) (lf 48932092846101) (lf 48932092846101)) (node (lf 113812943986823) (lf 105013293416468) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 9002893894868871446548) (lf 7047274567) (lf 7047274567)) (lf 3211591)) (node (node (lf 1564833) (lf 102266795671606) (lf 1564833) (lf 1564833)) (node (lf 5167996941) (lf 972880879981101116) (lf 5167996941) (lf 5167996941)) (node (lf 16309182643) (lf 909834881834975288) (lf 16309182643) (lf 16309182643)) (lf 3506553))) (node (node (node (lf 108861718642823) (lf 10469212184) (lf 108861718642823) (lf 108861718642823)) (node (lf 64325524332597) (lf 963883575726997582) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972254741) (lf 93462246801416) (lf 48933972254741) (lf 48933972254741)) (lf 1153060609606779068)) (node (node (lf 10805715085) (lf 918820090991247388) (lf 10805715085) (lf 10805715085)) (node (lf 138551351550138) (lf 12818645000) (lf 138551351550138) (lf 138551351550138)) (node (lf 68725718605853) (lf 9002857861673805905932) (lf 68725718605853) (lf 68725718605853)) (lf 3391773)) (node (node (lf 12550627467) (lf 16107044908) (lf 12550627467) (lf 12550627467)) (node (lf 57730333745223) (lf 122610042732582) (lf 57730333745223) (lf 57730333745223)) (node (lf 876587) (lf 1098976173398310950) (lf 876587) (lf 876587)) (lf 3195219)) (node (node (lf 4362346521) (lf 131953610063926) (lf 4362346521) (lf 4362346521)) (node (lf 990904631520952460) (lf 107764958167108) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135043461982863588) (lf 1098997064119550008) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 837769590745808950))) (node (node (node (lf 11476770955) (lf 102258474123288) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558553) (lf 14630469716) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 972880879511109640) (lf 135804116164807) (lf 135804116164807)) (lf 2056415)) (node (node (lf 7748434236364146507923) (lf 113260167282716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559201) (lf 891789698409218060) (lf 12953559201) (lf 12953559201)) (node (lf 778327) (lf 846758097832951828) (lf 778327) (lf 778327)) (lf 3506477)) (node (node (lf 86322065875085) (lf 131953073193006) (lf 86322065875085) (lf 86322065875085)) (node (lf 118760746303684) (lf 122606955855914) (lf 118760746303684) (lf 118760746303684)) (node (lf 13429788193593710182444) (lf 6936777505910978658346) (lf 13429788193593710182444) (lf 13429788193593710182444)) (lf 3490139)) (node (node (lf 90068884532266470469812234) (lf 131953878499386) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071978770998018190) (lf 945866978798223434) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781975) (lf 7969885260326791331908) (lf 16577781975) (lf 16577781975)) (lf 981863889643962384)))) (node (node (node (node (lf 1106053) (lf 100065222246416) (lf 1106053) (lf 1106053)) (node (lf 1581231) (lf 8855365006862502707272) (lf 1581231) (lf 1581231)) (node (lf 102158438020456222141603906) (lf 122610042863704) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140754200477912) (lf 990907373722501202) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 112709673787525) (lf 109956800512024) (lf 112709673787525) (lf 112709673787525)) (node (lf 9224227824150619963546) (lf 105015306608690) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043081) (lf 666609713215078412) (lf 136903762043081) (lf 136903762043081)) (lf 17248952513)) (node (node (lf 1237015) (lf 12214255660) (lf 1237015) (lf 1237015)) (node (lf 1026932878649893058) (lf 882810540257738772) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 860261) (lf 7305757411287486660628) (lf 860261) (lf 860261)) (lf 3440961)) (node (node (lf 8117414155484147122316) (lf 1135017065582231604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8043708269824413548682) (lf 122609640030264) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 882803390479368242) (lf 7852679251) (lf 7852679251)) (lf 3309933))) (node (node (node (lf 13221601413) (lf 117657408552976) (lf 13221601413) (lf 13221601413)) (node (lf 102816619585683) (lf 981896874993287244) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610195) (lf 76972793364488) (lf 64327403610195) (lf 64327403610195)) (lf 8658067573)) (node (node (lf 11745222795) (lf 16643981336) (lf 11745222795) (lf 11745222795)) (node (lf 35738221912093) (lf 12818251784) (lf 35738221912093) (lf 35738221912093)) (node (lf 138003407855771) (lf 846753699786588172) (lf 138003407855771) (lf 138003407855771)) (lf 3326217)) (node (node (lf 84628054252200188107210760) (lf 13422362668) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 118211393151111) (lf 1099000914557960212) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 7969939277134040809492) (lf 16577781959) (lf 16577781959)) (lf 3342663)) (node (node (lf 1564827) (lf 9150449851752004452406) (lf 1564827) (lf 1564827)) (node (lf 761933) (lf 1098981670956818492) (lf 761933) (lf 761933)) (node (lf 66528306159701) (lf 107759119401016) (lf 66528306159701) (lf 66528306159701)) (lf 3375485))) (node (node (node (lf 9739988966106397196292) (lf 3490021400) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 93091568025198314593337364) (lf 8043744299713359953998) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045589) (lf 93465468026888) (lf 64327672045589) (lf 64327672045589)) (lf 1056863)) (node (node (lf 3422724115) (lf 7084369465202851627036) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 134148203995144) (lf 516155) (lf 516155)) (node (lf 12839492372788973043788) (lf 8117450174931155845132) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3522845)) (node (node (lf 1286173) (lf 1135043453861691436) (lf 1286173) (lf 1286173)) (node (lf 4899512329) (lf 134148203995174) (lf 4899512329) (lf 4899512329)) (node (lf 16846250187) (lf 115454224302118) (lf 16846250187) (lf 16846250187)) (lf 3408215)) (node (node (lf 12953329809) (lf 7527136375461634375738) (lf 12953329809) (lf 12953329809)) (node (lf 120960037978252) (lf 1098986069003329604) (lf 120960037978252) (lf 120960037978252)) (node (lf 138555110105316) (lf 7748515319844572790844) (lf 138555110105316) (lf 138555110105316)) (lf 13826023502))) (node (node (node (lf 11476885643) (lf 5637570584) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023605) (lf 16912449620) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061571222) (lf 891820483057057800) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023615)) (node (node (lf 46731190509587) (lf 119857237147676) (lf 46731190509587) (lf 46731190509587)) (node (lf 581699) (lf 1004418175020449804) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 6567806583544469602324) (lf 1827023) (lf 1827023)) (lf 3506479)) (node (node (lf 121506572230797) (lf 100061195714612) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 882810542271004722) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 972870983906426922) (lf 16175194347) (lf 16175194347)) (lf 3277149)) (node (node (lf 128654538793098) (lf 9150503900445091135552) (lf 128654538793098) (lf 128654538793098)) (node (lf 7583948873) (lf 111057654505546) (lf 7583948873) (lf 7583948873)) (node (lf 2039929) (lf 7969903274725300846660) (lf 2039929) (lf 2039929)) (lf 1134986279256260624)))) (node (node (node (node (lf 1204359) (lf 9150449830861283524624) (lf 1204359) (lf 1204359)) (node (lf 1581201) (lf 1117002666804412488) (lf 1581201) (lf 1581201)) (node (lf 102158438020456222074355730) (lf 122610311299164) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 1098999263142936668) (lf 8255135803) (lf 8255135803))) (node (node (lf 7526974222789667537028) (lf 981896874993221656) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35738222026797) (lf 14966128703) (lf 35738222026797) (lf 35738222026797)) (node (lf 136354006221000) (lf 7231790286609372577804) (lf 136354006221000) (lf 136354006221000)) (lf 3219847)) (node (node (lf 12282159251) (lf 900822184887795756) (lf 12282159251) (lf 12282159251)) (node (lf 1026932878448541828) (lf 1004411578487455764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827461) (lf 846758100785922068) (lf 827461) (lf 827461)) (lf 3547567)) (node (node (lf 221207) (lf 13825065012) (lf 221207) (lf 221207)) (node (lf 1679437) (lf 12818645048) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 882808885621522488) (lf 16577896691) (lf 16577896691)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 131951059927056) (lf 1006706695) (lf 1006706695)) (node (lf 133053390676114) (lf 1135019264605585484) (lf 133053390676114) (lf 133053390676114)) (node (lf 51132995624981) (lf 882786895388639240) (lf 51132995624981) (lf 51132995624981)) (lf 114852675792889672658288700)) (node (node (lf 13892968591) (lf 864776894657429532) (lf 13892968591) (lf 13892968591)) (node (lf 68723570810925) (lf 107758515421192) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029609626) (lf 945832893065134092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221)) (node (node (lf 6107144219) (lf 1135019264605519916) (lf 6107144219) (lf 6107144219)) (node (lf 8486466154191170060422) (lf 12818251814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820872) (lf 8117540251321749930004) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293515)) (node (node (lf 1826967) (lf 8855355989767643299894) (lf 1826967) (lf 1826967)) (node (lf 51132458639373) (lf 909834883244310596) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329300565) (lf 990902974870536248) (lf 68727329300565) (lf 68727329300565)) (lf 3383707))) (node (node (node (lf 9740205143287027277828) (lf 5637505048) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 93696104730989123407757334) (lf 8855419053356566134862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 97863514603528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 115457138689183988937637950)) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (node (lf 1564859) (lf 122604942049292) (lf 1564859) (lf 1564859)) (node (lf 139103053766813) (lf 8117477196528920117260) (lf 139103053766813) (lf 139103053766813)) (lf 3490079)) (node (node (lf 51131384569877) (lf 100067235512366) (lf 51131384569877) (lf 51131384569877)) (node (lf 7047159881) (lf 882810541734133802) (lf 7047159881) (lf 7047159881)) (node (lf 8389533741) (lf 134148203675686) (lf 8389533741) (lf 8389533741)) (lf 3178841)) (node (node (lf 417827) (lf 900822185693216826) (lf 417827) (lf 417827)) (node (lf 5302214671) (lf 1004418178912763974) (lf 5302214671) (lf 5302214671)) (node (lf 7986798679) (lf 9002893916859104002108) (lf 7986798679) (lf 7986798679)) (lf 14631329882))) (node (node (node (lf 24740957921293) (lf 864791188308672536) (lf 24740957921293) (lf 24740957921293)) (node (lf 33539064487979) (lf 8855419057754612645974) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426882133) (lf 107759119400968) (lf 66526426882133) (lf 66526426882133)) (lf 2105473)) (node (node (lf 46732801155093) (lf 11677319212) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630403) (lf 1004423672578670604) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 801722101290909716) (lf 942187) (lf 942187)) (lf 3391797)) (node (node (lf 121506840682645) (lf 1080963973643681844) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291179273090748661770) (lf 1004423675128807474) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 846770195413827626) (lf 16040943791) (lf 16040943791)) (lf 3195235)) (node (node (lf 3020251149) (lf 1116998268757901376) (lf 3020251149) (lf 3020251149)) (node (lf 5167980561) (lf 1099000918181838922) (lf 5167980561) (lf 5167980561)) (node (lf 66527500640313) (lf 945863680867319876) (lf 66527500640313) (lf 66527500640313)) (lf 7895909104260166680592)))) (node (node (node (node (lf 872488965) (lf 112159850332176) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 119860189937736) (lf 1466419) (lf 1466419)) (node (lf 133605361344659) (lf 134148204068959) (lf 133605361344659) (lf 133605361344659)) (lf 16980598971)) (node (node (lf 918820095555379332) (lf 688152) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33539064504349) (lf 76972189384712) (lf 33539064504349) (lf 33539064504349)) (node (lf 104575551798932480008470554) (lf 9002677717688710758412) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3285391)) (node (node (lf 14429905047) (lf 1116994970222805036) (lf 14429905047) (lf 14429905047)) (node (lf 98531217785703672605851654) (lf 1004418175557320724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876165) (lf 7748515297854340235284) (lf 1876165) (lf 1876165)) (lf 3260741)) (node (node (lf 86441664369572614215221262) (lf 14630469684) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 51132458688581) (lf 134148203995192) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880275) (lf 990895278289027128) (lf 16577880275) (lf 16577880275)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 85765396856856) (lf 2617368583) (lf 2617368583)) (node (lf 33538661834773) (lf 131955086458956) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133264076869) (lf 81370839941128) (lf 51133264076869) (lf 51133264076869)) (lf 141304224719037)) (node (node (lf 1140957193) (lf 1116978477548273692) (lf 1140957193) (lf 1140957193)) (node (lf 139101174472891) (lf 122609640030216) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605909) (lf 1098955282677432332) (lf 68725718605909) (lf 68725718605909)) (lf 3326229)) (node (node (lf 12550643867) (lf 136347495596076) (lf 12550643867) (lf 12550643867)) (node (lf 57729259987013) (lf 122608700391462) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860028488) (lf 1098959680724336660) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3260753)) (node (node (lf 2214830105) (lf 12214501430) (lf 2214830105) (lf 2214830105)) (node (lf 112713566560397) (lf 972885278027612228) (lf 112713566560397) (lf 112713566560397)) (node (lf 112434676543674628493180980) (lf 115455700910136) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3539327))) (node (node (node (lf 2885804043) (lf 819750793317302296) (lf 2885804043) (lf 2885804043)) (node (lf 135252682399894) (lf 138552290541646) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804250415315) (lf 118753161838600) (lf 135804250415315) (lf 135804250415315)) (lf 2105567)) (node (node (lf 14161207443) (lf 109961632350236) (lf 14161207443) (lf 14161207443)) (node (lf 11806208975238779568160) (lf 1004406080392364044) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 138553297944732) (lf 9002983962463372509196) (lf 138553297944732) (lf 138553297944732)) (lf 3309863)) (node (node (lf 85837127663781805736280084) (lf 109962840309806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 119310502125765) (lf 1004418177033715754) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788193594113032268) (lf 1098981670956531750) (lf 13429788193594113032268) (lf 13429788193594113032268)) (lf 3293529)) (node (node (lf 10847144907794593103878) (lf 12482936890) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532684431) (lf 108858631249990) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130775) (lf 972880880585080892) (lf 16712130775) (lf 16712130775)) (lf 79168327057424))) (node (node (node (lf 81000834017446539126980612) (lf 1116992771199516696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916399648939) (lf 131956025983066) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882073) (lf 1098987168514752520) (lf 66526426882073) (lf 66526426882073)) (lf 8658034801)) (node (node (lf 83418980840614172431630340) (lf 109955995041836) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 46734412161093) (lf 1098955282677751820) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 846758097833099284) (lf 1990885) (lf 1990885)) (lf 3359035)) (node (node (lf 103914386137229) (lf 1135009369000722484) (lf 103914386137229) (lf 103914386137229)) (node (lf 129206509478091) (lf 1099000916571226162) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 891806191687614506) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3211625)) (node (node (lf 61026049777679) (lf 9298140903429819285568) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513252360850833424) (lf 1004423677276291154) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 113643491687329514818043960) (lf 9002983993249698086980) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 9664036880))))) (node (node (node (node (node (lf 155655) (lf 9664102416) (lf 155655) (lf 155655)) (node (lf 16040452239) (lf 918844280784126024) (lf 16040452239) (lf 16040452239)) (node (lf 50033618231379) (lf 990910671653404760) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410315284696) (lf 1098987168515031110) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 112709673787531) (lf 12885426200) (lf 112709673787531) (lf 112709673787531)) (node (lf 7010609527555859234970) (lf 138554572243056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12691900403601495457864) (lf 118754235842568) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 17249050817)) (node (node (lf 10000416900) (lf 426028) (lf 10000416900) (lf 10000416900)) (node (lf 97926681115943859833552900) (lf 81370236256276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 81370840236052) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 1135012667535654964) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 120410416439435) (lf 108858027065400) (lf 120410416439435) (lf 120410416439435)) (node (lf 925801) (lf 1098976173398360114) (lf 925801) (lf 925801)) (lf 3178861))) (node (node (node (lf 4630683653) (lf 9664364560) (lf 4630683653) (lf 4630683653)) (node (lf 92487031319406406334308386) (lf 9298276015816687157320) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8929206034056095482002) (lf 882782497342062600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846119099)) (node (node (lf 9731956875) (lf 14630469656) (lf 9731956875) (lf 9731956875)) (node (lf 35738221977645) (lf 14965587976) (lf 35738221977645) (lf 35738221977645)) (node (lf 138003542139083) (lf 9002776796880513089548) (lf 138003542139083) (lf 138003542139083)) (lf 3211529)) (node (node (lf 48932092846089) (lf 1080969471201902636) (lf 48932092846089) (lf 48932092846089)) (node (lf 127008023060679) (lf 81370840555540) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 8117459186528457113620) (lf 7047274535) (lf 7047274535)) (lf 3227975)) (node (node (lf 1826977) (lf 9150422830154240180278) (lf 1826977) (lf 1826977)) (node (lf 6241755205) (lf 1004423675799896124) (lf 6241755205) (lf 6241755205)) (node (lf 9224480056519836713138) (lf 945863679390810168) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321))) (node (node (node (lf 13745036271623) (lf 1080949679992307736) (lf 13745036271623) (lf 13745036271623)) (node (lf 64325255864341) (lf 981897974504915022) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 882798990016725000) (lf 64327403610133) (lf 64327403610133)) (lf 1139548161054572732)) (node (node (lf 87970662170764) (lf 10469408796) (lf 87970662170764) (lf 87970662170764)) (node (lf 138551150198940) (lf 6980100104) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725718556749) (lf 7305793435686459179020) (lf 68725718556749) (lf 68725718556749)) (lf 3440925)) (node (node (lf 14698111115) (lf 16643981356) (lf 14698111115) (lf 14698111115)) (node (lf 57729259986953) (lf 122610311200806) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 103358120001574) (lf 7181262891) (lf 7181262891)) (lf 3227987)) (node (node (lf 4362346513) (lf 136351656640566) (lf 4362346513) (lf 4362346513)) (node (lf 112713499443340) (lf 107759119622212) (lf 112713499443340) (lf 112713499443340)) (node (lf 138555110105330) (lf 1098999263142838328) (lf 138555110105330) (lf 138555110105330)) (lf 13423370312))) (node (node (node (lf 13624254603) (lf 105557411659800) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023607) (lf 1135026961187029076) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116066455) (lf 990895278289027080) (lf 135804116066455) (lf 135804116066455)) (lf 2056383)) (node (node (lf 1220629) (lf 10469670940) (lf 1220629) (lf 1220629)) (node (lf 17248559293) (lf 1004411577950584844) (lf 17248559293) (lf 17248559293)) (node (lf 778319) (lf 882786895388786708) (lf 778319) (lf 778319)) (lf 3359023)) (node (node (lf 103914386186389) (lf 136351119769646) (lf 103914386186389) (lf 103914386186389)) (node (lf 14497161414) (lf 1099000916034355242) (lf 14497161414) (lf 14497161414)) (node (lf 7584210991) (lf 846770192461004842) (lf 7584210991) (lf 7584210991)) (lf 3539291)) (node (node (lf 129205167055019) (lf 138550948364346) (lf 129205167055019) (lf 129205167055019)) (node (lf 5302231113) (lf 1004418179181199434) (lf 5302231113) (lf 5302231113)) (node (lf 16577781943) (lf 8117459212916736180292) (lf 16577781943) (lf 16577781943)) (lf 9663873040)))) (node (node (node (node (lf 1138821) (lf 102264245534736) (lf 1138821) (lf 1138821)) (node (lf 1433745) (lf 963880277192114248) (lf 1433745) (lf 1433745)) (node (lf 102157552558725185994768402) (lf 1098997064119607384) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140754200461528) (lf 9003002015344788996178) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 112710479126669) (lf 13422362648) (lf 112710479126669) (lf 112710479126669)) (node (lf 9224227823600260169882) (lf 12818571320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354006221000) (lf 6567707499954620760076) (lf 136354006221000) (lf 136354006221000)) (lf 1157563659344281792)) (node (node (lf 3691192343) (lf 1080963973643681836) (lf 3691192343) (lf 3691192343)) (node (lf 918844288368394372) (lf 882786897200971796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852597349) (lf 7453331363877431509012) (lf 7852597349) (lf 7852597349)) (lf 3473729)) (node (node (lf 8117414157133615890572) (lf 112155823800372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8634004080183119200394) (lf 118760074313784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 9002893911361545863218) (lf 7852679219) (lf 7852679219)) (lf 3342701))) (node (node (node (lf 1220741) (lf 8855401004873196158992) (lf 1220741) (lf 1220741)) (node (lf 102266796662930) (lf 13690896460) (lf 102266796662930) (lf 102266796662930)) (node (lf 48933972369429) (lf 765693303332175880) (lf 48933972369429) (lf 48933972369429)) (lf 8389566557)) (node (node (lf 13892706443) (lf 16912449560) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311917) (lf 14965735432) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956933029675210) (lf 882782497342423052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178765)) (node (node (lf 1946378259) (lf 112155823800364) (lf 1946378259) (lf 1946378259)) (node (lf 8486466157489772093634) (lf 105014769303590) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 135255904018630) (lf 8117513229723985657876) (lf 135255904018630) (lf 135255904018630)) (lf 3162443)) (node (node (lf 1826971) (lf 900819986669961270) (lf 1826971) (lf 1826971)) (node (lf 6241755149) (lf 1099000917242314812) (lf 6241755149) (lf 6241755149)) (node (lf 68727597867093) (lf 1098986069003108408) (lf 68727597867093) (lf 68727597867093)) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 100059182366744) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 117661569302606) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 846774590507466760) (lf 64327135043605) (lf 64327135043605)) (lf 1007727)) (node (node (lf 5570207763) (lf 102265050841116) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 134155384815624) (lf 516151) (lf 516151)) (node (lf 105181121517887267174711324) (lf 882782499758440460) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3408159)) (node (node (lf 18143888187405) (lf 11677368366) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 134155384815654) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772246187) (lf 118753161838630) (lf 15772246187) (lf 15772246187)) (lf 3424599)) (node (node (lf 105563922071696) (lf 864793388674187322) (lf 105563922071696) (lf 105563922071696)) (node (lf 1695823) (lf 1099000917779185732) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 7969876248729490063420) (lf 8121147495) (lf 8121147495)) (lf 1080977167783411747))) (node (node (node (lf 13624369291) (lf 426008) (lf 13624369291) (lf 13624369291)) (node (lf 66524279119897) (lf 1135039055815114836) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061472918) (lf 945863679390810120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1958111)) (node (node (lf 29139004497941) (lf 131951865233436) (lf 29139004497941) (lf 29139004497941)) (node (lf 614467) (lf 972854491702034444) (lf 614467) (lf 614467)) (node (lf 843877) (lf 765693304271880212) (lf 843877) (lf 843877)) (lf 3162419)) (node (node (lf 121508719730843) (lf 963870381587218484) (lf 121508719730843) (lf 121508719730843)) (node (lf 58829979607051) (lf 882803389875388466) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194343) (lf 93465468141610) (lf 16175194343) (lf 16175194343)) (lf 3318163)) (node (node (lf 128655344099466) (lf 9298077853035035983936) (lf 128655344099466) (lf 128655344099466)) (node (lf 5302198289) (lf 122609103339594) (lf 5302198289) (lf 5302198289)) (node (lf 66528306077785) (lf 8117477227315245695044) (lf 66528306077785) (lf 66528306077785)) (lf 702640710196887568)))) (node (node (node (node (lf 1204363) (lf 9298023783451228373008) (lf 1204363) (lf 1204363)) (node (lf 1974465) (lf 1135017065582329928) (lf 1974465) (lf 1974465)) (node (lf 133605361377491) (lf 1098999263142862940) (lf 133605361377491) (lf 133605361377491)) (lf 16980599027)) (node (node (lf 918813498284261508) (lf 13690830872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35738222026781) (lf 12818645087) (lf 35738222026781) (lf 35738222026781)) (node (lf 16644776136) (lf 7969660049559096819724) (lf 16644776136) (lf 16644776136)) (lf 3227907)) (node (node (lf 14429642899) (lf 918836583665713196) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 909808494965243924) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 9002857866071852417044) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 778267) (lf 688180) (lf 778267) (lf 778267)) (node (lf 5167996997) (lf 6980100152) (lf 5167996997) (lf 5167996997)) (node (lf 16846332147) (lf 909830483788398648) (lf 16846332147) (lf 16846332147)) (lf 3178869))) (node (node (node (lf 1543577607) (lf 136349106503696) (lf 1543577607) (lf 1543577607)) (node (lf 33538930286643) (lf 8043744298613848326220) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158341) (lf 891794094777597960) (lf 64327135158341) (lf 64327135158341)) (lf 139105067245789)) (node (node (lf 7600842263877932630150) (lf 918820090991181852) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570810909) (lf 108858027065352) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956382669815962) (lf 972854491232010252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457297)) (node (node (lf 6107389979) (lf 13825065004) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489704943750) (lf 14965735462) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040712) (lf 9002983966861419020308) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178833)) (node (node (lf 1564815) (lf 9150503894947532996662) (lf 1564815) (lf 1564815)) (node (lf 5167947789) (lf 1004413780731969604) (lf 5167947789) (lf 5167947789)) (node (lf 68727329169461) (lf 1098989367538040888) (lf 68727329169461) (lf 68727329169461)) (lf 3408255))) (node (node (node (lf 1138699) (lf 360472) (lf 1138699) (lf 1138699)) (node (lf 104465887019158) (lf 9298140911126400680014) (lf 104465887019158) (lf 104465887019158)) (node (lf 103367511432038939215151126) (lf 1098976173398310920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105595)) (node (node (lf 12013707411) (lf 8855301932278463594524) (lf 12013707411) (lf 12013707411)) (node (lf 1564855) (lf 1004400582834143244) (lf 1564855) (lf 1564855)) (node (lf 139103053652125) (lf 8117513225325939146764) (lf 139103053652125) (lf 139103053652125)) (lf 3522847)) (node (node (lf 51131384569869) (lf 7084387489496965791790) (lf 51131384569869) (lf 51131384569869)) (node (lf 5973286921) (lf 882798991828877354) (lf 5973286921) (lf 5973286921)) (node (lf 7583932461) (lf 882808885621522470) (lf 7583932461) (lf 7583932461)) (lf 3211609)) (node (node (lf 1876101) (lf 109963645616186) (lf 1876101) (lf 1876101)) (node (lf 131405532717255) (lf 972886377539240006) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 891816087292264508) (lf 7986667575) (lf 7986667575)) (lf 16107044899))) (node (node (node (lf 42334217707533) (lf 918834384642424856) (lf 42334217707533) (lf 42334217707533)) (node (lf 94902964506261946789871642) (lf 131955757547606) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 48934106603545) (lf 1098986069003108360) (lf 48934106603545) (lf 48934106603545)) (lf 8658067577)) (node (node (lf 46732801187861) (lf 100059182432300) (lf 46732801187861) (lf 46732801187861)) (node (lf 1663171) (lf 105012756545548) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 6936777493816350752788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565)) (node (node (lf 103914654638221) (lf 1116992771199516724) (lf 103914654638221) (lf 103914654638221)) (node (lf 99740291233316286277107722) (lf 105015306682418) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 9002857878166480322602) (lf 16040911055) (lf 16040911055)) (lf 3228003)) (node (node (lf 4094009357) (lf 1135012667535818816) (lf 4094009357) (lf 4094009357)) (node (lf 7583932433) (lf 972892974609006674) (lf 7583932433) (lf 7583932433)) (node (lf 113643749955258445950943320) (lf 9002956971651933814852) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 8043483056850111528976)))) (node (node (node (node (lf 1409359877) (lf 927820693713305616) (lf 1409359877) (lf 1409359877)) (node (lf 32439284441139) (lf 131954818023496) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970954113218) (lf 134155384815720) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846315739)) (node (node (lf 3154255887) (lf 131948912214040) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860085) (lf 122604941836296) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357961242) (lf 76969572352012) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293443)) (node (node (lf 963870385950048390) (lf 1135009369000722476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821732469624815622) (lf 972858889748545556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 7969876226739257507860) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 1319067) (lf 16107044916) (lf 1319067) (lf 1319067)) (node (lf 5167996997) (lf 134155384815672) (lf 5167996997) (lf 5167996997)) (node (lf 16577880243) (lf 103361072824376) (lf 16577880243) (lf 16577880243)) (lf 3375481))) (node (node (node (lf 4765048839) (lf 864776894657298456) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299827) (lf 136353133035596) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672078421) (lf 1098959680723648520) (lf 64327672078421) (lf 64327672078421)) (lf 139104664395965)) (node (node (lf 2214731785) (lf 1134992876326191132) (lf 2214731785) (lf 2214731785)) (node (lf 139100906021021) (lf 118753631862792) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398294557) (lf 7231970430594467725324) (lf 51133398294557) (lf 51133398294557)) (lf 3424537)) (node (node (lf 14698127515) (lf 138546787287084) (lf 14698127515) (lf 14698127515)) (node (lf 40136939708425) (lf 122608834625574) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 93462246801446) (lf 1925227) (lf 1925227)) (lf 3293521)) (node (node (lf 2214830097) (lf 1116992771199762486) (lf 2214830097) (lf 2214830097)) (node (lf 121509793849485) (lf 1004421477313478724) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104933028083) (lf 1098993765584617528) (lf 139104933028083) (lf 139104933028083)) (lf 100060054863916))) (node (node (node (lf 5033517067) (lf 837765192095219736) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558581) (lf 9298276019115222040654) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 6979780616) (lf 119311441748119) (lf 119311441748119)) (lf 2105535)) (node (node (lf 12013756563) (lf 918820091528314908) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268288241696) (lf 882810539720867852) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138553297830044) (lf 9003001976861882023948) (lf 138553297830044) (lf 138553297830044)) (lf 3162411)) (node (node (lf 85837127663781805736280076) (lf 112161863598126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118760746303684) (lf 972870984376451114) (lf 118760746303684) (lf 118760746303684)) (node (lf 13429734147099646853164) (lf 945863679390810150) (lf 13429734147099646853164) (lf 13429734147099646853164)) (lf 3391835)) (node (node (lf 10847144912192639614982) (lf 1135009369000935482) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978770998051014) (lf 122608834904134) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 9002983988851651575868) (lf 16712130743) (lf 16712130743)) (lf 819734300642705424))) (node (node (node (lf 81000834017453136398098442) (lf 864793387331960856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103916399648923) (lf 136354072559706) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 972892974139195400) (lf 66526426865737) (lf 66526426865737)) (lf 8658034753)) (node (node (lf 83418980840616371454885892) (lf 112155286732844) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97926681115943860034904130) (lf 1099000914021089292) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876163) (lf 882786895388934164) (lf 1876163) (lf 1876163)) (lf 3391803)) (node (node (lf 121506572181645) (lf 918839882200645684) (lf 121506572181645) (lf 121506572181645)) (node (lf 113813212455051) (lf 122608163455032) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974385) (lf 1098971775352242218) (lf 1974385) (lf 1974385)) (lf 3228009)) (node (node (lf 11142328850567594852366) (lf 131954281152576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716463577138528272) (lf 115455701016658) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 113643749955258445145505848) (lf 990899677141106756) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 95667175669776))))) (node (node (node (node (node (lf 155659) (lf 1134986279256490000) (lf 155659) (lf 155659)) (node (lf 131403384971407) (lf 112163608428616) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 1004423677678944344) (lf 63228026216531) (lf 63228026216531)) (node (lf 140754200477940) (lf 8117540285406610391122) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 112710479093899) (lf 1116998268757737496) (lf 112710479093899) (lf 112710479093899)) (node (lf 9224227824150620029098) (lf 138555109113976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691760790363645214744) (lf 1098999263142838280) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 17249018097)) (node (node (lf 85771907383428) (lf 138546787024940) (lf 85771907383428) (lf 85771907383428)) (node (lf 125907840344261) (lf 122605479067668) (lf 125907840344261) (lf 125907840344261)) (node (lf 1089999768121016514) (lf 1098959680723943444) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3375425)) (node (node (lf 8117414157133615939732) (lf 109956800512052) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129207314768011) (lf 122609103093816) (lf 129207314768011) (lf 129207314768011)) (node (lf 17181843694) (lf 9002857882564526833714) (lf 17181843694) (lf 17181843694)) (lf 3195245))) (node (node (node (lf 10000375941) (lf 1080943082922999824) (lf 10000375941) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 113263388508236) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076883) (lf 891789696731021320) (lf 51133264076883) (lf 51133264076883)) (lf 2072701)) (node (node (lf 9731956871) (lf 1135026961187029016) (lf 9731956871) (lf 9731956871)) (node (lf 35738221977629) (lf 105014769303560) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733373595) (lf 801717703244398604) (lf 121510733373595) (lf 121510733373595)) (lf 3227913)) (node (node (lf 84628054144109948558278664) (lf 1116998268757737516) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 118210990497927) (lf 122605479460884) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 891794097059708948) (lf 6912794663) (lf 6912794663)) (lf 3260743)) (node (node (lf 1269911) (lf 7527136373262611120182) (lf 1269911) (lf 1269911)) (node (lf 630853) (lf 103361073111100) (lf 630853) (lf 630853)) (node (lf 2007157) (lf 972885277557686328) (lf 2007157) (lf 2007157)) (lf 3187075))) (node (node (node (lf 13745036271621) (lf 1116978477548142616) (lf 13745036271621) (lf 13745036271621)) (node (lf 64325524299797) (lf 13825114190) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045637) (lf 891806189405683720) (lf 64327672045637) (lf 64327672045637)) (lf 1153060609204125884)) (node (node (lf 1204243) (lf 1080949679992504348) (lf 1204243) (lf 1204243)) (node (lf 138551351550108) (lf 14966128648) (lf 138551351550108) (lf 138551351550108)) (node (lf 51132995575837) (lf 7453367388276404027404) (lf 51132995575837) (lf 51132995575837)) (lf 3473693)) (node (node (lf 14698373275) (lf 16912449580) (lf 14698373275) (lf 14698373275)) (node (lf 5973286981) (lf 14966128678) (lf 5973286981) (lf 5973286981)) (node (lf 16040943819) (lf 107756703383590) (lf 16040943819) (lf 16040943819)) (lf 3277139)) (node (node (lf 10805813393) (lf 9150666024534118629430) (lf 10805813393) (lf 10805813393)) (node (lf 120960038027404) (lf 122608700686404) (lf 120960038027404) (lf 120960038027404)) (node (lf 136355885498596) (lf 134148204068920) (lf 136355885498596) (lf 136355885498596)) (lf 13691805772))) (node (node (node (lf 11476787339) (lf 112155286732824) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136281) (lf 16107044948) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061571270) (lf 103361072824328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023663)) (node (node (lf 29138736029715) (lf 1080949679992766492) (lf 29138736029715) (lf 29138736029715)) (node (lf 1153027620231151776) (lf 909804096918732812) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1827035) (lf 945837291111497748) (lf 1827035) (lf 1827035)) (lf 3408175)) (node (node (lf 121506572230805) (lf 138550143057966) (lf 121506572230805) (lf 121506572230805)) (node (lf 14497161412) (lf 122607492333618) (lf 14497161412) (lf 14497161412)) (node (lf 7449731119) (lf 882798990016839722) (lf 7449731119) (lf 7449731119)) (lf 3195229)) (node (node (lf 102266259726474) (lf 109964048269376) (lf 102266259726474) (lf 102266259726474)) (node (lf 7583948877) (lf 972888576562495562) (lf 7583948877) (lf 7583948877)) (node (lf 16577650871) (lf 891820485338775620) (lf 16577650871) (lf 16577650871)) (lf 1080943082922508304)))) (node (node (node (node (lf 1204357) (lf 105562780467216) (lf 1204357) (lf 1204357)) (node (lf 1974447) (lf 13422461000) (lf 1974447) (lf 1974447)) (node (lf 102158438002440724053245970) (lf 1099000919121363032) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 1098993765584797778) (lf 8389615707) (lf 8389615707))) (node (node (lf 112710479093893) (lf 1117002666804314136) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548349) (lf 107764958093380) (lf 1548349) (lf 1548349)) (node (lf 14564376776) (lf 666609714423037964) (lf 14564376776) (lf 14564376776)) (lf 3162371)) (node (node (lf 5838675991) (lf 1116992771199516716) (lf 5838675991) (lf 5838675991)) (node (lf 8412634141899923931268) (lf 1004410478975811604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 7969840197942238478356) (lf 7047258181) (lf 7047258181)) (lf 3506497)) (node (node (lf 270363) (lf 13690830900) (lf 270363) (lf 270363)) (node (lf 8634058123378647646346) (lf 122610042732600) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255332403) (lf 891810589734125618) (lf 8255332403) (lf 8255332403)) (lf 3211631))) (node (node (node (lf 13221666949) (lf 119856431841296) (lf 13221666949) (lf 13221666949)) (node (lf 133053390700723) (lf 1080976068271833164) (lf 133053390700723) (lf 133053390700723)) (node (lf 51132995625029) (lf 81367618715656) (lf 51132995625029) (lf 51132995625029)) (lf 8389566525)) (node (node (lf 11745222791) (lf 1117024657037197336) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311901) (lf 105015977410568) (lf 68723839311901) (lf 68723839311901)) (node (lf 8191345281055680184474) (lf 891789696731381772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3244301)) (node (node (lf 1946378251) (lf 13690830892) (lf 1946378251) (lf 1946378251)) (node (lf 7896134315035445444742) (lf 105015306240038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 945837292588253204) (lf 66528037642343) (lf 66528037642343)) (lf 3195211)) (node (node (lf 1237135) (lf 109963377180726) (lf 1237135) (lf 1237135)) (node (lf 630797) (lf 891820484734795844) (lf 630797) (lf 630797)) (node (lf 68727597867061) (lf 108858631045176) (lf 68727597867061) (lf 68727597867061)) (lf 3539325))) (node (node (node (lf 9740205143286557491204) (lf 105557411594264) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339772796967) (lf 8855401038958056620110) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974708232082422267924) (lf 882803388063301640) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1007711)) (node (node (lf 5570453523) (lf 9150422815860589019164) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 666609717040283660) (lf 516143) (lf 516143)) (node (lf 139103053766861) (lf 891789699013197836) (lf 139103053766861) (lf 139103053766861)) (lf 3440927)) (node (node (lf 33537050976269) (lf 6863008546213539004462) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166948361) (lf 122606955462698) (lf 48933166948361) (lf 48933166948361)) (node (lf 1126030764498567338) (lf 120952453529638) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490135)) (node (node (lf 319523) (lf 105565599039546) (lf 319523) (lf 319523)) (node (lf 5302214727) (lf 909835982755938374) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 8117450201319434911804) (lf 8121147479) (lf 8121147479)) (lf 1597524))) (node (node (node (lf 13624500363) (lf 131948911951896) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023577) (lf 1135043453861691476) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076798001593970114710) (lf 972885277557686280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958079)) (node (node (lf 46731190542357) (lf 138548935098396) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 1004421473555382284) (lf 680003) (lf 680003)) (node (lf 876645) (lf 7969759133148945661972) (lf 876645) (lf 876645)) (lf 3277107)) (node (node (lf 88521223348365) (lf 981884780365135924) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385855918146) (lf 1004410480989077554) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194319) (lf 1098971775351849002) (lf 16175194319) (lf 16175194319)) (lf 3514795)) (node (node (lf 1053944579064422538) (lf 113262583201856) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7583948817) (lf 1098989372571549770) (lf 7583948817) (lf 7583948817)) (node (lf 66528306077753) (lf 7969939303522319876164) (lf 66528306077753) (lf 66528306077753)) (lf 7084252365015470014480)))) (node (node (node (node (lf 873778601320824964) (lf 109960827043856) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1974417) (lf 8043744296414825070664) (lf 1974417) (lf 1974417)) (node (lf 120410953375891) (lf 1099000919389798492) (lf 120410953375891) (lf 120410953375891)) (lf 16980599019)) (node (node (lf 918820095555379338) (lf 1117004865827602456) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 68723839311931) (lf 134153237332063) (lf 68723839311931) (lf 68723839311931)) (node (lf 1794139) (lf 8117234002149041668108) (lf 1794139) (lf 1794139)) (lf 3252619)) (node (node (lf 12282159239) (lf 102260219002924) (lf 12282159239) (lf 12282159239)) (node (lf 98531217821735768226848834) (lf 1004413777510744084) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 7305793440084505690132) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 188431) (lf 131948912214068) (lf 188431) (lf 188431)) (node (lf 630859) (lf 14966128696) (lf 630859) (lf 630859)) (node (lf 16443662547) (lf 945859281344233528) (lf 16443662547) (lf 16443662547)) (lf 3277173))) (node (node (node (lf 2617319431) (lf 138548129792016) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579221) (lf 117661435084876) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 945837291111350280) (lf 46734814781461) (lf 46734814781461)) (lf 139105067245757)) (node (node (lf 1187857) (lf 85767544471580) (lf 1187857) (lf 1187857)) (node (lf 68723570745373) (lf 122609103093768) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810525) (lf 990868890009927692) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 10537361555) (lf 688172) (lf 10537361555) (lf 10537361555)) (node (lf 1646665) (lf 105015977410598) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 990873288862040084) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3211601)) (node (node (lf 1826959) (lf 9298077847537477845046) (lf 1826959) (lf 1826959)) (node (lf 6241755149) (lf 945863680263340100) (lf 6241755149) (lf 6241755149)) (node (lf 112434676557187077582389332) (lf 972892974139195448) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3441023))) (node (node (node (lf 2885787659) (lf 131948911886360) (lf 2885787659) (lf 2885787659)) (node (lf 135252682399922) (lf 131955220676686) (lf 135252682399922) (lf 135252682399922)) (node (lf 103367511432038939215052822) (lf 103358120001544) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105591)) (node (node (lf 14161191059) (lf 9150449837458353291292) (lf 14161191059) (lf 14161191059)) (node (lf 1564847) (lf 105012756152332) (lf 1564847) (lf 1564847)) (node (lf 138553297944780) (lf 8117540246923703418892) (lf 138553297944780) (lf 138553297944780)) (lf 3162407)) (node (node (lf 85835946946058649289785356) (lf 102266258800686) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7047028745) (lf 1004410480452206634) (lf 7047028745) (lf 7047028745)) (node (lf 8389435437) (lf 972880879511109670) (lf 8389435437) (lf 8389435437)) (lf 3227993)) (node (node (lf 1867908) (lf 112162668904506) (lf 1867908) (lf 1867908)) (node (lf 113813078204559) (lf 1004421477447696454) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 909830485801779260) (lf 16712130803) (lf 16712130803)) (lf 16107044931))) (node (node (node (lf 42334217805837) (lf 12214255640) (lf 42334217805837) (lf 42334217805837)) (node (lf 94905178124558541550665754) (lf 136353804124246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882121) (lf 972886377069330440) (lf 66526426882121) (lf 66526426882121)) (lf 8658067569)) (node (node (lf 83417800140907063963435012) (lf 102258474123308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1728707) (lf 76972794044428) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 7231925398996240449556) (lf 1892581) (lf 1892581)) (lf 3359031)) (node (node (lf 121506840682637) (lf 102260219002932) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291233317385788735498) (lf 97863514972210) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 7305793452179133595690) (lf 16040911023) (lf 16040911023)) (lf 3309923)) (node (node (lf 1351112876580225036) (lf 117660629778496) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 7583899665) (lf 1004421478253002834) (lf 7583899665) (lf 7583899665)) (node (lf 113643749955258445950943288) (lf 8117540277710028996676) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 85771570872336)))) (node (node (node (node (lf 4630585349) (lf 7896134284241535614992) (lf 4630585349) (lf 4630585349)) (node (lf 32439150206995) (lf 136352864600136) (lf 32439150206995) (lf 32439150206995)) (node (lf 981902380672499858) (lf 666609712007053320) (lf 981902380672499858) (lf 981902380672499858)) (lf 16846315707)) (node (node (lf 5301739535) (lf 136347495596056) (lf 5301739535) (lf 5301739535)) (node (lf 33539064438813) (lf 81370235961352) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608357357895706) (lf 846753699786440716) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3318163)) (node (node (lf 31337759285257) (lf 918839882200645676) (lf 31337759285257) (lf 31337759285257)) (node (lf 118211393167559) (lf 990873288258060308) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449944167) (lf 8117450179329202356244) (lf 7449944167) (lf 7449944167)) (lf 3342661)) (node (node (lf 1319063) (lf 16643981364) (lf 1319063) (lf 1319063)) (node (lf 42336231399437) (lf 882810542942093372) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315731) (lf 1098981670956531768) (lf 16846315731) (lf 16846315731)) (lf 3424633))) (node (node (node (lf 13355835527) (lf 918820090991050776) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412501) (lf 138552156323916) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076821) (lf 3758407688) (lf 51133264076821) (lf 51133264076821)) (lf 1153060609606975708)) (node (node (lf 10035172900632860393480) (lf 95667980976156) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 139101174472861) (lf 120952655151112) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718605901) (lf 7969840193544191967244) (lf 68725718605901) (lf 68725718605901)) (lf 3490073)) (node (node (lf 12550627475) (lf 14362001452) (lf 12550627475) (lf 12550627475)) (node (lf 7047028807) (lf 122609103093798) (lf 7047028807) (lf 7047028807)) (node (lf 909419) (lf 990885382684229670) (lf 909419) (lf 909419)) (lf 3342673)) (node (node (lf 4362346525) (lf 117659958689846) (lf 4362346525) (lf 4362346525)) (node (lf 121509793800333) (lf 990899676537126980) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028069) (lf 990910671452045368) (lf 139104933028069) (lf 139104933028069)) (lf 426019))) (node (node (node (lf 9597722763) (lf 11677319192) (lf 9597722763) (lf 9597722763)) (node (lf 31339772813337) (lf 14362001492) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 134148203675656) (lf 135804250415303) (lf 135804250415303)) (lf 2056439)) (node (node (lf 14161240211) (lf 112160655638556) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705601568) (lf 882782499154460684) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1826911) (lf 1098955282677825548) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 85837127663780156267462668) (lf 11677630510) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118760746303684) (lf 1004421475568648234) (lf 118760746303684) (lf 118760746303684)) (node (lf 13429788193594112835628) (lf 1098986069003108390) (lf 13429788193594112835628) (lf 13429788193594112835628)) (lf 3440987)) (node (node (lf 1400875) (lf 117660227125306) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 1098987168514957382) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880279) (lf 990895279094595644) (lf 16577880279) (lf 16577880279)) (lf 864770297587499024))) (node (node (node (lf 81000834017453136196747268) (lf 12482723864) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 138001394393267) (lf 138553095848026) (lf 138001394393267) (lf 138001394393267)) (node (lf 48933972287513) (lf 990907372917112840) (lf 48933972287513) (lf 48933972287513)) (lf 8657969217)) (node (node (lf 85771907383428) (lf 5637570604) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926090784102505085681668) (lf 105013292875796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 945837291111645204) (lf 1925351) (lf 1925351)) (lf 3440955)) (node (node (lf 121508719730837) (lf 105558753935412) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314784459) (lf 107764957872184) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211049) (lf 846774590507515954) (lf 7584211049) (lf 7584211049)) (lf 3260777)) (node (node (lf 11142328850567594819598) (lf 136352327729216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1513271052682723344) (lf 122609640210514) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 113643749955257345633878072) (lf 9003002007648207601732) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 819734300642934800))))))
set_option maxRecDepth 524288 in
private def p23275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbd42a685069237274449382951235396e0158e5a85130b4c144431387720c4a75ac03106253ace06b84229d6313a42484eaf89ce13a420e422783a6089a4e8c29f05562742641c2f701ae108263fc61b051131f663e8c7f085a320a63ec43f086631f234bc6830d2d3ab634282e69d570bdc2104ea98f021aa63b686a89d4f02740ff428b85a60a2a752c2d30c360a2a751c54d00de07b2733c51903ad380e28785369bc715dc2b9850685ff0ba417f41e383a2015c0f14cd399a637e41a28de29bdb07cc7334cd386a20cf47014983890628624b4c47b08f2287a439c87312d20e74665497586a2143c1814969874221ce66983b1198d21c61d483991bd92186439886110e225a4137897490e3098c133898290c321cc438886104ca219233bc6770c653a8616985950b320a3274ec0231d393a7e16985950b320a1a74ec5130609399e1da85130a860ba40e880570046078c73383048e3b1db438e45c38a32170a74dc02903ad3a6631e85c49d2f1c7c35dc7050d753a5663f8c87086a31c2749c0f502b53a4634286429d1b1594167809d03f93a2e33c82dc9d0f0ba41d3851306013a1602b8e8c9d071e2434086709ce30bcc27584e9066939be090844501f51bb63d386ec9cdb39b42a98555147d39b64978551128d39a605480c49cc303842124251859a09422d4c5a90e2d393600f83009b870bcc01f80b3066936fe032838a9b0304f409c838a942313a47188017026e06e2372c7b30dc928160d181b501891b0e3d686c28f13185c30a85068137151c2bd4097812e003404d477b80ca0e3236ec61909a6190a1f0c4eb01660f8236bc065071d1a96309813504ed188e16986230d2f15ac338469389ce0b4c31286708d23168c0708230831b164c28385d90b8d062e0c5819d0319183627a8e870ac103f611f844d019603f2304c527007a0c722d4c7a90d49015602a8dc08767009c0bd80fe849b16bc2d88a1480ab316c28d8da706a20ecc02a8db105da14241ce83010e321a5c3c485410b5209342ad45a98a1214646e18c5b076601546d8851b1b4e0d44176839d06021c5434887710e2e1a4c3bd8d4d039e149474285a90a6d13f630d867087fb183432b8608849b13f462d851b1b4e0d441d980551b620bb4284839d06021c5434887710dae14646e184fb07fa3534297803703ba3a14126858d1d0608c46c044fd839e35321fec50918b60ecc02a8db105da146c6d38351073a0c0438b86930ef639b429b43b3803e0eca02ac05505d20eca02ac0550767146c6d3405580aa316c28c8dc30a1213f427c835107661c5c38c86930d2e1dec3c483fd1b7e1b741c783930c5a1614396ce4d0ab51b761fe85191b861b7462d835105f236fc6e1862d06ce161450a8a110d06125e30c863e87fb14646e186dd00aa316c1a883b30e2e1a4c39b86a50e2a1a443a082f907fa125c250872d1b6e34042c58411000a031c7308367140a0ea465a802702fa024c05b804c9cc313446b5c02d020d0ff602a8c5b09fa13e41c7839107260ef41e68cb5017616141fe46dd889a111c21a8d011b7e36dc06b8e688767142427e84f906020c0c1c98447086a39c41c7405598b614646e18509002a019465a801b0a36369c174835100aa398418183b31cd236fa02ac7150d221dc436e851b1b4e0ba40328cb500de35ac0f981d100aa005428c8dc30a863a2c7378d809d1f18b41db85609d1b006c1d780bb00f53a2e27d81e31ce709c411943b387660e6c7394e6989fa13ec21a8e689d1313d4743c7850f4e1dc2742c2ed0a8213d2741c58b0b1a36dc0708d809d0315042ae4e7f850206e273ec3010ac239ee38c8e798f361e2273bc62f0b7539d62c285349ccf399c36e4e739b62019465a4e639cc6369a738cdbf094236da34dc69b0f2e16ea737c1d30a12163427a8e6d8a4a3532735c5e702360962734cdb70942108a733c7a70e2939962c2855c9cc70d246e04e6185d2397c6808015001a0bf41808447004636fc65a817d0201397e28a8025089a0c1272ec50509f6396e1df83129cb3179c08d846a8e5b125c2508db705de162c06684108d731e4435c46ad8e5a1e9c3564e5780560c3a72ac5fd1ca71afc3b787a29c9f0b3408685d104a617f43cec6f70f661e72084c6190961040e084800f0205158e03180908abf0bd472744ef8ac613bc2af4e519c9603fa727c54d00de0e32726c4f10a69392e06980d10371390629b86479c821b5a1f0c57907c10c36178830c8c8b191432a86469c9313ac1f04e478db61ca63b687289c8b1e9c3964e4385e20c4a390c6910e4139063d387789c730bc471c4e3f8f4e1b723a3c69b0e8d38f6349877a8ddf1a6c37747238d261c8a188c2f1062138ee39687a70f0938e628b83128e670354083469f8d3e1cca71bc7a70dad38d606b81068d6b1e4c35a4e33838e02240c24e31822a046400b49ab822e044c00b48878c3204f4258487b8df61ecc3d542df85920b7a2e5c0d5046117162e584fb0b8921ce43d888704da0984439488790f626ac12f888690f709ac12e826910f538be14c89cc9c5b0354715c599046138a61d183b51b45389e223842f1b79389632e865502760a22711c5851b3938861f58a269c3f0fcc1f288229c3b0fc41f38a089c2b00ac70a4e1b804e041a70cc429087634b270bc3b50762335a70ac3bb0625) (q (ReplayFast.packedGroup 6 0x228a4b4c969130629da64ac15302aa32527a1c11b08dd3d062e785f890e321c443940db81be036c0dc4e179c2e37da79fc83507d2296279ec2d3027606e2781c0b10ade3c0a79dc13b05153ce609e837f096504ae024812a9e1707ac2b88f0a9e6f2a0c41a83ef14b13cd62bc80b307c53c8e0888f229e6705c47254f31805e0412779c2bd1de531fe09d8c7e9e5f16642e34f198c263c62796c03703b93cae27d8e9a9e373c6c0ad4f2982260952352c21d0d493c9e06a822c9e3307847468f1904f13c960f08e8c9e4717541284f21870205142594f1f86f2195432c8f1d896627860d48e488f5f184430789e082bb1ebc0ae4f1b8d921c0278cc6fd0dcd1a8635e86a09e2f1ebc3194f15804e0242789c1a909653c4629b8f0f9c7a1c5a786c1c71cd13c2e2a68e489e1314ac1994ebd8c323af2783c32307bd1b0e361815c9e0b13e428185c69e070c8c1f14f01863e0d7277fc6610b0d056607781589dfb0b7c0ae8efb8d921c3a77cc5190b8d3bde0448a109dcf04c47734137826e04e400b4ee785463b9a095c10d02553bd62cb8c829de704ec7524ef18a2e171a3c6c6b30f193bbe2ef86708b3b167433845678ace07f2776c02d03ad3b4e1578ed29dd7077c7464ee982623b9e30882789dcb078413c4ee3827a3af2770c02b06193b7e4d5825a9dbb189425a4edb89f608c23d7c6cb0f5d3b6609a861304f13b5e11582549dab0c842834ed38cf20b7a768c13d09653b3e0d480c4893f04cc261860f093d3af61bc84b29d6f0de41f04ea786f2051c31284b29d3b0c7c1ef4e8f81de056a745c1bf1d0b19fc16f4e7d80ca026235fc6bf0e1d39be3a3871a9c9f1c743694e4d87960f141bc84da92eb043c094477783361dda3ddc56f07c51e6628a87988f7315bc2c347b7863e11b23dac6fb04ed1ece07085a304651ec60058013020d1eb61748e7c8f53138475b47a7803a39ba3d0c2671c9d1e6e2888e8e8f2f138475e4793876a3a7234bc01f12e9185e30b869686270bd4189476f859e3a9a3b6c2c91d151d8e1748e4c8e2707cc74240fd804a03f2111c1d304450b8616482e083fb0b3c0fe437785da0dda18bc2eb062d0c76175831c84a70b3412941dd839e07720edc1cf03b507660e781d883ff0b3c0ff437385da0dca114c1d3045108960e9822485bb0b2416e42db85920b6a180c2e906010bf617482fc860b0ba4182440f85de103a18cc2eb06310c6e175831a88170bbc205441385de104a206c2ef0819126e270849a893f138424f46cf8e261b3a388c7130e211c0e389870283371dbc0cd46c98ede1b22382c76f0ec51afe3b786be80131c1400446b38e0a1aca355c7050d551a763b6869c8eb71db43ad473d8eda1cf2358c76d0d611ba63c986e88dc31e4c37047498f421d2237ac7a10de91d363d0874c8ebb1eb43ae46fd8f5a1bf2379c7ad0de51dce3d987728df71ecc37d46f78f661bda3c8c7910f2d1dae3c8876a8eb31e443ac47698f361da239cc79b0e711cc63cd87308d5f1e6c35745698f5215a23aac7a90ea91cde3d487368dab1e9c36a468f8f4e1a3a3a0c7a70e81194e3dd86528f1f1ed432947778f72194a3bac7b70ca51dce3d886528ad31e3c2b444f58eea13d23b8c77309e91b563b884f48da71ddc27a419b8da6066a368c6d103351b3e36a819a8d431b3c0cd40098d42002234ec69d00111a6634c80088d2b1a54004468f8d1e0022766c02f1c8509d6165827484ef0b2c13b4279859609e224ec4e10939114e271845288ab138c22a445789c6115a710c3f11c410dc6176837086eb0bb41ba436f85da0dba208c2ef082138662218e188213139c0844ead85a23ab272dc2f11cb53ad61788eb498ff0b4c63f4eb385ee3aca6c0c2f51b0136fe17a8dbe9cc3168c73046d785ea1b5a72fc2e91cbd1a9616586a48ef70bd43bd460985d6182272ec02b1cb9395e1788e56910f134c443420985ae082270ac2f51c290c3e178830e895b139c256430b85e20c2a1c8c2f507210e2e17a838a87130bd41c443df89d60f7a1eec4eb07b90f8e27583e284af0b5412b425b85aa096a20ec2f708390a36169828c850f0b4c143428585a60a12212c2f70849107e17b841e86670bcc199446f89d211ba236c4e908d911ae274846a84ab0b5412a425985aa096219ac2f306690cc61798330865b0bcc196432f85e60cba1c6c2f507190e3e17a838e88470bdc211446789d2119a234c4e908d10b9e16882e6896b139c25a44b189ce12c2257c4e7095d12ce27384b29d5f0bdc7574e5989d23962735c2d51cd53b2e0178e389d9305fc08146bd8f421af2763cc9d03e634f2366c6cd03353b1601283028e9f1dbc3a746f98f421be23ccc5b906061c743cc4d5f819603ea673cce71abd3b0e1008d5d80ce07aa055c0af0156005a181c2e90605108617b842099cf3b0c673844d1ab93b0e21c843519c93b0621c8df09d7f113421c8df28d971c4c3654ebd826a184c202849c88e7120423988a29d7715b42b585068f3f1e843cf4c6598ca3aec0a98155183d3aee61c814f185131966188c2302a2319248dcd391bfe10dc70648cf8cae197c31f40fb85d2009407d8e97060510862d184209177246c46b88cf052622ea6b0c4e90bc60c942364d5f99d2358421b8d5e9d732cac60184371799108607084209d6f04cc202849a93a3) (ReplayFast.packedGroup 6 0x207c2028820807730747ee803b18160c1632d86691fa900ee01d8025164e008c57c8c1d0cb619a42388605172e17c44cf82432002127201dcc1d0a2a0c1438d87910076162c2c7840f0b7209145cb45bb9ff22d8a207c0a3183a00ec2c58515060a1c543a0858f019a3f9c207458f814613a42c785eb1d6225a4605458f964e307401d858b0a2a0c1438d87910b6e18b4609862f1d922ea224ec2391fc500ee7ff8c1d0a2a0c1438d87910e2a1bb438f80a3152613a426f84e717fe0bdc7308b791ff6163435d851505d208fc07e80cb0b7616e40dd81330b1e08a411384c3093a0a8c086875f0eca1be438186cf04a600ec7744fe78bd611ec7f34fdd889a10d47ee8b26a007198c32d84e7077e135c26c81810c8140060bd8ba88d371a6c38d4fff89ce298a7fec03103ad3fee7e88b268f3707cc3cd4ff989ce13ac7f2c06f0a9a0e427efc599046521a61dc8868912702ec3f847e38c7a136a35bc62709b503de008809081473f7c0db81a509ce03dc5ff80a315f2031456380bb0fc610143f040a381ee2ffc2738fe50146189c26d8893077e05f444d8bc7086e2c9a07bc8931fca3f4459380f715f20efc44d8fdb178d03de2738eaf0a0613ac274841f002a0e445f682ed0a02004c7388bdd1fa22c9c2cb8c1d08422de411f81d3018e3f94051862709b6052c010805901ee1adc3478039158d3f767e88bfe8147028c449cfe51fbe13a42738fdd112622442028bff1d5e10847e8859716f22c9c60e823f10cd3f7627384d709b2198c32d8841178e21a45f683a315f206044bd864090d3139c275838b0712003427c8e4290833f741ce8bec81473f94336865b09d63fe459388ad09aa161c44d8fdb178e0efc051884101ea21a2051c1b7034a22a41f780c50fc9028605080a30d1d3fe67ef84e71fa22ffc7fc88a7080a22827fccfe509aa040a7fbc5191d353fd613d82c29fe7198c32d863e9fe313a42738fce9fdf13a427384eb065a0cbc27f801107213fb67b5863e9fd703540824fe9801a0e427f3ceb118153f967f286630cb618fc6098fe709ce22927f3c8ad0976226a7f2cc131fca3f8628c8f6b1fc13f9642185191d362be40a88eed164d3f8e6b58b789fc306940d68e9b03093f7e27488a28eab1d5438b4fdd89ce13ac6df83b515f13f6e2268437183a3f4c5ff4fd98d5e1a9a7ebc47b13313f4627484e71fa135ae06a8d6a9fab181c7584fd38b2e3aba7e8c0d7083d3e8e2c680cb06061c5438f871b0dda1aec7d14fcf85ee39827e6c5eb1d613f2e1a88a9c9f9318940a3828a8b1f163c30882289f8f1a1c30544fd8d0613f27e2cf0f0a693b3e0ce8ece9f87199c2c34e899d1239927e0c5ed09093efe30c84ac9ccb0ebc7324fbd875e02ec0404fbb80b20e8c03d4fb9892a3ecc7dbc6870ce13ed609e84b49f6712542ed848e9f63149401b81da9f5f09ec119437380b215041b94fad8a460d1401c831a9eff148c1a28f7e83c7150c0f981e29f57186c3204fa98a4a3cb273ac3571ce90dce1d183729f4f0ed41804f438bce3d0a7d2c4a11d653e8e3c8822901fa0a8c2dd4efd837e3bf2208c0cf0b22104247cc29711f13e8638887a495470ef45514f9f8cfa17e43d2871105c100ee0e7805b007600227cec0d71ecd3e6e1c980989f330b4c16a8f97845a08bc7cac00f1f2713ec0eb4f918692047c07d4f8f9c6e076a45dc5ef11753e36007801501293e2e00880949f13003c00a80989eeb00dc1a58f74809700dc08f804a9cef10e42c58e768f37150c3cd4f8786920c027bfc0391efd3e162918585067e14d27c1c04d1d5214d27c0c5f30a6d3dfe1e7831a9efb3df400f801b15b93df6558802315313d76337865d1eb93dee2cb8eaa9ef302dc0494f7780ae01645a98f6317613dd600f83030b5201327b9c7290da53dc600f871f0e2e1aac71e804f04ce380a7b7c17f0201394e72981289abf11346af4f6d8016004c08243cd89fe14743bd83cd06353d8e16982d703df153403781ee9693225c59bc9b504c6099c4f54b338e8e1c9a597ce1f14120fa440b4b2d8bd6125257fc125009d0c5e29183169547128436b497b8a2e396a432c02b1c85218e28d8e9a84e709cc57f8b2d166e25ec16982d115462ccc08f886510c60a4c4254b2d84e60b4c32e81a303560b5433582d11ec62cb459982c110c2061431e8606965b1994169865d05a23a6c1608519030218fa4bdc2d305aa091c11d8b49165e1664117427384e63dac5a482d505a63c9c59786650cba0b445968b370c8208f4317898511920a544bd4b2d84e60b4c16882c084e73dac16a82d31e4e2cbc01686650cba0b5c16881d709f207a4596827302fe18fc161427396921994169865d166e190411e862f04e625ea7b5c02d1ccd3da602b807e9ecf05f470d4f658b0a14ea7b1c2d305a20b0a7b0c06303cd0c761a2852300720c727afc33b0a46380a7aec5871eb70b5c16882189eb311646414f5781ae04127aac8611ea7197433586069cdb11ec736476d85521db27a8ca1d14120fbc40b459d8b4216727a7c1a709693b5672483e307063b527a6c06900be0f127a5c1470c4a12c27a4c0a5014e005a7a3c1310c2209da736c10f0b9e11524c1c9831cda250a7a2c4c3097a29aa129c267021a174412949839cda2a142ac8a3a92d311ec2408a5e88ef25a4455888d08ee))) (q (ReplayFast.packedGroup 6 0x314138c58503c702ec413415b8986298a074c03b0a160e7c7fc881d01d23f44279860d00760e7c40e80e90926056c7fc8f6b16ca142c01183b5069a0c0438b8e3d0bda3d920adc03b0a16008c1da839f103a03a4249834d06021c6473c871f0d661c5471f82e909e611c425b865b09be19a427381d100ae07cc2a18f6b0a5e078c03d87ad1ed2157436a8605059609c43d78131054606f42bf85830a42056c365865289e7124c7e8850b1ff213cc2c4878500460ed41a683010e2a38fc2db858b0b223dac5bd8b6501aa39cc0f145b78a16008c1da83010e3239e47fc8b5b03e63992249cfd11ff2124c3c287930b6e2d6a3c9cff90b163dac2db8b648f0b3f4433181ad1772162c2c88bcd16de1d94145818889273f442858ff9092618365ab858f177207440f9854305de3a22249cff90b6e2d7c7e684928b6f0ed4011850b1f0e01fe2a181f300ae0ed4011807e8927142c2498f6b16c913d67878e0289273f445ad82e909ce10d43c9871b0f2216dc313862f09b605fc5a840e9903a00ec2858ff9092603a45b08b5705d23f445ad842f0f261c6c38b87911c7a18342c584f48c1b3fe401d860d1c063d7c19b8fef16b113d631685b681d3207401d8fd110821e1401d881d1fa22104306850b141613d42c48f6b180610bc2c88ded16f609c4074460d807614947b58b4c89eb0ed401182e90a8607cc0e884f50daa183435787151ed213243c94a0b9ed6305a420c54303a2142c42082e9149212745fd84350b16393c3c948418a8607cc0e8850b1772163c5058bc08927207401d850b1ff221047e88f6b09262d5c5dc858f17822f340e881f30a86282e17783b70c5a162c30644938bd63fe42498a0b16ca17bc5a74a0b8a8607cc1da80230a160c04505871890833fe401d88410bda2d7c5de8c0714930ba4223879b1cf61e4a420cff9007621045af8bbd181e07cc01183b514920cdc19d8fef17ad29262a185eb0a161eb429786270b12170a420c03b0be62e4401d8ff91ed62102297c54303a2142c17483010e2a1c6436a8e790a5e1572420c3b70a162f345b28023069a0c040f985430e3e1eb435988411ed128a62c28a6c941739e4732484189ce130c4a04831802a0034083482789d2139c413482d879e1c0a03fc4e700fd1ade2858e748ac30d443b1407f8e3e1c643598e7900fe15840a586b6904f209c418840510591f8e7c982308ecb05fc27387e288130d447b8439f873e3f4401d850b10821d947b58bf3170e3bb42f7851b176a2adc20483511e2121061d1839f00e200ec336865b0b0a161c40e83c51475207601788198a36075a3e6c5250a691e167b58bcc8da7300c2f78b8a8d3f0cdc247440997ca2ed455b8bf305de10d434b439f80762c5c204869f161e143c011839f06760c0438a8721079e3eb4550469f85da00ec3fa866d0cb613a427384eb07320f3c19f88190b0e142c2a0858506e6282c3e68a53149e1cbc722869f060e38f43c286d3149214cc2ad8589080e16ac2f586271d5e17046984819954201c40db81a509d602ec062881888132c5c01d8b13103a2c045508037003603c458d81cf00b20bb43fa850b0a8210243bc8e7488131a3c20486d490430d44550481d954201c401d866d036e196c0d284e7018a161c05d858510611fd62928b008fe71fcc2f785ed171d1fce60785f317391d962928b3e8b7717ac7af458f8a4a2cea249c4e9066e124a24ec5251689104627384bd14710f0e03883c2881f126420841898b3203a606a8232814716647d7403b881e302c24e80e9178e00ec7e98bff034a06b4273858f1826028c2138b2714c63b2c24c8bed02060eec0c4458f893a2ea401d80e9178e145c4bd8af903ea163c0178311066e040c0a58b47158e00dc00d80bb1f7a3f64026458f95f2103c605849d175200ec7e98bff034a06b45938183029e10b4472440f807603a45e385171fa62ffc0db84e9034a13ac247835b01462b1c5ee8b27005e163c609897b06262be40628bed01760f3c207881c8b1f03a45e3803b01462c9c765839309d2123c1ad8bdd093a2ea428b8fd317fe198c32d84b70b7638543218bed0c620f3c2c745bb896e00ec563849d17523f4c5ff81b709d206940d684e715f2062406280bb02aa1fcc3fa84050fe1127601d80e9178e145c7e98bff05de028c593802f062204140818337018e03540bd8b7915f2074c563801b093a302c1ad8bdd017600e402686a30d1e016402b85ba893b1d946098ac701462c9c01d810302f62be47e98bff036e0694213849c8ecb00ec273863d09b605fc59380a381462b1c08f8b9681d300ec0748fdb1ed62c9a2ddc5bb17d91c0e01e8527063503a60518b97036619a412d89bb04be265201dc03b072603a44208bc681d300ec07483af15f1163e27384eb14aa28a424c83bb17d900ee01d8bc70b1e03a68018c1301d23074331865b0b7318fc3168a6a8b1f2b1c57c803b178e03a40db81a5093b031405d882481e313a4273841f1d5e004c2808e7081d30bc460e80a309d2139c24e8b2701e210e4222844b01d22ffc6058c131cc23abc20f848f16f213ec72e800f06b6074c1898af917ba2b1c5f682eb007201641e786950e620dca24ecc1d036e13a40d28fd117fe10c42158c131816123c801835b15f203145ee8ac70176103c1e7886917d9103e27484e709d6) (q (ReplayFast.packedGroup 6 0x4ec14645618a1e1582410c4a1071d1fd60168f6e8fe714147188017064e11b23e4c37d015a0f7a128c5d104a11ebe3c58f508f5b04f4258432f80820cba3cdccd318ee0ce46374793834e067c0c2478b8f160fb41fb8a568f17208c1f588328f0b151c1c84769807e06e23b2ce1f10360fb451346cb8d9620cc1f8881a8d970fdc1f98a3a8d63111c2268d36899b1ac436584cd067e31ca365c6cb0d630d2c35846cb899a31aa358c3570682379a266c349067231e2207c1c302510e6e1cd8499081e133434fc7690e8916ee2718a76880f22ac23a8a7686db153403784d509a60e3a1aec5710a0d0d0e03684a7071d0c1632c86610c7d094e340860483c7072417341078a363ad203fc58d044d002607481e304a6002459d833b06ba143c18187171c7a01fc5a185bb1d6100261828b410d3e078c1298aa5003a041c59f850b0011041e55280e5036e06940d68869020e2d140c28ad3018a0544449400980720bac13884e909ce13ac1e787c9148629147d684070e561c8c004836d0ee10c1603f8b431fa60c12177c4e909ce3abc20f84fb001e0c4203fc253068601fc07481e305de2a9234fc4e909ce03340658b411f9e2cc21aec02501d101fe03f8b3f04a613ac3298585079e295a03fc25308e20c5403f886906b901fe129831508e21ac4569869f00fd1ac6083835c8d3f094c238831503c60d740728b45034a06b40838ad3030a054447241e383c61a7c3588bcd088a0c145de46b1889a110c1828c0e8d3f1ac40f18253086e10b45de831509d20d8424741e38a36078a249c43f08662fda0f1c4930ca63f4c0db81a5154a2d042198585168a25ec06281e315a5124e018831104a60c54182836484a7142c1298b3c85df0484445425381d22a9427484eb01e22d041778253169a1464249869f001600c41978b3b066e1b2a34fc0e904a62d3428c849301e22d041778aa50d3e2cec1a886cb8d2e1c5c71e86cb1d622a941a882710bd6380a365caa5168604841b3888a8d3f2a94188835b1686048444d449381e22d0436584371686124c59d425381e22d04074843901e22d04177869f0bd617b4129469f8b4e2a94138865b0cd229a4302869f0a6e1e0438e86971676146c249c03109251a7e274869e8d97111421686ca8da70cdc18842718a4a09c4552458f82f6040a138c0e90a4a2cd408f852504e22d34369858f1fa62d0421b889a8da7149459a8271169a145c7fe427184e2091407446cb8d622d32129ceb1168503ee01283030e2a1bb4065822704a603ea358cfd31681194e336865b0b0d183638c849d9cf2156a138c0e904e214945a18b35024619a432d860b0be622aa138c525166a13b4274849d1fe22a9418280e9023e2d04247860d0b1e21ac1ad82708c1b033421b8f90893b149459a84510fea2a9408f860d0cb619a4758860710d609c62918fd317a61494552866d036e196c0d284370866163c24e897b15ca03142c382708c1b1494276851d09d2139c275832d1ce22cc4552833706b6004c065811f0b1e03ec21b841f1681114607284508b6f38dc3514591804e04120edc0370a6e191c0ed452f80c607aa290cfd710d90dae27384eb00ca0e42083c4e709d60eec6df40e9820e3fdc01d8451165614343fa810701d2196c334860706d60e4c1df8b0f06921484550436b96562c1c2f784e709d636fc58b836b030213621b5cb2b0cc6196c27384eb161219043178a5d15020dac520445181d2041c0be84e709b23dac01d810701d211441a4866d0cb6161c33486071d62196c3348607020e03a41df803b0fe60d9c2c28a228a431d8c7878e7488a319b432d8587077e00ec3348b830b0a3dac3038bcd0bde2a0a1cfc7790a65041e074807f15a200ec0d9865b0cd22b6412d8ad308a2181c57e839f0bde2b942288afd1fa22bac0168521137a093c56a80d5020e267c0bf824315b5148621a842b15c22bbc28d849386b60c42228cfd115d613a427387651c5a2b6c56a8235049e25bc4b6840512d50e7e56c803b1fa22bac32d86690c0e2bf42f7849308a20e7a249cfd115d613a4530842b073f3ac457740e98cc6196c0748fed01d201fc1cf849315e618b47b58afc892706cc334825b005a196c0d28e671dda13ec290802d092514861738521182e18c45d645218c5a2bcc3178ba509e705ec163439f81d200b403f803b0cb619a47338607073e305c5c885ef172206cc334825b168a27241278b730987035476d8eec873f196c334802d1cce181c01d81b3073e3bb428484fb0a36096c2498afd15c22b4c54e83b11f96149401b876315b217bc7b889c88927198c0d6817b058e0b141098f150ac60054118828c873f196c334802d1cce181c01d84931fa213cc1cf86d3150d0e7e01d849909860e7c5d644c3807619b432d852117e63fe42618b648a4317bc2188a6e89e72df45c584f309322e1a279c03b0cda196c7fc8b4f0987161c0f885851291124e0d2865b05ce00b473384e7150227ec7e886d309262e742188a648927139c13788a681d32c840748b2b0c5a198c32d863f165600ec32d8669160e181c1cfc5ef150d03a603f8ff715a101fe1cf803b01d2124c7fc8b030a1621a45878023076a208403f8300892703a41cf8ff916062c842498b2b0f361e2c35887131541124e01d80e900e219b40db865b034a3f4c58d85871542) (ReplayFast.packedGroup 6 0x39f213bc27718d536be51089e7055e236a6d0cda11b560ce46d7404b803a012a239c51108e52ffe33d8bfe950f17745434aef84ce2bba580c61916013b8e2f38a86929318844a44c7f857a31fa658c3af072e32c273ec5290a0d331e1d383af072e331a732c3a7075e32b24b4c3971b45101e2038a6912d2226a710c3bd1cf922d648f8e6511690f9671083e4898313045314edb9c1e10dc69d4ed3870a136275ec10d021e26fa6b4c5410a8635a275ac3e714b139d622c80e29c07380c73a4eb198420d446564c27984e0cec6154e0586a20cf47024c81888e10bc6404eaf99fa341c21a8cfe9d273a4c22684371b793a4e6d684391b4930de7498c33186e10d461e4e939d26113421b8c809d2731d421c8c6c977b0e9c5de4e8f943211d44464e73852a39ca744c5710dae301a73fcd21069630ea3ccc79918ce0d24630479986ae0d2c6e8409b87aa026a2d1c025089a1e62070c5a301c139d673a88d2978f116424741bf837e2f1a73bc26f112938fe71f8a1d14760f961f28a569ceb273c14f89229ce704c477e4bfb97f623b26d0c349067e3682738c26716a1399614a82ab122917ee33e85fb05c1398606d841e9a5b34b421a8d1e96c32d84446889b08fa22aa72ec67f05c121d6132826f10e9395651d82fb14cd394e0e181269c9f270c13188a89c7f388470e8a06999f0cf46674ad993fa2b644f34e2993fa27a41f889e69c07380c46682931171387e0908cfa9c070aac14a8918810b021404589aa95ab067c0d780c490e70d84605836688a7173c22941bf838606fc421427784ee0a5c15788cc84ef279414a88ee84a314a456a419384a2064c13b487190e60edc43845fb9f4217ea6f6c815056a200201ec03d03b9379e2648e8e9ac335842834dbf863e11ba669cd93073a3652644c4051a5531ee1f48a56938f271c36d466d8cda005a409c1750399038607084228fd331ec3f4881304da1f7a3f4c26904d61fa263dc99f100209bc3ed4807900e0aa415787ec900f1fe4153880698f30cac0214a61837603b45304b6196c2120c2408a0e962719843338b1298ef22341f588988cdb19bc33680d915a531ae46989cf0546280260eca831152305e23d8a74982711641b04c0f8a520cd2605c31f0921301e05483de97ff19f44fe4bfb87ce238a5fbc0a700852fb600a823297bb004400589ab0085228611d8d8490d7367c67d823f1afd1c262d8886b11411bce379870897af22341378a1e966320e45984bc7910a06ec4694bc193fa27bc1f389e8977b144c52a42dd837e0a9c16e8efb02ad2ed62a3838c975b16642e14ba980c2017c0dc4ba58cde19b45af8d5d1cfd2e5e005800d01692e2e01f833096f315240f54b7380d606e25b2c84301ea21b25b1c00b002202625b0ca6908fe287a5afc54903d1214e240885296b7154c2aa899096b300a42b14a81821a1744540490984be242216ec1bf054e0b725abc5010a0615ea5a8c10d0ba2265a5a7c269133d25be143896f051119264a28649126d2d360bf863e968f04c414d8e92968715242974b418eba1e3a59fc4c912d725ac15181311e350d762ba835c967b19d42d685f8967719bc3368e5091670ad44594b359b4e0ed465a485381e616c44cb483985ee0bcc23340818102212c42980f510712cc6718846c8c93120442a45ff8b2e171a2fdc5ff0c9217ea595c13d08452c9e2d68632964302d40dc4b17899e12ca512c2bd0c8128561db8cc89317289450a85b11315290652085b113212c4e25a81a708dd21ae2d685af10d52c3e2da899e96130abc45c4b0789aa190a581c0ef02bd2c062698ed0932f394c2fc48e7880611ba463c015002602d2088c11108a922c647388b1118d239e07680ef132d22c607988e681032c0404088b0960303b407788fe95fb1964333860695f30aec1194af3943a120c5414aef821a0942572c4b3095a05047554ae18d7e103a56dce4b02392b661f589ee8bfb174413385fc95ab0c7c2bd46a18d4204a2569c0dd037123d6134826311e92b467148cad073a32c2317c6310c5e3712543c11b04b5063e06e8a8682c31d74384415f82be063c0b049c7825e1a724b9c181058d21e643c899f12e6099c4374879938e09b41308878938f271c12f88ae94df01845374ac783020f02517ca2f0aa628ca55bc4cf0c7d2a960a3828c8257174472a812a8c8f00dc52a45358a4a3ec43238534954316bc7a04a9d98f6322419d8c74952701042308332950f09f41194a818d7a1be43cf8251025208fc2fc4a779a421ac469d47778ba204343bb40f7801603da537c1690121299614081ec94c304a40c98156927723fc49e85af1275297607f88b7802a0242212c0db0849020607988b680fb0204001807c94ab007c02685a98b521d8a529c3bd0ef5247638e856092232444154829112392446488829d1251293e0318094929716d42d8894a949303641184a4585163cec0a180989487007c1a880371f6216dc0264a23838e060a114c58d019608a2505cfc5060127ee065807e92df01ac0f547f38bbe1fca1cdc42f073511ce1238e7682570704095440788e6101a27ec2d309f925b62858f848f5312f43d44117822e096a208c4c7082125ae1518f469293134479c48a7837e3b4a449c4cf1d79222e2688ee28d2f0ba434b488781521eea434c4e7110d21061618827858e)))) (q (q (ReplayFast.packedGroup 6 0x161a54bc6870bb618123fac4e507260eec1fc8be7152e1cd2284c73d0f0214ea1cfc4e31f810dc629183170bda1c841cf40cd89c2134450d400786e2001c5e2407b961a009c710400781ca0dc42848007075e2b7c27c839717662a8c5db839300ca03343a0879509961d0c39b872b09ca16141ff80291ef1001e284837101ca1cac272800700f61cd41fc858b8b0a2f12063c4cb0816024c21c8ae880f713e4722874106de2ecc55180cd176d001e1b88adf000e0f143958bc509ca16141fc87350e7e1acc71b84f915661c4c5aa806f03d607e47d88b38800f0dc4072872b09ca2b8c1fd87351c8a0dbc5d9873f0d661d0428484f909c2138c559871300362d540378821176e162c20584130872001c0638b0d00f61fd40fa8ba09697138c2f68485088a10ac5868fa5176d2b8e1b88ae28a130dc42848bc495d3009c586450986e22efc07283ab177e1cac27d850895c702ec5594acb80ca0252284c4e50b0a113c1fc8bb70e6a1cec390876b062e10345d7844b087a2c347ac8bba86e30394395850916960dc4571802515d20e942238acb05f92e6e3a0840a95d313ec2848b1f074e239c3aa87350e6e30143908717062e0bf45ec84351eb22fe2571c72b1d0e2b2e38b873711cf13941d388e686e32d2c395850909ca0dc41d4802315d20c021b8c0e50e5614241b8843508161d1c38d83a705f90dc6072872b16962b8c1d384e515960c5c1b88ae91cbd1d5627184410bda0bf43aa848486e31424272837105fa2ba638b873711cd2b2e27287250e72239a1b8c4e511ce13ec27c850909ca138439a87371c8a1c5c2b0830100060dc45748acb17362f8c7ac8bce973713e45cd4ae389f6142427283a70b0a0fe439a87370e421c5c18b8e5f05fa110421a8ae297372a8c55c4b159f3a2c52369c4e509c21b4a5a5cb4b01c92ba658a8aa316312b8e5748acf15c63d645764b4b8e5614245628b4b18220e9422387630e361dac2064b4b8a121cac00f886517fa13ec5948eb3164a113457d4b2989422fac1ca8763152e1c5257dc4e114c52b2e2208447180a2fd47d28be6881b13842064865886a0c0c737840b89c2138c2c5840a8e571cac1a5834915891cae5e2869f86ae2aca265c17d03022c342398ba0819b162c27084e30826031c0668f671619113e27084e30b1610c4227869f0815113e270862d0862132a206c62d09950c76223844d17b23e7458840e5889e2d2c07283a7179503960728b4b07260ebc7708afa81cb2b2c60d8b4b07260394594886518021034606835b063a2f7c395851b00721aac721802b15f6121e05d8f50881b138c090842d090e10343a9c7410ea521965a5886509f20ebc1d5839715f630545518bf090cb2d2c1c98b9b10ca2bea5cdc3af16972b2c60d8b9b01ca2ca408f801d089e2eac39f86ab009e00dc5a54d6180be0194724436f89ca13841b74bab889e1394473c58507f10c5e27284e3062d1b4e02c8370881b138427180cd0819039660d8f6f01ca2fc454b873509ca161447386d307f12a5e27284e11c8a0dbe2a0836e8da73da45e5802f0da5239e7b4851b179503967b48bcb01ca1d261dc810681cb3dbc7b48bcb005e0bc427284e1182a039473e8e43066e13ec60d858507f21cd4390831d181a1d245158eb3084e300218ec4e306b62b2c18e8bde8e9330542728c0d145a289c51d84271e060e1460080d7002d039660a8f69179600bc17884e509c603941c0837f06f2291c5268e310e9230342138c01082a1fcc504835318351fce17883071ac11d267b78f69179613942718c1b0b0a1d2419b835b07f22b2c5ef87350e420c723a4c4e51412113e7b28aca81cb30547b48bcb005e0bc40728a9709ca138426f81910c96138c5388a5114c60df471887f308e2306c2c28a7b0ade161c32b86830d1629fc4fc84c90c620b7c4758bab0e1605940b887490372113c1eb88e68fe700bc60684271802035c75984fb0fe60c427b7c39717e20ebc57d80651ede05f41d58c149edf3da45e5802f1f353da65658f6509ca3da47b78afb07523dc27b7cf691eca13947b78f7187f61cdc38b856118353dbe01683a5072a30545f8817d1c413da605b80bb15f63da460d8b9b0ac210245a54f6987260e9404b817d18293d961ab8c1a9ebf17cc1ac853a9ea3006c02644098a4a00dc38a84091c6e3cb240cc03110313b9e1f78992965f2cbc50341ef96be07bc7244d798b7a16fc1ae4d7785aa1774338412b890604aa622c5db0c0d2c3e6bb8d79068a3112509c5e308d9262e4c58a33130e16bc5094a338b5a2c3a2cdc59f0b3619c2518ca33131a16bc518487b8cea1844773887b0c65100620087390e313d1e2ca85930ce13d0628c85c89e73186c1464b8f838a0ab416f4b8d971e2e340dc4f1b8bb2175c2834f118bb638be18f87b7035e0f8a356cfbb0d5a0dca35fc219016615e471744ef8d7e3972129c31f1e6901f6277878d00f9014e2de825280a30abc77e400180a600040284f0f8a5619c277dc51b06213ba643486191dea18fa707c42f088e383a717c3e11d4608224e6c29d055227324bbc1c505bd17ee0e285fa924337f42198df2922f165c20e48ff924225dc47f8291122d25de152829312ed24864908e2f12fd3b6e76d8e0091f30cb4199803f1c9123de47b88f9120d39f6017830c8013002401d4c6b85e6) (q (ReplayFast.packedGroup 6 0x16c44c943e589c211cc53e80e507ca298a19ccbdb06722f12242c0a907c511ce04983ff00f6001c07284e10916298c18ccc11088e112c17ecbc5164a031e0178310812713842718093018e29c427284e31801031e03d800701ca031c17e84a117fa0dfc5ed833709ca138c1b08ac5025200e42058b3306310dfe19b835b158a2f145fe801f0a2a219217ec09307fd031e04984e509c2138c06382fd146a292c50b83f107e629cc443882886e313942718a37149a28641f883f314ea221c41542fd8942031c049800706160bf2187c3a7075e2edc56f8439161a009c59d42fd80f603942718bfd17b62f1421a83391419031e04984e3146e024c17a84e509c6031c25282fd149a28641ea830f06e20fc453a4371800e137c2468f1b1f6d0c3e03d8a9485fb13fc1c1832c818f024c27084e3142e0fc41f98a73042e20a2049c07b000e039404980c705fa0dc41c7800d06fe0c3c5e2437f89c2122c1bf437185fa01ec1b8444f8cce0f54237437f87f2298a17ec0c705fa116407284e114c60dfc206ca1b09160fe653e83e58b62266a1cfc2671cd627021bfc33906962ad217ec0c700f6039417e8afa818f039403d80c709420bf4072807b018e0dfc1d38a2c86ff1284272837905fa291a063c07b018e0dc61dc8bc4818f128403d800701ca031c0948bc48627009c0acc3af15bd04a67668bfd08722c92063c4a100f6001c063848b0625031e2728a4708e201ec072864b14d2125419b831f11363d0c4dd87a1020e138c5db8baf08162ccc30440938a96151c04984a106fe0e0c5ef80c7075e0e9c25b800709ca137c094848b14120c2c1f28a8f1f7104a6238807b01ca139426f8195032206643258a590b5a296c43488e3113203bc0ac86c50d7a1e7c09485fd04de26e44f782d50bce1a14338431386162f12063c4e5144d024e18980c701250c4e27284e106f6294217ec43517f9031e2708a390aaa2502049c54709ca138453d8a510b0e1a0c1bd84d680f70394270858505fa024c063831306e22a3c1cf8393072e0ebc5d98adf00ca0fe45db807b081a117c2278473063e0e0c50d83f3105d11ce1c984e509be1d945978a570916185c5238f3f0b5a296a227c461151e137c52986d707ae129c0dc8177012d10365d9840d14a60f542718a5f14ea2ba42c385ad0d0629e2206c4e509c60ffc1c18a4c87ff13842718a7087f3116425088210a06107203dc2fd0b0a01ec0be84cb161a1e5421c8b9a80f702dc272807b0e861cdc34f83fe80f7102c21c807a873f0dc407282fd0b0a13941cf83f90e7a1e0455986b70a4a2ce21cfc37101ca0bf434f431386260dc6063809306b6001c18bc03106210c4e07282fd177e1a7c07283ab0c5a161428684e507f21cdc39e87870f021cb2063c0e505fa161427280c7062620645df8baf07560c5c2a283f8863b0e4c1d583af1c8600ac57840c7818e0c4e19f83571569031e07282fd0b0a1cbc0638baf0e922f3a063c5850e5e039417e850d09ca0bac29183170e4e1c9439087230f221d1c39c877907f20ffc2998393075e02dc1898107176e2ecc56f8065018d0c4e286810717662b7c2508aa301c22bec29e8b6d0b56074c3b8409381ca0bf42c2850d000e139404983130e5e0e7c1b8840d0a460c5c39287290f021ce429983f90bda0ebc18e8bba881b2ebc5e783b915cd0e7e189858509ca0eac1fc87350e761c843b58c0d081a10f45ea43718a1a30141b88bd886270cfc1a98bd48127039417e858509ca138c189839f012614241d5844f17ea0d4c2f6843d07f21d5c242439f89c62eec5db83530bda10ac3a9848481270c4c049835706a62af2049c585000e0394272872f073e2fd45f383b91d9a2c7421c840b0e861d0439b879507f20ffc23983af016e2e8c576818100560194049439f8b0a1cbc00380e5073e11142158b1917c60ee4766439f81ca17b42c2850d0d660e7a284cc0517f20d4c2158bf0862703942c2850d09ca0c4c1a985ed0e7e14241fc473f8b0a0c4c1a9872f01ca17b417e850d07560ebc1fd8bb3177e2b7c551850316961ace3ac877f0a750fee1c981068627039417e800717760c4c1d583af180a0c7672d8aec86270c7407282fd1776001c1898aed07f6396c60243fb81ca0bf45dd802b0b0a143400384e50c5a1acc5aa876717ce1cdc1dd83f9066e0c3a189c31d157a039417e8bbb0b0a001c1ab83fb0e5e1cec5f380310ed61acc1898c048d672c54206431d81ca0bf45dd82f30b0a001c27284e3005e035c721831107260cdc55e872f07f21fd45f3873f15da1acc38980bb16ba15340378017064e0c8c0f5820d103d0bf62c2850d06920e9c473872f0eaa1cd439b87210e2e303472f82fd1d0e1d8c223843500462a6c1bb8abd05fa10d43b1831d15720bf4223876308b22afc27084e3077a128451a431d886a0c745e84c1580520242606c33f062d30061bc8a4c87f713941ab83fa8eaf1ce43ab4bf1980a2fe41cf87538ea6102a5f4c31f14bd2f7e2728a4697972c7c2228c04962b10f42258b1c95cf0d9418545458e721c921fdc0bb07f50dde5738be9162a2f8a02ec4e509c201742a283769757139427084e314e20c7c5284ba198120d54562430d80620c325aac54106de38ec2ad40078a36001a397c4e5072e0dbc1fc87370e5d2ba627284e3149a16ec2b78ae38d0e) (ReplayFast.packedGroup 6 0x284c283435f800e0c5c1af440b812601ec60484e314320d5403d8ac486ff0dfc5dd834b15790dfe1aa834715650bf6271837f00f6001c07282fd14bd0dfe095809308fa0dfc33383f38cc20f547a7846a86ff04ac1bf81af1c920e1408a809308fa0cac179807b000e03945fe82fd08161d1c38d83f300f603941af8bc50a2a0c0c00c801687e70de4185437f812611f419482f30256001c235865f0bbe0c6472483718706141a18cc1a907ae12d2095c09300f6001c27284e10c96138c18c8a7114a239644e0837108fa2eac50d840d06fe0fcc23580a90bb620bc53e812b1149103627080930632138c53884e514a211f45d5807b0cce1964302840c87e71384049831909c629c42728a5108fa2eac50d832906e21f4c03d80071c920dfc23585df0a0e0dec51c83f107e629ec10b882e86ff13843e984e314e2139452883291756286c26f81b108ca3a0c452837f14f911f62348467035e199c1f1437189c20c64049800701ca0dc453f440d89c229f450d88a506ff120c604412b84ce04aa1b8c4e109c629c453185ad14fa176c23388a51756286c23f8bf5086a10e45dd80c716390d7e049807b18120d1c5e243198126001c07284e509c2138c5388a5106be286c1b8832b0652118c1bf8319036a02a4056882f07ee29ec23e800f0846138426f840d0b361a1c53e447d89c2138c53882f709be005c20c850714c6185c53f85ad152e29f218cc37f09c2138c538837108c60d7c50d8093000e039418c8a3907e229ec23e8a6305f63acc1858bbb088a2c3223ec4e11472286c26f859f081a298c1858a7d05f61a1c265431989ca1384528837f1c920d7c049807b000e039418c8a62881b138453184df0b5a11f453f8a910d06166a18cc31918120ee41fcc44117890dfe27084e314e20dc4231835f1436024c03d865914c613843028c0908fa29f21b8c4e106be286c04988a514c611fc5ea834115790d7e2708a6309c213945288bab0126138c538800701ca0d7c51c837114f60fd441780a907c6199c7448ad508d90dc627284e114a2138c538856f1e220fe21afc4e109ca29445d584e314e20bdc3e483711c620c241af437194261edc33385df07ba04a61bd85068127039427284e109c6024c30e812914e229441b8845907ba301c2b7882f14f60fdc206437181261394270812914a2138c538861d00f6001c072831317560bf65fe843508720bf2189c3dd07be199c187c1af08dd04a6049807b01ca04a4187831306fe0f741ef8661035212d2189c129012614cc1ee8093025214cc17b80070ade0c4c30484e306e229d2299c30f066e187403d80e506b62f145628515088e2ca4608437189c6301c257882b099e0fd451b43138252187400380e509c60c4c53c85b513310c4e17b8608861f04a4049800709c614cc18782f706260dc43048a7886e304a40498533061e0c4c17b80070a7a12bc267860906e114f65e3830e8627138c72483dd035202a422c882b14f228641f98893146d0c3e29981290126001c29e848d05e6142409480930a6614f424684ad0c3a001c072866107b63ed425a819d06262884267830b061e281a189c0930cc212d47da81290a6614f4246832b08be0bcc256839906260fc41fb8545099e1a7c41b45458cc212dc30e80070c9e06540c888df13ae0d742d2898f04362d1c14d87b50d810c4e0498661096a05040a281290ade14cc29e848d06560bcc256861d000e03945428017099e0c2c51d8e5506262edc21c8b0c8a7b12b42718a791432186426784b5146e06a41f88e490ade29d2299c48f012615140038129091a0bcc284809302521514246845f05e60e6430e8007032219847da853311b627541ae85a5111a086c0778b3e8a67001c30e8129012614f425b854507321234179845f0cc23ed4299862709ba12d419583f70e461a7e0a08145033a0bcc34f80168a6715bc330819113c623b41ae853311511c8e33081910fee20341ae87e50a67169407785328a8b001c049812905ee123c22c841506ba0f7229ec4ad178e12be1ee83df0cc23c4a256c4ad095e19844f044739d763ee2094c4e501ca18740948a5b0b6a264a1ccc1471db90dde18585448253139430e809300f6001c0728b010c3211cc2678a270a7a12d4094814109ca238c44c837701de2ecc58683990202009c56f453d89ca0394003807b0126187423984cf144e2c04471853d11320ddc0778bb3161a0e647ce8ade89972a3c338447389c6139452684cb091611cc52c46b3842627e230ec4e10c3a298a336c5fd0f3a2bba30ec4e5148e001c04985ab0c3a0f7417985088c3b15bc3308667000e024c2d5861d141e1f3c533835d07e20fdc20a8a2d104a2c4c25a85a501520cac0ce81450cda1a7e0458e688c3b13942708a4714c61f3c18f85091626182620a835c8b57138c52f454597d60e545e2453d812601ec0038e4300562bdc1cc8bea86ef0e9421a83a9072a11341bb4533843625aa284c3dd1c92116419481a907ca12d2246cb1307b90f9630e86210a0d024e1f2809300f60394608848d178a0e942238a2c891b01ec003848d012601ec60883e5000e03941d68a2d1c86112c0178b24891b385457b43e589ca138c1f28379149a12341f28379012601ec00380e509ca132c2458a58891b0f941bc848d01c9132e2728319148d12362728a4708e7))) (q (ReplayFast.packedGroup 6 0x11b42098a1a88db176c24587b686df1384003808b08da286c18f8371000e194427081910332192c452836f0bd617fc7a1446d8116017427080a9105e104e1fb87b914f50f6e1708fa10bed0e1e17a80070a8a10320d8c007180a0e941d68bbb15da145c70a408b811601740d882c506560f741c182f50bc606d426f80071e8e02a41c3850706e2001a1c3c00705fa0ce42c3833f940e205c1fa8a1c8657197c2318318858b02a40da81af09be19c416282f306520f5c18f83e50256161c3658a06858b11bc25483dc8363022c02e81a9112606d426f80071e8e170c045837907ba0ca4179805d0352224c0da84df000e3d1c0d781a10c9e06540c8864b0bb61a4c3388621081606c423584a3078106c619482f3063e102c1bc85a708b212b4268841303620b143cc41b1851e0b9c13b408b80ba06bc0d480070b4e193c0ca81910c96199c33085750ae20f6c1ec846d08de0bdc2cb81b10916102c0458339140e2234445889311b628841f982b5131106c6333805d035e0f6c23780070b2e11b40d481b11126170428b8361092906c6333805d035e0f6c23780070b2e0bdc1ec80a90ade15c42ba80070d96022c06bc32b140d022e095835c80bb001c2d381910c960174238837703620e1c045848b063e0f7c3dd82f506f20e0c44a8a3d01ae165c195c3710a0d035e7a189b104ce2d4407788df10d2260a045c38703620174003833f08b2117c0458e4906f2281c17e80d7178a161c2c28a3a81af137c1a48bfd152a10bc33884a51821022e02e84950362198402e8387067e11641ea84b5028205140ce8399095a3ed42bc856f0ae20cac1798377000e169c32781950322192c29984cf0826005c045840b005e033c06b8357115222c454f408b85e6022c00b44139442223446d841313a9022e04583c48b17393c4fe408b81160b1417382188a6735e426e433f800e0f7c1f18379140e0bf419f438780ba14cc24583868a6706c402e8495063e0f7c1f182f5000e14cc227859709420d742a2c517099514ce1c282f51c620fec1d383af00522b7a265c3ab0a650e1e1c981b100ba001c17e80cd099618041c3853d89be0eac2228671094a14ce1d38bbe870f001c1c982fd0ade0f5419c83871439132e24a805c888b0e9c54743f389920fca209c4c905460fce78b8de68617001c26f8f470b850bf628b830a836306c417e8e4907be0c7c1f9440b8a2e141a1f9c2f30ade15c400384e1143629ec63583f107ee145c51c882f078a0f04046894111d6136c6bc863d133629f41588531174d0bf60d8800705ea0bf418f83e306ba0dc628b836085fb06c41bb805d000e138417e837108b20ce450d43778aea0ca41f1433f87aa0ce619c8349067e2eba1b8c1b1000e13844528a1b06e20f8c19482fd0b0e29ec1fb882f13360ddc13486b286ef2e541a48b8086e3286c2ba83d505fa3d0c6d089c104be266a0d8c05d000e194427084df0322066432585990b2e06c41b88a1b133639ac45289c104be2a345ca8f47067e0f545c2437189160c7c4528a7d1e860dbe4e0826710a6266a0d8c4e11c920f7c2b7831f1436138406b8a7a819f001c2cb859909f61624067839306ed035e00385970b3216241f88585019f13842718beb16ee2ff406784130e8a1cc41b7405d800e138427180d7036215c42b7857906e216242cc859708fa0c7c1ea8a1b14f622941f8847f17ce2fd45b880cf08261d14398805d0da62d742978aec86e3199c41c80070a320d720d8c0d7000e138426f8e4907c606c418f832905fa0dfc50d42fd85ea145c094830a81af0dc472483e306f20c7c17e80d683633d1c2cb81b081af0f8c1948e4907060bd400384df07e6141c06b81b18b2606c423543f385ea165c28342fd800e145c2c382fd17762f141a9858514390bf61d382fd140d0dc61af8370870f0e9c2c54371800e03942cb866710720d721afc519000d0bf61a48347181104ae00385170199039633383f308f9035e1f286711c92177c1b840cd872e0e9c5d940938cb2195c717407b8a020ca42064007812601ec07280d706be0e1c06684e317d2001c1c3809309c6102a003c3870256024c00384e305ee0bf41c380cd09c62fa217eca5f082a103206bc093070e033406b82fc881711f452f42fd89c62fa41b240d789960394003809302560e1c20580cd00f6035c60484451649035e29982f1005e035c72182fd095e0c8c00b83e51e410bf601782fc8997039403d84cb012601ec604453386f2390c0178b1517961284299844508722fd2299cb1d08562c62205c387019a024c1908364870f1394003807b012604ac066840b070e291c19b80e518122b145f5843d088a30445928e5b1d9a2bdc26780bb0036296c39785530d59132e2158bfc870f13941c38a46882f050400b4387881613943e584e3149a0334095809300f6001c0728c0906ca10ac193832517fa105c20a84a10a0e0e1c00b802f162a2f2a205c09306ce03321fcc2b712690d7e1fc8c0885fb134471a40cd89ca0334504809300f62e82066c12b0126001c07284df0c960bf417b840b082a0d7c507835d081a118c19483e50a0e0e0c1f08e4912b606a40da80a9096619c440b84cb143a0fd450380cd112628842d68a1f0d12279c6d789770e0e153c3728eea8997137c30b8687144216b450f440d86ba0f741f18383035e) (q (ReplayFast.packedGroup 6 0x33e2658a268127195477f407b82ba18ca02ec4e50e562822028c35f01ae017432b80511072024c09480cf0cb201ec13282c50a0e0e0c72480a905eb1b2c19f42c580ba033c072800684cb017409480cf000e3c7c31c85c88257283c53383f71049022e47683f70fed014609480cf00ba195400385a70c9e06540c8864b09c601440958f1f111618e447485c114f2297c34489f70116228a095c05109c61f4409480cf00ba19640038a3701ca29d41fa83f1105628640548ed481cb1a1c34185c080a3138c02e80070a2e192c0c881950c9e04a40288a37099618e41328a7880a319542d38f1f06f2222c25b8639078a23a453c8071094629d4345805113ed035e094805d0cb21954003860301ae0de41ee830f08b2124206bc00700ba180c06785c700ba1964271812b146e039422c812907ba0e0c00387c7019e13dc28b833901ad0396003805d0cae196430180e484cb156449f412b800e01743018129019e196432b82650c72170409584a101cb1254248831f01c9099626581b1863a001a094c4e109c629c40948265138239ac0708e588253017409481b1058a2cb2132c4e100ba04a40d8826513f21a1418c8a7e858b13842718a710cb2195c18f80e5114a03841cf41b1825217ac067805d000e169c32884e10322192c2718a710362286c18f809308e217e41b887a50b821c44170868513f106c6094805d09c20b1453f86850d0627e40d88a7a858b04a417a87a50e2213840c88319058a27e218cc05d09c21a2c53d855312810bd600385a70ca2192c2fc83530bed0b163b6899a8363001c2d386510322192c2c283da825301741ff80cf0cb2001c27087d314fa180c3438f1114f6286c1e183f107ee28e441780a906ee04a472440cf8362001c2cb84fb00ba196432b84e109c629c4072831f1436033c23581af114a392416284e114c611fc55e42c589c201241bf882f1c2a2b52067c1b109c2017432b8659000e165c2718a71019e03920d8c0070b2e017432c86550cae138c1878379058a12c43d681a706320bd423581b114be23a42638bf9085a10a458f8ecb177d0bd618c805d0caa19640038597061e0de416284b103520f8c17a84ca8633017432a8659000e165c1878379058a12c40d381a907c6195c2718a37019e11aa17ac35b05f90b1602e80070c72195432c8597061e0de416282f50d0e1712187c3dd0632392217ac4e314ea151453c42c580ba001c2cb86590caa195c072831f063239241bc80cf000e0bf431c85c50d0e0dfc50e8a210aa2281a067c603019d039618783e2819f0c7c24a405d800e01741b782c50b2a165c0728313063e2bec18c8e490ade299c2c280ce81cb01742708a6306f20e1400382c50b2e14141b7805d0b4e06443258a2d05ea19bc2b783d507b2113c0728a671e86067c08c847107ea0fc44dd889b104a283c2458a69018a099c77b8b5105ef2394076899485eb166426f8f4705aa09cc54589bb049e2a32162c36f08160bd417b832b06ba14241c183790a0e178c162837686570174003838708160dbc28b87b914ce0cac1bc8a2d07e2283c206c31f06c10cae0038517096e169c3278195032204ac51684d1099e0f144728a6b00e2111415b893685ef0dbc02e800705ee145c1e18f01141d0bde1b7840b05ea137c19542f585ee0bd4179848c86570d7403d840d07ca141c1c18e49036a0cac338440b80ba2bea1c3c05d09c20e1c53143c3800e145c1bf438786de01740038387095a12bc17b859708c60c7c1948459141e0f0c78e8e490c420b1420583c08787001c2b8840b06fd0e1e1b7805d000e137c1bc83c3035206d41ec83d71e8e0b1432f84b108b60e1c51643c386f20e0c1b7805d000e0ddc1e1865f0cc2165417a80070a0e145c29e8a2c8787137c003836f07860ddc1bc838305ea01742838517099628b21e1c5970962069c0d5844f1e8d0dbe02e85aa86170c7c23e405d86de17ac02e800709c2138c538859f06160f0c47485a50b82145c2658a3706f20f022d2c5950b2e1eb21e1c4e314f213243dc84e314f21384538864f032a064453a854514f2169c1bc8ea7095a277c2cb82a30b82111428b83c286170174271859f14f2138453880070b4e193c0ca81910616145c3dc8a75094615162a88a36894712dc1bc84d1078a23a40388445051e0a8c4ef814707321084251444582ba19da185c4b706de17ac003859f00ba138c53c84e114e2169c2e08597061628dc1bc8eb709a20e644b088e913be0a8c43d81e1127d0c2e003859f06de17ac2e085970b2a1384271805d14e20e4c26e8fb506163854786882b07ea1ee453a430b89c601742cf8a7906de17ac222830b0ade15122cfc4e300ba1384538859f0b4a133c51b84d311d2266407a81030b77001c1d783a7159e25ec58645a589c2138c53886190c85167e27084e314e21864003863d0b3e0de451b84cb063b145c18e459f95ca165c2564533828e128e312828886df017427188a300ba16ec27084e314e2001c25188e9133203cc2998a7910d23bd41b7453380ba14ca2a2c55114e914ce2718ae914ea138c2a9893e895300ac19083108947138c4cc84e301de052c2d3864f032a0644325810306de29e4209c2b507e50dbe27187d109c229c426f86191af235dc4df825f1609022e15783f280bb01740d780a901160dbc270882f14fa) (ReplayFast.packedGroup 6 0x38c200bc2f1002d141e17885068a4314844cf461783e634fa284c61707890bfe01182fe887b06ac284442b887a10aa327c765165d1876101861c8c97186458b40ab85e202aa319c2cd0eed18861308a808c3b15245d244c1898e130230bc3cb09a20e42304c4d5078d04d609a8f188c0b02a472445ff84ae095432b819f05cd17e673584908bef3ce416045df8cf22e3a2eac6830b0d014e02987968b8715e45da45c1857e3a422ddc6010c0619c2278c4f10c1910de22484371b7111062ec852c88770aa4470442b888210ac6f84427887a10ec2138df48a7b12f42648a7e89df3b3c0c1440f838613bc20743038a2a0c0a178c53d05e21f12088c5d5022116be1a88d7a8b57177412d45a98572078a2cfc01f0959164e2e78b410f2d0bce0e18e5c8223101408842f185e20bcc1b0455d9996335421a8cdc8ab30a14143819d0caa0b9a2a6c42d1be115162138d1a8a7b0bc417984cc8a1306b433845058bba095a27ac13b050913961d38da6874713946f583a3199113961ce83b519a1138e204856089bf17747e344cb8a2607cc2ae8e7b0ec512b62d4804e807b149c01e44a58c0e128e32f86408943072415f8eac891b382c21b8d3688fb381c6fb84351c2111ce1a28de488cf3f7c3d980dd0211118e301868c889f186421144459a0a36ac21b8dba882f246402e890a88272ea4590440b85561fe21ffc8b1108a03d443743f98d02182a1f9c6670cb2182a1edc5bd0b7e141a0eec68903b90f66444829d10f90f0e3428faa873f14ac2ed8334870f0ea4011830087030fa44f7437f804a0c021bbc0a9014a0e321b8c02306df143c2928a0a86bf15bc607433f89aa0f2a002c58d0472001219cc35109ea1582111c22319750cae2928f80864b00dc57f431d8a9612941c7406f80de15340f543198b36108a18bc5170b910c3e14a8e8a85fb1a1415f8b0683df079c05681ee85f713e428185c8858b165c2e4429389d23bba13ac13104e909967258104849f0b3408686ce849322a444a83e71131089e30d8e90844b13dc28085c8844707cc6b7422183e635d202ec29d00b9087e0f3806716e507762ee860a83633a4c7574199946228cc520419581c23d0a0c9ce77169e225a0c8cadb037105760ae8933052e24520aec2ad052627620accda71b6e10dc68041298aaa1564536412185aa044c56985dd04b101fe1398f9916d62f0c5588b7f0a4a00dc12781dd0db21bbc03f812104460894065858d16163dac5e4412182422dfc7cc8b6b04723fdc5e4407f824209cc5e185251f322dac5bf824f156200dc0ee86d90dde05647fb8bc9047201fa090c273178614947cc8b6b16fe093c558803703ba1b6c09081cf05aa2b747be8f770252056434e82ed0f7a2ec40f08f6316a505661398bc31f322dac5bf8ab1043e08840658b0b1ed62f242f7850d06ae0012094cadd1eee3df41398bc30a4a3e645b58b7f049e2ac401b81dd0db6073c169865d05aa19ac3e1869d01962c2c7b58bc90c0e17bc4d2412184e61994169865d05aa0b5c1688b7f02423e645b5824f12a223c41498b9f02523dac1618b4d058104a65588b7f05aa0b5c585811f10b504865bf82d305aa0b5c168894f12aa098c42e40e584c6215a067c1c3038a1f92002c525049e14dc3bc8e370dda07740028226819b2b04074801d019e00ec13880cd1722047c02786ab0f061ada06bc0311df5033e01b8b44819b00ec1ab8ac080bb098410e86110b5e0174378824880bb1bdc37d819280a71d743a5405185ae15dc338400780ba138c2728051149a033c24585db019a238c00385a70c9e06540c8864b148e035c0298a5b1326104c44c40d789ca0144523805d09c6293406785db02520c9406688e306be1f2c00385a70c9e137c0ca81910c96141c44c80ef02062a2459280d714b6185c2c28a5681af0fe41f940cf89c613940288a4d00ba0334471835f000e19440c881990c9629645238121019e22642728a4714b2138c52685a70ca206440cc864b01ca035c4dc8f2f1cd504862d38599113204840724145828a105a02ec05100ba0d7c18b412980a2139444c805109ca04a450480cd11c60d7c523833901de0c440178b1106822a7a094c05109ca033447184e3149a001c2d386510322066432581290b2e164c7a18467148e26e444c848b14b2099c072412980a20d7c00380cf06c903960778481132d035e133826314b227bc2ed86890c15033e27184e502ba2932066c05109ca035c066837f06ce2822066c0d709ca01442708a51019e13445138a4706be1f2c26f80e51c3a282452b82fb151e0334281862108e50336028815914a60332072c0d709ca01442708a51019e134451384d306be138c52680070916170428185950b2e3ed43bd80e48243099c73589b881cb0ebc1d38ade81af014427284e114a2033c26884d306be138c526800705fa390c00680d70916170428185950b2e0e347da40d780a213942708a51019e13440038ecb12f6289c44c85bb075e2a6c0908aec819f001c02884e509c229442718a4d0f960d7c06780d70b4a04f40948311005e38cc3d78ebb01ca161a094c7cb025216944a485070bc60c2419281b116620e041e341b18b4a057624585c6825325242d283bb0056021c5808e310622170424587f281af033c27280510362289a067c05109ca033c1e58ff7000d))))) (q (q (q (ReplayFast.packedGroup 6 0x3418d43ff91620ffc44e47e199b217bc66d46538d12194a3efc00906651f760e381848fb72b9420e47cf8f9e309c1a88cce8fb313b40db47d386c20d9c2458c0e8fa31a0427447cf998a33341a28c248f97112432d47c78cb6113448d47c581c6005a0adc98102b62212149c2930bc6141a3e1c86d04ce25c22dbc8010fb6098c3ff404f8b6e013a3dec029149d1eee02e8a1e8f6f0bc457e47b585ae0f6c6e147a189fa1e7606d8eaa8bdb32d42f68cb88e571cac13389a68f2f05e40e647959e6a3f923c8c7910892112c6d647919b5211346e24789888e340a3c3c3db06611e0e3c18d2118760cf469347838f060d4419d8c348f0730cc1a28d168bc317942f085068eff3e3404a811d0a5d152e2a581b88ef7005408e475388a205c40b2875285030a040db4777835206bc0558e751b851da63b48767824a1d9a232c04108c91dae3b587771bc217c46ed47778bde17cc6ee47718bde374a2d7cb0f0ee216bc623477186760cf4625449d893a1df23b6ceb119711dae6cf8d9d0bda3662002c5ef0a1a0012276c36108c20d9a048c55f198d018603080908817102c27647699862048c6314767823e343a3b2cc571c3e36623aecc49023e33ba3accdc91b9e34243968dca8eaf197c32a86068eab05dc0b581b688170ab4205404d803e00dc02644ed8fde0adc40a404d809a295435184ed1f1d1d4e08e81b68e9713ac28347478a1e282a3a2c50f1f8a0e1a3a1c0370a4a3e0a3a0c52f01291cfe06a80168e7b030c06081b68e771cec39e87db01ea1f6239ec0ef01e61fb239dc7e1100603b43f847398cf218fa39bc1450961068e0d581a30309124e249823087d70fac47147359312264c1f5899c8957152c1c8443d895610f2259c3e50965050e0a1813f002d11962328f088e57098c13789b48def0aec0378fc88db31aac0624287904e0a1a34bc1c708491a364e883c4836713240d9467181560822334c3e71269198e28a8ec488d708fc4fd40fd889a03f474b8302822b11ac08a81048cb7196c3318d31088e346a331c42f0862348a32dcd2d1a71194e2ee86068c47072409d82b9030516ee1c6838b0a9612c22dcc5db0916182a2cec981057625e2004c0090ded0f6e00483da8b3700242dd44138012104a18cc00906310646004819084cb0024132421f8012087a028c00900a1048600481208b130024730452f80122ea227ec0090b3513ae0048f4689d300246bb44e78012394224cc00909f9124e004859c88a30024799442580123cf206dc00901b50dae004868c85df002431142718012392a0dcc0090ce106de00481b8836719d4593407b8262184403d41ad8012166c212403b8a2a0bba004c03b0012194c2c2899c834b14bc078c4f91d35033628085c680130334334865b0c0e002427481b7036606940d6840709222e32066c009019a0dac5b340e98462003c73340cd819a08ec07440cd80122df4074803b001208fc5ce80f1019a18f42738e9909ae17ac1c9827100122ab419c881917050bde3ee825d0fbd002600480e9046e0914228803b09d2139c17b8b7b1f9e206475c8bcd079e2b3217bc0e9046e090417b43cf88121a5a17bc519007603c406684e705ee17ac1b58b690c7a135c1c9827110322dbc19c8aa886d7146433481b304b61664188c231001e075a17bc0f1019a3a642e3859916d10bbe11f8d5e82b7097c4d440f181d2056c07882eb85ee226a0e1c72b148d056e0ad843301d1056e0ad8fd301e2070c5dc844905d5070e0ad8fd301e2070c175c1031635070e0ad851701e20bac7e981c309262aec1778aeb077600ac5f28311079e0d6c5e942ef836e06940388151017603143fb415b8db203c4177815b14d50bbe273853d05de12ec47742ef89ce14f447542eb85d612f427384eb14a10bae27588e282b703c447284e702b503c617580f1132a0bbc175836b17e603a41228b8686d7070c25b81ad034a11440c2808f06d60c6e27c81d685df0bbc25b81ad034a11440c286630cb6139c531849905d60c6c2dc8c02863713a42738f2b08390bbe25b81ad034a11440c28ff701e10bae25b8fe081e312dc0d681a508a206140e184e909ce03a422584330892300c5e68ff1083a03c417783bb16f616245f0833717e62b340e982eb007200ec2a083cf0a1609c418d4731801a0054082472f87de291a327c2631361064e0c989eb110609b44be45c1842e193a208c72f1471070e20883ab0b82070a36cc4b71fe5070e49789e9131e22540e184e9146e0a9436c8a2c8b830eac2738a390b821cbe51f84bb1459170625b86630b811cb624c84331455159e0058f8a8823139c20888e511be12e4475441189ce10442608a2c813f027c2b3472b87de299a0a3c1470c4a3f24144806f0d220e62394c1fd0c9a3b92393c33309991c9630c8ab68e4734cc70c8d1e8e3724dc42a8475127d1bde02087688de302c400b431b9ee60c6a377cf4b14a60e6236cc0f304d211d40878ae105b514ee0178f568a7314ec276853887b714a4787405380a60442178c2f107b50f9617883e4828b0bc40a246d385e23bda09bc2f1026d1b3e1788f1a8d970bc476f46b385e235e2042c2f101091ab61788bdc86bb0bc41ae46ab85e23d2234fc2f11bc51a761788eba8d1b0bc4741468b85e228420c6c2f1031919e617887888cef0bc44d5465185e2) (q (ReplayFast.packedGroup 6 0x91c67940f1842e00a40788a6f042a204c107866f06c20d7c2ea80090a5e06dc209809507ae0f022eac5e306cd0d7e10b8813005229bc1b08009030227ec276835f0baa0b1a4fbc99f130209bc43649ed84d622aa078c36701e2124410a852d9dc62182078c0f10a5924564fb83b1122922f66b68d671a7a272c1b740f1842a083c07847bd9b82316c6a68da71b62007c292839d0e8d03c60148337042e15f41b3866f01260d84276832708b20c7c4fd813701e2104c3de89ed02ee3cec34588bd02bb0574497468b9b3a315c6c98d45003e0dba078c217005219bc4fd80930886021c345817707821eb4078839093f7073450348778b0e0d84004835e89e30c042788746899706646b78dad18be132c65d460d98ae364c65584cb1ac9137e0de87e488f3144c3068e86869f11c410a834f13f62d847e384df0bb621dc23c89e693db39944b4802915950d3e4fd834f08e228247e385db13d928264fd8b60940f14bc60a49fb88e20d9a4fcc9f900520a824fcccd315960a821a7c34f1b560d6462c434f869a0d3c62e49f79b520e846d149f389fa10721c0c38113d127b67478a0e93d7267c240886c92d30e9c4b449e1864e010a48ec55314d514ae1c9809481b7036c0db432f9c7a161429c432d9dc60cb4197852b04b501d67d88a430db601d448e49cf8af2273a4efc5db066527664ec8c85069231ba4ecc357069637e24ebcc5b1b82369c1a88b351a9a370465a83711b4d27464e881f503e635c24e8cca303e232fa4e7c0b3041117a60dc83db0bd111de1b184769397007c0128c2e90af33b40f98c8e8f9f1f3c42b48319c3620c406980d10e7a3c524e2c063013117b62f68cba9383149419c4317862e0d9a4dfc20316f1037606e828a9373036411949b58d12078a4d8c3f510091c8e1ae83dc852b23944f8829513b515365ff8a82852f25e414b89a08a8b38642a6843f0a89153670c854d0e4526be68e8d2b085e34ca1f5c99701da0faa14ec9cf053a28024d5c5851bb525f61d3897c93230fd463d43818702203a4bec3ab075e332a04fc0cf013d258634f820892bb2a1441b83ef14b5130626088e491d323a423a884291a30f9c4c9483f81ea03cc41f48c386be161a21dc95d14590abe21d897d11860abc4c8443b887627b415a88d088770a9c21d495d946e11d444a48f191e2332c0a98c9291e305540a78d1e913b15e4607449b8266126a40dc1a71139027e17087070dca206c4ae809f144d05b60bc816d036d162e1f8858a8f9705d40b481b68cb70b5479480d981b223c218cc3190cb6112c3e544ab92c2299a1e4c6350c3212ac1e4443d8c6e172206dc43d01b521a606e80d910d208ba4d4c54b071d253e34086068d6329dc358894e934f17245ab84ea8a97151c2a549a589561e14274499798ee22a24c2c99d1dce20124bdc26f169d209e41382b7055626124bbc47513311ac653b86b10892384a4b5ccd7029e34ca346cbb5063a06e2318c4ff09f2140c346407d8c62055403e4961915211d453a49559036289c1f78a3a92a310bc70443eb91b60fac47643e386ba0f8a4a7ce01089637f244ec19f03051d161a48744889f185422744cb876a132a413c827113903f601280fc9293044c76b41ed84f613ec27c8bed03d9132e2a184ca9283134c77444439e9a02d2048c393012110b62218cfd085a369247bc3ab11ed110e214844319fd214e42983c4913f227c4a082a9055e231212cc67704b11f2e21987cb1be925064c082b511a5227e4778a01054e26823e3c26d13e50eb61358269113d0e961d287c7075a32b202ec86d115621fc02e88ac82b7056c43bc94110da097443b494184c609a44b8464f8c9e2252499c2631375246e4d7888d04c6279a48ac39d1b6524461d38d9291ef0e9c6d448f181ba06da3c6cfbb0f1a3a02473c07f076a2b5a3e3c3a51b510c6e18d8a2088f3221423c89f68633246c3e38ec10cb5036e06d831891c3176c1fc48c990aa2514137892285270a4c0dc48b3922223da44ec89d116624a245ec6830c85228e45189229163020c04480168d2f0b1c34b82c291472c244a3489d85520a9c45e4897860e0d822fbc5f7058d2226042825a8c4b3d2c2108624910f05a439e47df87b61f7a441cc611b26047c68442ad904e230415688c890fb020c04482d50cee005c0db80dd04b121ee76787dc8fdb3b3c5028e690fd921d651c8a2d097a237a042c08515a9178e27684908a5b12441b3441b8bc614b21d2c3a5075232da084c41b021121a616981b690cb0bc4320466f8cba19bc2c3485b90b60d5c1a58daa90bb195c7e1485b98b20d2462e440189fe0cd21c3c3870752100242bcca103e232aa429c391094e0f2a41cc34b006e2ef2417ccad03e6359a3e7c1f503e635922d7c7cf03e616ba150ccab076a364a0aec15d13960a844f648298d061902413c2a505620acc46c405d80ba21da395cb490e5621d4441472b8e562cda410c1c10fed048e09181251859207e0358a64901b047c2268803889631c2400c11f190e112463a47ff84be2712133c26704da25c23fcc54f0a0d1fd603581ec8a7b3d1429e8a628fe7187c14642818502087a369c0830da518963128aa48eff05d43bf45b98d1216e23f8c52f01311dee008877a8fdb002419a47bb89fa3aaa1bec37d1c910c6e4ea89af0f7626220f4c1e703d2) (ReplayFast.packedGroup 6 0x20920aac9430ff60fbc49a41538e5a05540a98c8e881b096c0d78208845f103424840dd84620374117472d99f6366c0a88caa8e571cac15882a712451cae45c82a511a51bc6068846e8d1b389c6d6468b8ee23742339c673125d081e1038d5c8d07009c7c6810480a725e44cd899900a625c2339c7fb07ea250a327c9eb13290a4e32b8292888f111c74a42f785ee21aa30ec8c104de20ea0dac1a103691836190857507b9131e72483df0aea0cca22dc4c71311036e22e845b01b5131e4ce83f7100908b6169822c879305141e4437d802e02b41be433b8676314201fc03f016910ae263842a86ab0d544aa43d9835206840c14347868e2762154c3d905220aa444045a187de27ba20dc7e511320fbc45443559322208c1f3883286a70f541b040ad815a1bc2194c32908350d1e1aa834706a631ca2b7c17302ce06da27ecf270b96168479d44c189fa320a214ce0f09810a7614e8428898337cc2188e0088fb384c6fe84351c15111e6408c6d086231d2213c9cd13ea0a444ee429d884e0a74223856e853b109c4a88dfa852f0a5c14e82a905222792215c4c110e90a5e14b8980885311f42158dff08523832263c8750972131c47545f191de12ec475403d9c8e00f22ecc8ed0fee0fbc47142938cbe199c33582928afb21a4118456f886237ba25ac4b5131d15ae4ca84cb92ee21b225ac9b113390986130825f04da243a256c3b1076e309224cc8fd126209b44284443848a104a220cedb1d7e34bc21a8d2088272a747028de9068a38021f2c8e500e620921e4c3e509690dae00f803709590d7e1d383971b9106d60d481b50fbd0ab641382ac869f17c42f98cde85ef0bdc122823919e90bde68a82371b0d0bbe012801f18610abe70d827d801e22da089c27d04a9024e17b85b680d710840d8401180d6044c008806b042a024a107c5d913bd024e34385870f7219bc57e851903ae002c3e980931235004603580110227177428286870c0e16ac0898fdf013e07ae2cc8f40813f15b424c40118022083c10a806b013e15b4571409f80d60d3c2be82af13ae027c16382c302761a1c28c86011cce0bbc00681eb1d421722157cff7013d051e75581b081e318dc2cd409f95fa2b8a008c06b069e027c008856d0d0e15f432785bf1d36275c1d286010c6a239c0dc4011813e0e4c0358687042e27e410a820f00222b441d2806f0f9e22cc0a384d680230e4c04b8f8d00523fdc04a8c451ea60044032811d0826245204fc06b0bd60d3c2be861d042a132c078856d0c9e3fdc2df89d703ae027c300859b001a12641b5863508820d7c30683c9116903c62be84cb042a083c03580f1055e057409d86730cc215ac57e8f3b051207ac00a8e2a81e315f4265821500d6085c339856f15fa3fdc28c80f107960f140eb844309a200343c2467395c601aa30ec61d00fd15b62b5856d0f6d193e3ab88288c3b09cc55589c1172518361908329091d157e04b809500221dfa295c64f13d1027e04f81f50ed9027e0fa809e899736746c98c5706a21a2a23cc11908f1129e1da8c7084c3213442c8261109511e60588c788887201c6f687ee86e31e4467e87891a0d01ae035849506e20d3c4ec437186e201ac10a824686e301ac1a7857d06e212544eb409f813e32e21b8c06b069e0dc424a8e62882705dc297437180d60d3c0148495042e15f462d8d4d1b4e37043de801f0a4a019429587468127024c26687b90f0d091e5eb89e681e3216c078809f017631641b88c3e813f3084656801f013e3272078cc5d017632e204fc52519721d1c656406d93ee01b44f6888480db09b413489fe80d701ac10a85d506cd01ae03580f11cc901ae10a806b01e20d9c1b0809f0326083c6058367042e01b204fc09f042a01ac0788247125e20bc2be83370126110c23c86270d06104c2c38f6b02fe0c1223cc33705860a1c5d684ca88870cdc2be82c70c4e040c209c9cb117a150c23c424786c20d9c605820f06ce0854035821701e201b61e5879706c219bc0368683058e12442768327088605b204fc21501e2027c0c983c5041e01ba04fc36106ce302c0ef866f042a01ac0788217048e157c10784130ce6027a209c361012619bc1b382170b0e104c4df8b5f0f2e07340068011057a3b440b88e67118611640cc8db51a0e37143968dbc848f0d9c1e583c50f2e01bc7f284a70402091a209c5870ad6207c30e84ed10ed0d7e0c58f6b0c8901ae0788367042a083c035835f082617562f18860882739943e7892e86bf0d7c1b383370796124426a8ee310c2024c79d857d0f9e22cc306435f86c20d9c6058367066e15f41af86830baa104c34684dd12f91a3639585e39dc612422eac217039a0d8442e866f06ce0cdc2ea85e30012110c12345e3834e096c43045d58afa104e3e788a30c190d7e10b81cd10ba19bc2c3856b06be01b40c9897d198e0d0c346887700d21f62036c5870ad60f14209806d10a5104e1b0866f042e21dc00484ed088606da1afc5870ad6085c0e680930cde0d9c19b857d1cca1f3c30688a3105214642e3849103ae3a7c276800d172e22d442981b680d7083c10a836106ce03c40378cc7078a01ac0c98c0b0ce601bc1e28cc703be0d7a1c0c02d1fd50d7e10b809f813e0e02035c20f0126161c4df8b5f001a004400a806b11860a2477187e2848f178c0db423d847a))) (q (ReplayFast.packedGroup 6 0x445618f5b037700dc05b874681f711647bd40cb889a14547d140a183e207d4652403b869600ea019c5110b1a007418186630b4618ac31487150e3e1c5c35d803280b700a44e2403381fa00ec0dd86ed045204c4235858d0196074c226802505d21e9c05082790a861b54019824f0a3e18ca019c03300b61a3a050c5d1059a043406581d3004a0ba437f87010dfa1be43cf819b0f1e03ec2fe80a10a3e15fc29f81fb0ad10f3e2c2881e876f161405d878c87370d441b743958392060a127c24f0f4a17f21b1c34b19990c0e2d68302855f39fc1ab82ae86b33a8c03785330f290d3601b801f06a21d0c2aa8a54866700a404c432b87b210920b1c08302c619dc39e41ff8aca07fa142c6790c8506a62ba8217050903fe0d480fe80fb0edc03e42278576089a192c50b09e10c6e0e386d2853315144d7407d83ea01f201ec03d0e05054e14c8ed8829f054c3968cb7029e340a170c3eb0e690abe61d83491865070606b83c4827b04f41bc83c109660f1c25484ae824b30f469d82e1038234d468383fd0be6049444781c1055e0d9a170c1c11a6a0abc691834d1a75070669d82af1a460e9c61e847119d200dc00f85130ac20d44292871506de29542cf83391c6e160c0e08e711f510abe61e8d3b0a16218c64d801b06ae02ec2c2874319d10a761ac832b1d520c9214bcd6106a90a4e40c8010850302ec3234271900a0fb44c94185835206840c2417d8ca20a4a0b7c6610f5a1e12068c299026902be057868d1b8902be0578db9086a36a2057ce2708623692020ceed09f201045ac816f011a1644761827080830104157817b015e082c0b789b503c6195c068411580ba041613387fe81a30234013873104ca3db42488495016a0c7c08240af9ed6206477684fb055e004410c80d1139e05f40bd864502de058c0a584f9011a009c7ab829d0026002405786710d5a198457e85cb05021eb4430829707220fa408a429d804e3d5c7b588191dda0abc008821901a202544e7817d02f6191427c80170e7e3ca427a8297053a21843ab8394853b19141f485171452367208acd9b1b2e364c6bf839b1b2903460b7808d004e017c13240419ed60abc0be817b0c8a010477684f71032009c1fe805501a23fac7ab8f6d053a0b840f18657063604541b3833286370d8c3cd8055048e17fc18d4041804e29742388f6b0d060ff40438819004e01041e740d182f6009c7f584f4808311c433b865101a2010423b43cf810e05f42388eed09f220640138f57080e2d842348115063e197c1cac7ad02bb0e441e0408d811a3b24046817d103201fc7b58273004e05745cc8c1915923884271839517dd05760ae808d103201fc7b582d505a210d47a98f9d10c22e220aec08d079e206403f851502fa19bc7b582d305a23d4c7ad80b702ba2b0c55788bb15550f3e40c807f1ed609cc5cc8c19079e2b220aecf7504e502363378f5b1ed6199432e863f103201fc16884f3016e0b4c27e889f011a0e9c0ae44fd84e620e455743e98c5e367c3168d9a87bf39047d44285925e1fec1f48934850304ec27e8284840f0f7410383de83572b1c1e240ff834e06ac14040d381a603fa3dec7bd1a891e5e10b8249178209bc309c7971479138616584e08b2718f44a744e18c2613842c94663889a198a3efc5dd129d1f1e6c88c55103236346c283a709c6350a3a5c0bb0fc50eb61dd8e5681cb085c072418d8372166c782818c847b08f44508d0685c3226c17083ad0f8d0b864cf826f12fd033e06782e08947195c2514739880e124402a40cd819a14643a5445f88be1f7a1d0c4ff09f23c1439c439d873a347c1d08d189053258410c442d885a06da413c7570c7d208e25082188fb306a409d87d8903f0d5c29a481384ae1664283480d93d22254134898e81cb249410b80e512190ec670b83b1142908a611f822888c31184020480789aa062a056c1a90159200626a86448e57023441845298a5224aa0a8c151192a25aa0a8cd0f197e05446ec45f18e5617c21f8c98f07e226721f5c21707d517c648285f113011fd64828b5b13391fbe1558bc08803279c15588da864f0c9c20044ef838e13ba294c7ef125d026e294809a8fdf0fc44a1404180820472094c129145d1f8e2c28742884b206c10f881b084910063288bf686ef029c054840106ed1e762488c13092910b622e879c82b310b40ac47d98fea08223e2c3fd07f217223dec03718ad1e5e75a8a82832b065473547919466252c48345179b2e367c21a8d92818f145c06347899b5210dc68146f3988231a462b80051899033627b80cc85270a4c237469b8a26142c2888e008c3b18746298349189d18761ab834b1b1517c615588c48b5b145434d45a1931e23444ce4575925e19a44a140e3819e15d40e0880e815b06bc07180ac89bf06ec26f42db8de60b6a2bac0cf110902fe0cb80be873b0ec41ce8d28882f105c4a24493901e16844fe422d845a124a25fca6b097e298a07fc16501fd01462f28050886710cc6d2454992ba16b40e1453d826e1f12262cddb0a4a355a23ec61d133d04160828f570de110a629e85f087c710a423e432186420f8a25cc4b9098a29fa2a2c4710a8902c60588f068213050408443298aea0ca21e1c2bb0785081e2a482068eff071c43e4771901a20023b6c68110c91d1e1a58bbc8be317c447241c38386) (q (ReplayFast.packedGroup 6 0xfe6266891a87b30fdc50742ab8bb205541558492878f12545b08054875b020408182a6874702643bd84248743171451981248707090c120812480ab316c6e08d4d070636c429286b707161e0465a871d00aa369c272856080ab01540f283ac8717006c28583570e950e0e1cb85250d6e1e0438e85611032369a1b2c789086e10ca195c16502e206da06ac0d51e610c3604186770869037e06f8b2a82eb10b40ba848680570d6c18640038056000a16dc27d0ac619c213cc13103361c0413c42a7854e206467e42a785f2341467e83a70b0a338461789cb07350a760e484fc84e3040c092425d8b6a04920a7c14f11bd094612e884c8497092c01987df0942056a125c4a100d908ce09881e10e510876361856e84230e0c2a7420588423b8c34841899b0216ea074c98b135a261c4e9821d0f8d0396138898880a303b4153800080272fec46f40118b32004400985bf01d217743e240138b323be2008c011092a00440748a87091d00467fb80110c7a085c0748599031e01440c4823308ce1f7400780150026081407282110c7a18ec24883a10bce09442a5421184220b02102c63d0c7618dc27486b3053a1f4c1e38e3880a3004456a80e90b56166431e82bd057606fc081827b051e086c2d380e506b60f2c4be8193049601440c9885680a318f42cc80e506b60f2c4be82bd00a220fc4c74051857a18f42cc80e506b60f2c4be84f0802320647fb80e90c7a18ec31b8599079614640eb800f15f214640eb800f014600342cc818f00223b8c10c88291ef61ed40288f35040a16ec3fc424b9172214447e891f01da0b6c12540e98b3203a218dc847107a09ac41d40fb86c203ec1b3429d8c7618dc27486b31349087e10081e6818f14640634159854a092a063c0331e5d027e060831a806716fc2de80330cce027c3e24033806618dc0ac817102ca3db4340854b09d20af42df80c70bb6064436781af0a9e080410f40c780660afc31b863d013e3fdc2a5815902e2059434085db12822174274829d06561cc41c583cb06ca031a195c009073d0a760b281710bb60a741eb800908110a7624284f482b33fdc04f80330a9621740ac41e590320d9a0acc63d10320f2c1b3887b05e9027e01986370b7a16fc1f4869f1fee16fc77680330c6e0fa42b688230c7a21ea019c5bd0b7e1a04019861b1de60564300818d013e1a7c4df8b4310461cc40e3832a82b33fdc0198c7f1de6186c0ac8e2d0e6226fc3e84159806604ec51186811de616fc1fc83f30d9e07942c3882280671a0436e85bd0b7e17ac2508ff71ed60f6440380330b06238448b8819002220a4751867308760e8c14e88ff101a056221dc43b0aaa12aa2c1cff71ed613ba019c6810b7e16f42508ff71ed6062c31a818d0d3e1a742778218800f001c019457f800e1a822bac0070ee915be00386cc8ad3001c368419b800e066a2afc0070ee5152e31d86370371096639f82588a871a04413453f8ff624ac1fb8942883f186c512441d883e3e5420e452f88e20ff45b045178d0e16f42df869d0b0d145601185131f4d13f609d82b9030d13d679a821889e7198418e8e48864b161419244f1840e2372275c93311350b76076813300e60b72273c5770411058e0768000807700ec0b140cd807603320c6c03b0319117e01d845e898b00ec395432b80760caa260c03b0abd036e01d80da897700ec26044b3807615ba078c03b01e112a601d89f2891300ec3aa448780761d0223bc03b0bd111ae01d87ba88d300ec4dc4451807626a206cc03b01b105b601d816c863700ec18d443580761f2a218c03b0a9510b601d8886884b00ec3f8440980761d4a1f6c03b0f0d0fae01d873c835b00ec0d64009807600221edc03b07b50fa601d859a832300ec0c842658076099210fc03b043d0f7e01d8588869b00ec2974303807613aa16bc03b09cd0b5601d8450837300ec0dc41b7807606da169c03b0f410b4601d842c853b376c6318dcd098a0ce214cc29902b2047c63e4273846e1f1a084c0151e0a171c0848390849f00ec7b680b504c908ae2e08e3e8453086c73542078296081c448883f10cd081e07680ef131907ee007822b04b1057e01d89a6824f0cdc39340bf9e6a01bc103400387762b2a000c0bf1a12146c0188e431a2602fc6848c31024e0cdc000835b1a1600e44b687790f021c843548f7f1a1a0eec2438c908003161405f8d0919f630c42858127066e0e4c68787670be63d7c3bc87810efa3914354875b1cf2000405d8c9107760efc6718d0d1a220a742a080030ab6122425d8374824f02fc06b8d08817f30c405f801f1d0e344c671840919f502fe1a88d12805f06f40af86c50d8e1af435a80bf024d009e01780270795074e1368aa08227069c08941a38a4a0f7a072cef106c102362f7812480ff16143e6403b80fe218c01d407f940a3d7201dc03b01ca0b541688aab00fe21840468ff71ea5023616982d50cd60b4416088610586164c0d1403b802200ec7ad8071140901fe16a82d11ed63d5201dc0111eb601fc7cc81d315ea2dd45c9808d1fee2c8c60c811f0075074e05b822904e503960e980111eb602dc0fd82d105aa093c555858501c9093e05b827300fe08a6287803706a20e9c52a41fb80fe07ec287827305a60b5c1a68a99155e3d840f88aa683f7143c13981f5069a2aba0e9c07f04e6) (ReplayFast.packedGroup 6 0x634176412787da0fe2089c4f70a323114176812706c2246a052c213012202947fb87df018200a418688630582044c1f580850cee019403689690865029656a80a5039e0242052c09110321f7c036807e81230ccc7678ad5065e084c10b869710320b1c16181a1014e02940548373001e0754123886106ea024442087f30b921d5a048c09108fa14aa1bac32d06e9091e56a8ee304b616ac2f287ed024e0d84123437590c208c41fe8afd0a02140c174850906c2103a1b9c0a9014a20640eb86ab09f22524284838d198e14aa199c2130052030419980c100523fdc1978213058e083418681a510c21d5c420432f90320cba1b7c39b19750cbe197807f90b601fc6568c591a8e0e2c6d5432f842600a4060832f0667075c163869709f60c34524432f8426163c1978ff712e60dc2197c58f054e085c7fb885b051e299c2c2800798ba360c6e380071b550a0656c8217132e0a041f28734865b3cbc2d58e2a85db0e7c30340b789d627c203fc2f90a26399420487171c7a02dc62e807f187d02de17c8e650a2602dc3238d51193a16141c34023804601e2170c50f0ec60cbc38b4297889232aa140c21705c1073e0088254829b053419b84cd0bba045c19680a91dc616ac2638ad500ca1dfc199414d866e12541a340eb8b0a111203cc58506dd01667fb8afc806b206401a404b810e0a5a01acdd11b3a1e6463383a70a2600d46ac80370502167c660811f086d00d601a83fb095d00d6257804b006a035a025c107095d00d619b84af006a330463380b707760efc6eb8ddf1b3a13146ac80010096047c3518721105a37541ad8ddb087e226a01acd9d18ce006c05b84bb0002130c6b98d59041a073c01b804b00de1a8c3538dd71c8a1abc176854106e601641ba8079006a1a3c1e883d302660534075842112bd130e25d80011b3a319c05b8d5900961a9c357871289772074257cc671ba20d2c28983a7016e191c6ac437f8a260dfa24bccf103e63262064c3711ef6055a01ac03501921a3a226c44d000d08fe11f8fb0852b0a54066cf05019910861678420849f1cc4127448989ea2232203c491080d11f6318850881d31714074442d8a0a17e2175c103054e08ee16e82ea819708ec06544098a2a1d8c610426b842e27f410b826a81bf11740db80df0a061f621f2c269054d0f6633f842d124d04060808e350de212420fdc21303f50eae57e8c45097500ee0208029098600ec6b54365875e0eac65b433186063d0212ec0f304b90c6e23e831b04da0cc2187c5030b2a16644b7409b8b86026a091c1230eb90b765b280ef01e6231208ac11508110a5631c85c485233cdc4c285d9083603b413682a68507019460a415786ca0a9a067c43509121912059c9950166276c1418a63019e055c0198a6703f627c441281c505223a1438386fb0d4a1f7c4dd428382ae1a04067803309a6125a0abca6b14ce154c49b40cf91ca299c0fd80b313b60a54067899513e20c3c38786c9026220940e2815701da226a095c6b30a95033e1f28936816707ec10c81c3019e17740598579041204ac2828283037104ae49b8a670d022472067c12b019e297c12981c2819f226c4dd8a6703f627c433f899504d2033c38586f91e46086c53389f10cfe209439783f507c228b41bc8a63126e0b744728c7f12390b7613482dc83f7209444d84af09fa0f64081889b0d12299c472899501da0a9c12f89bb0416257c0fd8e8d0b56067c173893703c2276c15d891c83f7265408188e5113603b4153825f1376082c4af809d059e177452f810f0d121bac0cd81310266276c53181fb0d26194c7bd8f4b07321bdc2a3822509ba0de42bd43d9904a299c2dc83d8895f299c49b84a112390ffe08183ff054d11ce18f8379095d112e1a5828087431ac42098783089a112c239841310061e0a15ac6270741058e15a816289fb137c41044a58d02129222bc1030e760a9a110c5d30a4e115a050c2210142330a1a8c4bd13350cf6136805484e3109413842218142088219dc33d0676314a19ec33d06a2363a086c10d0afd0ea6264807316050a061d4828089eb1f941fb88a889e31a2462244e58ed21d92256c1a90fde004a203c40700a912ae4a78fb307f9127e109886085ef0b8c10c423d847a0bda094c129127204a449e8551125905864538161093d129e0838360891b1e7c2ba4487895a129c614446780120ba2121c2430472358c0f98ca886df0d241d3836e8737354c1cd8c5e889335146ce838b18ad0e6e1c58dc6823304644f0401f803e0e6a190c65f089108f61c1823c843f13dc1904063801a018a033c067043d07ee00a81fa81ff067407f445f84be225209ec4d102790c9e00583268893195c22f43218a020c8206dc0db05a510be2248d371a4210bc697444992421124246443b8a16068a219c8df020610ca21bc041000110ce10382a6881f08ac24282f480c70054031867084d725ec437826b115d0b7e16f8e850a990cc6423826911ad0c063d687b10e6d08ce37286fb04650bfe2c782a685d30cc4245833481f317743654049821e103a010c2e900421a5434c868f0d5e1ae438a807901f2012417f423f86a2007c28986db1c6e1c743bc83010aaa1f32003c23f000d09c60408270885b19f433d8924884b1e4449d437b86f61c8a210c5690dd207f2204c7c3133d062e0c58c6511bd)))) (q (q (ReplayFast.packedGroup 6 0x40c028889a804b0094226411382261042065c175012d009601280ca8187030c17d42d389f20b4a17fc2bf0d0a1b72084c1090b890a8e1d783b684f30b2c13c407b854601ea119c29f04650bde2f0881285a7140c1bd42bd85a60af423541a191b601cc0444005824a33dc0028ce482e30dc464180ae822f0b8c0b88116812717b41a787e080b30684049826904be0162063c0c718fd0bc62ca8756807317ac6928d1f187234dc01c85230a1e14dc19c877907260e741da87210862325c1e682f085eb165421e41d38cea173c23d848d03a5023604682a685df10d407b42ed872608aa170c553136d034642f88a501a221fa061c0331e09001e00380c28097001c02542db800e1222127c007049d024e00380928523001c1484283800e0a0a01fc007007d02ce00380b2859b001c22b42c3800e0bda15ec007118d000e00380028557001c1554281800e0b6a072c00701c909f6003853e8083001c020426b800e1522071c00701c5092e00384de8493001c2604247800e124a115c0070ce5087e003845a8117001c0454219800e0bd210bc0070969084e003841a8423001c13e420d800e159a07bc00701ed073e003895c839b001c1aa41cb800e26120e3c0070bb1070e00381c28377001c60a41a9800e2d620d0c0070b6d064e003840a80c3001c030418d800e293a0aac00702a9061e0038f8c829b001c35f413f800e1fa209bc0070f15049e00387ae8243001c79b4095800e025204bc007012d02d600380b48233001c10c4117800e073206cc0070fcd02a60038804813f001c3fd409b800e1ff204cc0070fd5024600388348113001c40b4085800e20aa041c007106501fe003881080ef001c405406f800e209202dc0070fc9016600388088057001c3fb401f800e203a00ac007106d004e40a8007842e007c1c980070a52155400f8393000e084c06a801304d60052009c00701aa007c1c9822b00263c340418089042e084c07c858b0029004e10b80070056035400988a908fe299a015c01f0726085c00385550a51004e00f8393042e084c003852901aa23b403b80130056162c770814c8057007c1c98015820e216a009c00701aa007c1c98013184201541a58341195a00ac6574013842e007c00380d511520e4c1098e2904d20fc2003c01f0726004c014801500b6001c02c80991ac2198452280650426380c083835e802b01fc02c831f064602a40098015003e085c0e388b10cb6127c03786490aaa3072037c05900fe0c7c00a812680b30054009801f0726084c10b86130f2e02140378059024d01be041806e810b085c00f8393042600543cb80130052001c04c84ad00ca0e5c6ca407f803e0e4c253406f864e027a02cc01f0726085c124847b182e0f9c526401580b2071c00980830112007c1c984a7042e001c0838367091600541bb809b01f201bc19188b1026e064406c818709e60fa4252823d0fe901be1c68d8109fe119a00ac01f0726041c1098969027e005400940598026007c1c98213042e3e245b180070052005c032810706be12b400ac0590c09004e003807f001a005436c81c7041a007c1c9821700260684658836500de1f3c4a18ed30cd1004e03f800d002a1b640e3801f0726004c0428e390231021603f800d002a1b640e38013003e0e4c6638ed312f901fe00380850026007c1c9821309de04fc03f851b1cc9004e00f83930352084c10b8013095a01dc09f8caa810b001c106801f072602a47868f0b010a0244083897c812302a410f801f0726136427980910ae20842048c76d09b9021610680a91e163c34767801f0726084c10b81a10f9e32c41b2894307b222e418e84b70516248c48c83af1ce501fe00f83931d9a399200fc0070122084c00f807f00da02142d5407f80fe071c109801f032604fc2ee80a91e1a045c09088b080ff024403f801f042601b43ef85bf0bba096c74d8ad480ff01fc00f8091031a0686109806c831b17742f5803b006a0d5c444850505c2041c44a8d6b11050246109815b003d01fe109889e803f206403f8217000e02444a1820d003e364c0f881a51acd007e048807f042e250c00f820d03e206340d28c42831b06ec0d28d3c812302442c28dab037635420c5c0ed05fd051e15c8e250b51007e003803b1222351401a8e23003d04fe10b85a1049209a45e041278922015208cc3fd15fa0d6c2424113897212fa086c55301a900ee40c8c61006a1e6408682ef00763dac37940d58526287201dc03b0b0a00d201dc113006a310429280d518c21d1401d8c2281ab0354089c03510323184177810d80f23102067c4870315031619d8d8b1b120d1462740c3810e07341a640c183ea30aa053c47512e9029663f82bd018e1912048c58518b9010e166810c800f02940488217014e3fdc01480c10186163c109820d1d36069427d857d000e010c16085f7028611e408c82808087033c0418650800f083405381a51d3620642c780c100523fdc0528091000e092c0c085430e71001e06184fb0afa13dc1098627051e0b042fb83a30c36069c09f81430726010c06286810a862bf47108006818b127c39c400788ee23e42f5833702b60a9c0a380071ad20312053c0a70396029440c815b00fd03162c285390a161272053c0c50426029c73480a50122206403f824b093e0b04340861b0226049c1b383610fa6) (q (ReplayFast.packedGroup 6 0x1014185899880e3087c48280030aa62682021c46d035e3a7201ec0a90cf617ac10b821f039600f41bc860d016226540388309060e051409e83c90c9614ec02189a080e3085c0e5899506f20f141e08071096e134426788c5134206f4519807b12f20e647ce804384760ad201ec1cb043e00f4129894d0aca0b3c4cd82170cf617ac4ca817b130221b4327804303122684307819504ce25c42e8848d1679065610f803d03960c7c0ca40438bd600f4327886d0396087c129894d013a0c7c4cd88c5037a04cc11d819504ce010c4b8417b8396087c01e825302230b6408c403d9336072c10f83ef07ee17ac4cc817b05b214844ca8405007a241408c8f3507c20c541b484530f521d4446287110006177c4d0403d880a173c3af87610e9a1ba422a811108a6065c18a8f35007a07fc4a6417b930226644cd821f042e19ec2f5899502f6169c51989a103120f0c4628979097a160427042099342154c4824189857e0bf426a88010c2a000c77883c082f7266c4cc85eb0a42265420285cf0cf616142fa87a30e9e39b4436404f9f6200dc027414f874a053a084c5eb0b8904160e5821304d2091a07dc94d10be097c4a9408f933e04144554011920a242c12f88548007128400180cf0021000e19c8109039a0ce4779880109aa0cec18288cf02f6000c047811906c23a6c2068367041213dc7cb877680230cec19c810901f6146400840fb80ca000c0c380fb03110cee19c810910320cfc0e6433986da02947514109939e0462008c8190782019400683390a06165c1c886ef021216941608e1b00210ce600685c6864f03dc44e828081b30f8408c408b81160adc14d4099813201cc06c421584d6048206cc8490aa6085204cc0990aa60362086c10d14410be60fc8118853700541fb80f4809303cc13484750091041e1fb8090819f18f431c8107099e033c0068f050a3202dc0eb83d51fd10a4e17c8326819f041c1dc84cd09aa0ef431e836101aa003428c85c70b3212541ac8b61019e27444d5891311720a6c47d41078526003478286390c7a0ce41c68107016e0d4c10c4339870a0732149c00d1e0a146431e8343071e1b5c1c48639001a13642e383030e6215e41ca811880230a4c00842ed85260bb2025c29300950b6e14982da86670a4c231429185260a42197c29314cd02ce14980b2864f0a4c1ff4129852604a218ec29312850b7e14982de85570a4c155415f8526057a13ec29304f909ae149826a848f0a4c123422b852608aa10fc293043d022e149808a84330a4c10c42178526085a109c2930425073e14981ce839b0a4c0e641cb8526072a0e3c293038d070e14981c282ab0a4c0aa414d85260532188c29317fd0c361498af285f30a4c43c4137852604da093c293024d0b2e149898282430a4c09041198526046206cc29301b10b0e1498a7485630a4c47642a3852629ea14cc29313850a1614988a881070a4c041407f852601fa120c29311a908d6149899c842b0a4c4224207852626ca0fdc29313c506e61498962836f0a4c3eb415185261f520a4c293150504ae1498a0281eb0a4c54240e58cee0952067c0310173146474f85c68027004c494807311b102de18180cd00623d0205ac1f31af90206163889f007501f65c5820880d301a401f40798a1636aa011c02310323162011c2f9187e317462c80230082272c03c4023987e3174610802318b1014e285801b052e07d4029838b05461d246a44053852e02ec1c5858500fa353a01cc00d07f900ce3408033043e1ee40724033891611c4018803305b20afc10a81fb120a02a401c88c504960a3c039823b133221b42ce802f021e0b2c09880b90439014600685428073003434084b70c7e18641a888c4806700343ef8175091611c40068681083e1f7c2a184b709a6014c4ca4031894a00362df800d03ad004610981c703960144123400d810202dc0078031005a00a400685db0c023dec2a2829907620f2c44a400d8d02182c014803101020f2c067812b0a9618dc0068517010216f45da80110fb6122c09340118066020401480cf006204ac006854b176a21c446f800b0b7a16fc34f80b5002200b400785170d023efc08c82c304ae081c15d8149036e11843c1842b0071033e34080810b7e16f4006800f006200b401480f50c020a1428e80b7006617ac3218619084610bc0a880cf08a221c419c88df11e21d620a8c081006200a41e540f5810202dc01986810c86113c2a283b102a20f2c46f4081810218f405b803302060b74000408181ea16f42df80810d3a0d7401981c681eb03d42de85bf01021a741ae82b102a903d62de85bf01021a741ae81ca810318d405b80330d0206e41f485db0206020402a82a7099603d447440818c6a1a040dc85db016e00cc04084cb11d20ac438d40818102133c019830d02061a0431a82150b7e0fa427485bd042e090411a8310810318d43408033020616fc0dc85db07d213a405b85bd122e020418e84cb13360b746448998863b090411a82b111d20c42040c03302061a0431a81b90bb60fa427485bd0b7e020412082350e360c461888cf88103245c01980b70206240c040871b19122402186c0330c6a1a04274817582b60baa05bc1750d020c3417d84e9006602dc175430d8b7e16f41ae869d038505d64ca863705f600cc0ba42fb842a07ea0bac9f111ca) (ReplayFast.packedGroup 6 0x6400d80090c4e01f419b8d55076a0c9200cc07d066e07e464f850b0027161429a4009800e07e440c8081058e0ab401a8009193e08fc65e4009801200f42a9801304d20262004c2c7055a00d4040803d000e0064004807f004a01cc120402580fa0cdc0fc8c9f0aae14d200cc12b001309a4142400180521a7c012800900fa0cdc0fc803d03ae020416382ad1dda006401a80010082047c11b8599009e3502014c0250012080c003807d066e07e428c81d5007a0b1c02080a10e66090a012c0090ae615dc3db806c8013002410185790cce001c3e780250b2618f41118121038616c401e40258406001c16387ce801320642bc800707960732003c0290012025c0dd807d10320d8419384ed0416001a004c03707c2082c03e80a3009a02540bb816b0012009403180c0809b00dc01280a300520132031c48b0a59013640c807d06c20f040c3818d041a029405584e705d214b2020c383006a00ec000801d023e09140278d5a806f009401b85eb041601b201bc087077a206403e802906c20a0c0128041006e0f5419189cf06fa3a8c14e894902b500de0148065050601f40018025042604840e780f90416091c1318553053100960318025077a021a012c3e1018a048405183e103f22064011896900820a9c01b84710416091c1888024806f36ac6a38079079d009603e8023066e07e4289837f0e2a1c5c38c8e371c7a39e405e8d51006e01342cf81d90bf6009433640bd85923ec46a485410d6e16142e6851f0106156c05e85df1f3e1c1c314855e818b028c03e8063012a0f84014848b064e05dc0b5800901830cd427b8e9a812b20641b040638146206403186670cb215e404a879d11ee01040ab8a2d078201940b78282812b3fdc3034063903201f4020802900c60a0404a83c100063fdc1b8891d065d02960c3818d041a227433840a383ca01f640c8069068e082c086807d0432028c0d080a5029a049a051c4d5034101f610c812713ce273c1f08eb701aa043419c80510cf6286c20088db02663bf425e8a0e80d32cb4028c0d701ca01a4028804101823fdc07b83fd023200a457e8281030202cc1d08bc7063101460728347014601a403e8051018203940a6827b01fe00f2051c13701c901f6034811901ca273c09b405180d2030408c80f701ca3bb47b584f715fa014403e85ae80a33bb427c803d1ed607b476185051d92014416382d5065611846d0841304720312034c0c101ee039434482e300d2035c7b5802d0eae13c426681b504c901a606b8069018203dc34480e51fee1464733800f028a028c7ef8e2b065a16bc13f81dd07b62a4a0a2c03d01ca03fe157861d046e216a034c0f701821a2430385d709e21d5c1fe82e301ca082c01e80690642083c0da846501fe063c177885b028705040928239191a07cc6754141848a09ca034c0691b41030606b80e501ee03044da803101161e62060c0e50282035c3cc8143018207d41b141438f320d5c0fa83491849050607b81411fee0ff20a0c48f01ca206442d80f7150e056a094c23d0079041e01e82a50566280203ec9cf00f903de0728107029103a6030862281cb287c086800d0955032e08c81f90a4a076a05ac0d71c9902b61fe83f30661029e05a8cde810f0194014809480bb029c44a404b80523fdc02e8afd010e012c04a408781b23fdc02e8afd0eae0b94278820b0302072440c804105f60c6420e888b057901a6221878280bf06ac1b083d700d1017624880d900523fdc03080411032060417280dd00be12840438459015a017401e825f04da26f44e48771056902b640c804100c20dc46d0836101d1021e06c80291fee01840208819039206040eb82e501ba017c06580870ca210d427c81690a7a02b4004846f0cbe12c40ae40cb8302128440c80410492032c22e80f680bf12840e48819008239ac0728257010e017c032865f0cce3b440d680f7863204a206ec5e31f2d03660e4803d008201840f186570caa00a40eb8ff7041613ec11e81a508d2037402f86ca80c3050415c80f700c200a40a1406182820ae4030821103523fdc34486530eae2bf4116828c80c3050403082b904220eca054c0a9092102c6136894480c3050401481d709f60ae40dd805f00c20b8c14181451032036415d80b105a20e6424884db1dc60c6448e8292828b07940a082b90576125440c80b1068e04320a0c141027616a41058655034a0a2a0a0c211035200a42ac80610516197c32a861f05ce067c12d823081b303642e2413d850a154c456411b8aa60ac206cc6850576186c32080c705763ab40ce81a91d4902c62e2827081530de418f831307ba105444b835c814f0a141fa805a80f7133c1098f1f00f500fe72c85e702363d0c24a84b31b7e00fa03dc37911261c942678fbf028211cc7bd4043801a1c9201ec235007a267c0218033041101c60f58504808700f44cf8043043e1a24305803907fa175c18b404381621c3c021870500e2231401e899f016626040e5821f042e0da41bc899b02c212f44d0849b006601ea021c0a9007a267c059807105ba21b405887070dca1c2c3a686bd0e1e23144c081c505921efc3e081cb043e0f844a68565013a1dbc02189990ad6043c05382211ca6066c1318047008a3cb409689c6816301c44628981007a267c4538e8b13420a3c0184071839601c406c407b8806))) (q (ReplayFast.packedGroup 6 0x167a009c0131ed6005a001c00307c20552009c00f002604640818001007a055449b83e10b6a000c4a34017801e004c7b687310002006400b80110bba00b412c4017802e0c7200cc001063a232400b40138206004c1c081468027003c00082ed0e62082c0098491020612840078001084a171418e803d002e098424c8e6b0f663fac01f8026802f16146e3401382063db4398800f136a3b2400985dd04b20004013822a8027040c4da8ec905f6003c000802d10323dac7ab8011015d003e24a85eb00a209f2005c07d02310026484884e800f00041d68001119200343ef80108003005408c81f9000e002c000800f0012008c00980250176064a009c3371972327465d850d0025003e000800b002a003c3ef8174801f0054005800f051e002c00a8025000206fc08c801b000e0cdc238803d002e077c0fb86df0dc61b8435e86c90e1a01b416f801d14c2234a00bc119139e0a42007c5f10031000600a800f001a1244771800b00660464000801b000e206414a88610055003e0058015058e0ab400c400b8036005408c8007066e00ec01b82a700161464199800f007a20642e285c901660c0c07984450406142c026400f8016146401d82c48017006c00a803700460464003800b003e0cdc00780450076046426880e1025205e400b89cf04463b1c0e181cf017609ac2d980cb1971005e100820301be0f7a007c01b002a00dc15380230232001c00780b306de10e46dd8d4b071632ca007c0370016101c00b8015006e0464003803b001d00de00a81190076006c0fc8337007a00dc02085190186089417b815a806f046401d815b005f3b8c21684911fea07ac2ee8afd0819006e00a8119000e3dac016801b005e00dc0b3817302fe0e040248757051200f413280670486028201bc02f002a0464003801b001600dc082402f805e005408c80070036002c021804590320f2a021c17f052d00be00d80150076041a00dc02d002a3dac00d80190086046400d8007001235ac00c82770a6600ba021c0150062128c0808491063e0aaa00dcd6b005a046416380d30582006c79c4019804a0062019c11900020b1c31d80cc803304640038019195500760118cbb19723274288801c805f136c2148cb703ea009200ec11903f2032c027801d011900ae1e5814e802b00bc0028337005601142f582fb008600cc00a88ad13ca01cc077806105d600f4081825f183e322c21d8c98806700c4019800d0fbe0aec17589a304be21fa025c2bb0061010e022820b005e00140218967001a1f7c07d82ea808700ac022824b005e012c002804700860bac04e8015006600343ef825f00ed011e456829f00b60a1402e813500f62292021c1e1053e010c326856504f2043c161404383c204c414f81fd08421b9c0858ebd0dfa095410d8274805700bc025800511de00ac46682bb00621242015c005056200ac10588bf1e4a1b9c37e81e1005e23bc342855511be0114019804302a623aa017c0050236092c017804580961242017c20b00960cdc23885eb05f6154c26482b70586020c0a881b703720a1403983a9059e0274077802f021e1b04363821d008e011411986e1026604b409781fb03ee0a8c347806103be1de43128fc90a723b2424b404b800a012c158802b07ea237c0e38017863e1f24169847906520d8418383090a0e05f420c80168097122c025805d00b60a14105885f00b2226418f80a9017e22942a988ad00be21fc14f813480bf0f0c15d80b880b30a141f7805a809700141758ee30916099c0474049800a175200fc01f00b5003e10a836e801700ec1654005841601a4002804b039200ec4da81e30cae002c0c1802d0092093a005c1a7027204ec12d81e7022a1f3a002c2b9000a082c0f440058416002c01e804b007620640028051001e09b408682850a621c24053400f80a2088c42d824c800b002c40c869b007a012c0a58337001e05fc00281431d8e008c111882f054e112c07e8ca6809b3b1c011882f1cca0daa024c819045d001615c8f971dc60014248400f800a0ae406e800f0096072412a81af0f2600b4132400f80960014005803b10320ae408a8223074a0f2c0cc4005866e2064005803d05720b9402581c9007617ac2dc8afd0c0e194c3ab82fb0bae3e5c0028171001e059401683ab1eda0644180805f088e0f8c34d805d04be044c0d186170ab9003e0c280db0631001601e8ec9000a0174079825d054e049412f8239136e0ebc6464005872613442548441186e339c0d884e302820012005c03d05ca012c01d820b1ed6206473385190016003c02485c50b7201c47bd811d02be0bec19882f506a63ed4026816d00be135a026c3cb019221c422f82e1040d012601d810900a100ee01d84a1023100ee03e800307c2073400184d510320f0201bcf3506b60f2a014c0030c11007e041811900fa007c01b848b016600a40424037803e19fc238809104de0bcc385806f092200f437a801f012209bc07180f30b6218840ac822900ed00a6024803c804b0094014807300b500a64218025805201cc01282cc8053009401180bb0055009608c80010012006401e82c1004a097c134861b00e6232c3e8831a804b04fc02c80f10fbd006e100802d022e0b5a00cc03b000e00d400c801b00fa0cdc0fc850b1032009403a80cb009e1a2c7b58882804b206400380350076) (q (ReplayFast.packedGroup 5 0x1c002c01503c9000e0008009000a000c25080f480130004002800309420fdc5104005800a001c02885eb007a0024142830d067900262a980068007000c00340058002001c0028002800f027c0008009001a001c015800b00390026000800d000e00ac00e800908e200044a289470036128445c400d8012003401c8946801b0004003802b003a002401e801305f603cc153825f128e0034485400980120044313801f00160004313803d0026058c45c81e301d2036432b881b0b8a04a412d8f968023000400489b51172189c01e801f02c6004c7b583fc801300243248001063a00ac2b282cf0c4e007c01e800905ca2514008801b1dc622e42d48416802300044a2893f0036074c45c86110b522462005c649007a02c402a400980020b9431380ad00020bec01e801308e2189c00f825d01e601c40088018800f0c741fb892a8007009c46d83f7056100060008819005900060058003006600040048ff70b8a001c014822a8013002c4648819002604a410281b1126d000e01e88190016004c17c8033066e122c000803100423fdc30181eb1e8201c405b82f10012005c14380028043010401089368013002447a8250804301ac094400d801a1f7a001c2a7000603cc0104003854e109c150800280430aa40124003804635943de80031956220c0e880ed01ce015c0104025804600d40018053195500760fc8024802f080c00e4003804600d41508d930f7a005a000c02f023207940008003000d00be40c811903ca004c000831d006e122c0178937002208ac0aa80eb1d6e107201bc1e5000220644398154806709f4005c001001500b61a38367001624aa013c819004e00041b3402b84160072013c02700a200ac16d852f003500ae093807d0016086401581ef00a217ac016863d1ed612541e382db024607c4272402d8432052c06b83c105060f2a015c061044e0f0c06781c0804f043403e801d013a01440a583f701160a6c0158027046618443d581b3065d00ae00580610296049c05a8218804f27541fb81fa804b007c313801d00ba0a1442a80271086011c012804b10fd009e02d82ff09aa00f411380d0804b0174313801d008e21fc15d8061044e0f0c067830f1de20f1200fc13d10a900760888959004a257c00e801f12ce25941e1885f018e120400d88be804b217c00e896711e606e404d802507ee256a012c01d003e259425088bf004a00f413680ed1ed60a9a012c957094222fc14f8015003a007c4b2876b0136128445f8073003a007c4b2803d04da062c049401f8bd6259c00688f300a200541fe401d91e6154c0dc401b807a03b4136801980aa004c15340178a16) (ReplayFast.packedGroup 1 0x1000e0014007800700a2000c004805500b6120c0444009800e0144001803d04da016a001c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23275 : (runProg 6 (evenMask 217) (s23275,get4 s23275 0) p23275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h54 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s23275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4815 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1158 88),(R (R Z5749 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u40 Z2056 40) u48 48),Z6671,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z3100,(R Z7767 u116 116),Z3100,Z3100⟩⟩,⟨⟨Z273,(R Z5001 u76 76),Z273,Z273⟩,⟨Z1481,Z5868,Z1481,Z1481⟩,⟨Z2258,(R Z6873 u68 68),Z2258,Z2258⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5334 u86 86) u90 90),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1735,(R Z6108 u83 83),Z1735,Z1735⟩,⟨(R u113 Z2531 113),(R Z7113 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3595⟩,⟨⟨Z717,(R (R (R Z5538 u48 48) u90 90) u112 112),Z717,Z717⟩,⟨Z1906,(R Z6455 u92 92),Z1906,Z1906⟩,⟨(R u54 (R u40 Z2862 40) 54),(R Z7573 u92 92),(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1254,(R (R Z5785 u48 48) u112 112),Z1254,Z1254⟩,⟨(R Z2133 u106 106),(R (R Z6719 u68 68) u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z5041 u76 76) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1509,(R Z5960 u68 68),Z1509,Z1509⟩,⟨Z2326,(R Z6934 u92 92),Z2326,Z2326⟩,Z3327⟩,⟨⟨Z580,(R (R Z5366 u86 86) u106 106),Z580,Z580⟩,⟨Z1797,Z6156,Z1797,Z1797⟩,⟨(R u49 Z2596 49),(R Z7134 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3642⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u54 Z1932 54),Z6495,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2956 113),(R Z7643 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4913 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1300,Z5816,Z1300,Z1300⟩,⟨Z2150,(R (R Z6768 u68 68) u83 83),Z2150,Z2150⟩,(R Z3225 u118 118)⟩,⟨⟨(R u88 Z382 88),(R Z5104 u90 90),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6016 u68 68),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2357,(R Z6989 u116 116),Z2357,Z2357⟩,Z3451⟩,⟨⟨(R u79 Z657 79),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1825 40),(R Z6272 u83 83),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z7321 u83 83),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3697⟩,⟨⟨(R u15 Z763 15),(R (R Z5643 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6556,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z3012 u106 106),(R (R Z7679 u92 92) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R (R Z4407 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4966 u76 76) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1398,(R Z5841 u106 106),Z1398,Z1398⟩,⟨Z2224,(R Z6829 u68 68),Z2224,Z2224⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z452 65),Z5164,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1631 u24 24),Z6064,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7056 u83 83) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3531⟩,⟨⟨Z697,(R (R Z5495 u48 48) u112 112),Z697,Z697⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6336,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u54 Z2778 54),(R Z7387 u83 83),(R u54 Z2778 54),(R u54 Z2778 54)⟩,Z3738⟩,⟨⟨Z1025,Z5700,Z1025,Z1025⟩,⟨(R Z2027 u104 104),Z6600,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),(R Z7731 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4744 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1181 u83 83),(R (R Z5764 u48 48) u112 112),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2102,(R Z6679 u116 116),Z2102,Z2102⟩,⟨(R (R Z3121 u92 92) u116 116),Z7836,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z284,(R Z5011 u76 76),Z284,Z284⟩,⟨Z1496,Z5883,Z1496,Z1496⟩,⟨(R Z2268 u48 48),(R (R Z6882 u68 68) u116 116),(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z5341 u86 86),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1751,Z6128,Z1751,Z1751⟩,⟨Z2541,Z7118,Z2541,Z2541⟩,Z3615⟩,⟨⟨Z721,(R (R (R Z5547 u48 48) u90 90) u112 112),Z721,Z721⟩,⟨Z1918,(R Z6470 u92 92),Z1918,Z1918⟩,⟨Z2912,Z7588,Z2912,Z2912⟩,Z3813⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4889,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1260,Z5795,Z1260,Z1260⟩,⟨Z2138,(R Z6727 u68 68),Z2138,Z2138⟩,(R u54 Z3182 54)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1513,(R Z5980 u68 68),Z1513,Z1513⟩,⟨Z2338,Z6960,Z2338,Z2338⟩,Z3357⟩,⟨⟨Z588,(R Z5372 u86 86),Z588,Z588⟩,⟨Z1808,Z6167,Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z7148,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3649⟩,⟨⟨(R u79 Z748 79),(R (R Z5604 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1937 40),(R Z6524 u116 116),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2966,(R Z7648 u92 92),Z2966,Z2966⟩,Z3868⟩⟩,⟨⟨⟨Z159,(R Z4920 u76 76),Z159,Z159⟩,⟨(R Z1310 u18 18),(R Z5820 u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2154,(R Z6788 u68 68),Z2154,Z2154⟩,(R u63 Z3233 63)⟩,⟨⟨(R u1 Z408 1),(R Z5114 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2367,Z6996,Z2367,Z2367⟩,Z3456⟩,⟨⟨Z669,(R Z5416 u86 86),Z669,Z669⟩,⟨(R u40 Z1830 40),(R Z6290 u83 83),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2739 113),(R (R Z7335 u83 83) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3710⟩,⟨⟨(R u79 Z787 79),Z5652,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1975 u118 118),Z6566,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7689,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4621 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4971 u76 76) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1406,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1406,Z1406⟩,⟨Z2237,(R Z6838 u68 68),Z2237,Z2237⟩,(R u127 Z3258 127)⟩,⟨⟨Z463,(R (R Z5179 u48 48) u112 112),Z463,Z463⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6079,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7067 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3540⟩,⟨⟨Z705,(R Z5510 u90 90),Z705,Z705⟩,⟨Z1871,Z6408,Z1871,Z1871⟩,⟨Z2829,(R Z7426 u92 92),Z2829,Z2829⟩,Z3745⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R (R Z5721 u48 48) u112 112),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u40 Z2034 40),Z6615,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3068,Z7740,Z3068,Z3068⟩,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4856,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1216 88),(R Z5771 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2108,(R Z6691 u116 116),Z2108,Z2108⟩,⟨(R u63 Z3128 63),Z7845,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5022 u76 76) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1501,Z5935,Z1501,Z1501⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6890,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3318⟩,⟨⟨(R u15 Z531 15),(R Z5352 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1762 u106 106),Z6135,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u54 (R u49 Z2546 49) 54),Z7124,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3619⟩,⟨⟨(R u15 Z730 15),(R Z5558 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,(R Z6480 u92 92),Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z7631 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4895,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5800 u106 106),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2142,(R Z6737 u68 68),Z2142,Z2142⟩,(R u54 Z3197 54)⟩,⟨⟨(R u79 Z344 79),(R (R Z5074 u86 86) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1517,(R Z5990 u68 68),Z1517,Z1517⟩,⟨Z2344,(R Z6974 u92 92),Z2344,Z2344⟩,Z3378⟩,⟨⟨(R u15 Z621 15),(R Z5388 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1814,(R Z6244 u83 83),Z1814,Z1814⟩,⟨Z2664,Z7162,Z2664,Z2664⟩,Z3665⟩,⟨⟨(R u79 Z752 79),(R (R Z5621 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u54 Z1941 54),Z6538,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2981,(R Z7662 u92 92),Z2981,Z2981⟩,Z3880⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4943 u76 76) u86 86),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1364,(R (R Z5828 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2191,(R Z6809 u68 68),Z2191,Z2191⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z434 65),Z5139,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6032,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2383,Z7011,Z2383,Z2383⟩,Z3464⟩,⟨⟨Z689,Z5432,Z689,Z689⟩,⟨Z1834,Z6308,Z1834,Z1834⟩,⟨(R u54 Z2767 54),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u54 Z2767 54),(R u54 Z2767 54)⟩,Z3724⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5661,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1980 40),Z6579,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3025 63),(R Z7694 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4680 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z4977 u76 76) u90 90),Z247,Z247⟩,⟨Z1447,(R (R Z5853 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2242,(R Z6844 u68 68),Z2242,Z2242⟩,(R u127 Z3263 127)⟩,⟨⟨Z474,(R Z5314 u86 86),Z474,Z474⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6087,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),(R Z7079 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3563⟩,⟨⟨Z709,(R (R (R Z5517 u48 48) u90 90) u112 112),Z709,Z709⟩,⟨Z1893,Z6431,Z1893,Z1893⟩,⟨(R u127 Z2846 127),Z7439,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3765⟩,⟨⟨(R u54 Z1085 54),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R u40 Z2042 40),Z6627,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3087,Z7755,Z3087,Z3087⟩,(R Z4761 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4868,Z35,Z35⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5775 u48 48) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2125,(R Z6706 u116 116),Z2125,Z2125⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z298 u86 86),(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1505,(R Z5954 u68 68),Z1505,Z1505⟩,⟨Z2300,(R Z6898 u116 116),Z2300,Z2300⟩,Z3323⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1787,Z6147,Z1787,Z1787⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7129,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3635⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 Z1928 40),(R Z6490 u92 92),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2947 113),(R Z7638 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4905 u76 76) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1292,(R (R Z5807 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2146,(R Z6744 u68 68),Z2146,Z2146⟩,Z3215⟩,⟨⟨(R u40 Z360 40),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1529,(R Z6007 u68 68),Z1529,Z1529⟩,⟨Z2353,(R (R Z6979 u92 92) u116 116),Z2353,Z2353⟩,Z3417⟩,⟨⟨(R u79 Z646 79),(R (R Z5400 u86 86) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1819 40),(R Z6255 u83 83),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2672 u20 20),Z7169,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3691⟩,⟨⟨(R u79 Z757 79),(R (R Z5628 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1955,Z6548,Z1955,Z1955⟩,⟨Z2989,(R Z7674 u92 92),Z2989,Z2989⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4950 u76 76) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1390 u92 92),(R (R Z5833 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2217,(R (R Z6819 u68 68) u92 92),Z2217,Z2217⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z446 65),Z5147,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1606,(R Z6056 u92 92),Z1606,Z1606⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7028 u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3503⟩,⟨⟨Z693,(R (R Z5460 u48 48) u112 112),Z693,Z693⟩,⟨Z1838,Z6316,Z1838,Z1838⟩,⟨(R u54 Z2773 54),(R (R Z7350 u83 83) u116 116),(R u54 Z2773 54),(R u54 Z2773 54)⟩,Z3729⟩,⟨⟨(R Z938 u20 20),Z5679,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2019,Z6587,Z2019,Z2019⟩,⟨(R u127 Z3049 127),Z7723,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z269,(R Z4988 u76 76),Z269,Z269⟩,⟨Z1471,(R (R Z5859 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2251,(R (R Z6853 u68 68) u116 116),Z2251,Z2251⟩,(R u63 Z3268 63)⟩,⟨⟨Z481,(R (R Z5329 u86 86) u90 90),Z481,Z481⟩,⟨Z1712,(R Z6092 u116 116),Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z7102,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3575⟩,⟨⟨Z713,(R (R (R Z5528 u48 48) u90 90) u112 112),Z713,Z713⟩,⟨Z1899,(R Z6440 u116 116),Z1899,Z1899⟩,⟨(R u127 Z2852 127),(R Z7450 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3793⟩,⟨⟨Z1129,(R (R Z5743 u48 48) u112 112),Z1129,Z1129⟩,⟨(R (R u40 Z2051 40) u48 48),Z6659,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z3094,(R Z7760 u116 116),Z3094,Z3094⟩,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4819 u90 90) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1159 88),Z5751,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,Z6672,Z2083,Z2083⟩,⟨Z3109,(R Z7788 u116 116),Z3109,Z3109⟩⟩,⟨⟨Z275,(R Z5003 u76 76),Z275,Z275⟩,⟨Z1491,(R (R Z5869 u48 48) u112 112),Z1491,Z1491⟩,⟨Z2262,(R Z6874 u68 68),Z2262,Z2262⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z5335 u86 86) u90 90),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1736,Z6112,Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R Z7114 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3596⟩,⟨⟨Z718,(R Z5540 u90 90),Z718,Z718⟩,⟨Z1911,(R Z6456 u92 92),Z1911,Z1911⟩,⟨(R u54 Z2870 54),(R (R Z7575 u92 92) u116 116),(R u54 Z2870 54),(R u54 Z2870 54)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4879 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1256,Z5786,Z1256,Z1256⟩,⟨(R Z2134 u106 106),(R Z6720 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1510,(R (R Z5966 u68 68) u83 83),Z1510,Z1510⟩,⟨Z2327,Z6941,Z2327,Z2327⟩,Z3351⟩,⟨⟨Z581,(R (R (R Z5369 u48 48) u86 86) u112 112),Z581,Z581⟩,⟨Z1798,(R Z6158 u116 116),Z1798,Z1798⟩,⟨(R u49 Z2597 49),Z7136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3644⟩,⟨⟨(R u79 Z745 79),(R (R Z5594 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u54 Z1934 54),Z6515,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2958 113),(R Z7644 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1301,(R Z5817 u106 106),Z1301,Z1301⟩,⟨Z2151,(R (R Z6781 u68 68) u92 92),Z2151,Z2151⟩,(R Z3227 u118 118)⟩,⟨⟨(R u88 Z393 88),(R Z5106 u90 90),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z6018 u68 68) u116 116),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2358,Z6991,Z2358,Z2358⟩,Z3452⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1826,(R Z6276 u83 83),Z1826,Z1826⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z7331 u83 83),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3699⟩,⟨⟨(R u15 Z764 15),(R (R Z5647 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1972 u104 104),(R Z6558 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3013 u90 90),(R Z7681 u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4423⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4967 u76 76) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1400,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1400,Z1400⟩,⟨Z2229,(R Z6834 u68 68),Z2229,Z2229⟩,(R u127 Z3255 127)⟩,⟨⟨Z455,(R (R Z5168 u48 48) u112 112),Z455,Z455⟩,⟨(R u88 Z1646 88),Z6067,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7057 u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3533⟩,⟨⟨Z702,(R (R Z5503 u48 48) u112 112),Z702,Z702⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6340 u116 116),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u54 Z2779 54),Z7412,(R u54 Z2779 54),(R u54 Z2779 54)⟩,Z3739⟩,⟨⟨Z1048,(R (R Z5702 u48 48) u112 112),Z1048,Z1048⟩,⟨(R Z2028 u104 104),Z6607,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3061 127),Z7736,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4834 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5765,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2104,(R Z6680 u116 116),Z2104,Z2104⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7837 u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z286,(R (R Z5014 u76 76) u106 106),Z286,Z286⟩,⟨Z1497,Z5903,Z1497,Z1497⟩,⟨Z2276,(R Z6885 u83 83),Z2276,Z2276⟩,(R u127 Z3299 127)⟩,⟨⟨Z512,(R (R (R Z5348 u48 48) u86 86) u112 112),Z512,Z512⟩,⟨(R Z1759 u106 106),Z6130,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u54 (R u49 Z2542 49) 54),Z7119,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3616⟩,⟨⟨Z722,(R Z5550 u90 90),Z722,Z722⟩,⟨Z1919,(R Z6472 u92 92),Z1919,Z1919⟩,⟨(R u49 Z2920 49),(R Z7594 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4890 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1273,(R Z5797 u106 106),Z1273,Z1273⟩,⟨Z2139,(R (R Z6728 u68 68) u116 116),Z2139,Z2139⟩,(R u54 Z3188 54)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1514,(R (R Z5982 u68 68) u92 92),Z1514,Z1514⟩,⟨Z2340,(R Z6971 u92 92),Z2340,Z2340⟩,Z3359⟩,⟨⟨Z590,(R (R (R Z5378 u48 48) u86 86) u112 112),Z590,Z590⟩,⟨Z1809,Z6168,Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z7158,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3651⟩,⟨⟨(R u79 Z749 79),Z5606,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u54 (R u40 Z1938 40) 54),Z6531,(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨Z2968,(R (R Z7649 u92 92) u116 116),Z2968,Z2968⟩,Z3873⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4938 u76 76) u86 86) u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1311,Z5823,Z1311,Z1311⟩,⟨Z2155,(R (R Z6790 u68 68) u116 116),Z2155,Z2155⟩,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z414 1),Z5116,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6027 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2369 u48 48),Z6997,(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3458⟩,⟨⟨Z671,(R Z5417 u86 86),Z671,Z671⟩,⟨(R u40 Z1831 40),(R Z6291 u83 83),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2743 113),(R (R Z7337 u83 83) u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3718⟩,⟨⟨(R u79 Z792 79),Z5654,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6567,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7691,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R (R Z4636 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z4972 u76 76) u90 90) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1407,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1407,Z1407⟩,⟨Z2238,(R Z6839 u68 68),Z2238,Z2238⟩,(R u127 Z3259 127)⟩,⟨⟨Z466,(R (R Z5183 u48 48) u112 112),Z466,Z466⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6080,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7069,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3542⟩,⟨⟨Z706,(R (R Z5514 u90 90) u106 106),Z706,Z706⟩,⟨Z1873,Z6410,Z1873,Z1873⟩,⟨(R u127 Z2834 127),(R Z7429 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3746⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z5723,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u40 Z2036 40),(R Z6619 u116 116),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3071,Z7743,Z3071,Z3071⟩,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4857,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5772 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2109,(R Z6692 u116 116),Z2109,Z2109⟩,⟨(R u63 Z3140 63),(R Z7850 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z295,(R Z5024 u76 76),Z295,Z295⟩,⟨Z1502,(R Z5942 u116 116),Z1502,Z1502⟩,⟨(R (R Z2293 u76 76) u112 112),Z6891,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3320⟩,⟨⟨(R u79 Z550 79),(R Z5353 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1763 u106 106),Z6136,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u54 (R u49 Z2547 49) 54),(R Z7125 u116 116),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3620⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1924,(R (R Z6482 u92 92) u116 116),Z1924,Z1924⟩,⟨(R u113 Z2940 113),(R Z7633 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4898 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5801 u106 106),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2143,(R Z6738 u68 68),Z2143,Z2143⟩,Z3200⟩,⟨⟨(R u79 Z346 79),(R Z5077 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1518,(R Z5991 u68 68),Z1518,Z1518⟩,⟨Z2345,(R Z6976 u92 92),Z2345,Z2345⟩,Z3380⟩,⟨⟨(R u15 Z622 15),(R Z5389 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1815,(R (R Z6246 u83 83) u92 92),Z1815,Z1815⟩,⟨Z2668,Z7163,Z2668,Z2668⟩,Z3668⟩,⟨⟨(R u79 Z753 79),Z5622,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1942,Z6539,Z1942,Z1942⟩,⟨Z2982,(R Z7663 u92 92),Z2982,Z2982⟩,Z3881⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z4945 u76 76) u86 86) u106 106),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1366,Z5829,Z1366,Z1366⟩,⟨Z2210,(R (R Z6815 u68 68) u116 116),Z2210,Z2210⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5144 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6040 u83 83),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2384,Z7012,Z2384,Z2384⟩,Z3465⟩,⟨⟨Z690,(R (R Z5439 u48 48) u112 112),Z690,Z690⟩,⟨(R u40 Z1835 40),Z6310,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u54 Z2768 54),(R (R Z7342 u83 83) u92 92),(R u54 Z2768 54),(R u54 Z2768 54)⟩,Z3725⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5665 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1981 40),Z6580,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3035 63),Z7696,(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z4696 u48 48) u112 112)⟩⟩,⟨⟨⟨Z261,(R Z4980 u76 76),Z261,Z261⟩,⟨Z1452,Z5854,Z1452,Z1452⟩,⟨Z2245,(R (R Z6845 u68 68) u116 116),Z2245,Z2245⟩,Z3264⟩,⟨⟨Z475,(R (R (R Z5323 u48 48) u86 86) u112 112),Z475,Z475⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6088,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2518 49),(R Z7095 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3564⟩,⟨⟨Z710,(R Z5518 u90 90),Z710,Z710⟩,⟨Z1894,Z6436,Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z7441 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3767⟩,⟨⟨(R u54 Z1086 54),(R Z5736 u106 106),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u40 Z2043 40),Z6628,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3091,(R Z7756 u116 116),Z3091,Z3091⟩,Z4762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4872 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1235,(R (R Z5779 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2128,(R Z6707 u116 116),Z2128,Z2128⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z299 u86 86),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1506,(R Z5955 u68 68),Z1506,Z1506⟩,⟨Z2317,Z6900,Z2317,Z2317⟩,Z3324⟩,⟨⟨(R u79 Z557 79),(R Z5361 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1788,Z6148,Z1788,Z1788⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7131,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3637⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1929,(R Z6491 u92 92),Z1929,Z1929⟩,⟨(R u113 Z2952 113),(R Z7639 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4907 u76 76) u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1294,(R (R Z5811 u48 48) u112 112),Z1294,Z1294⟩,⟨Z2147,(R (R Z6745 u68 68) u116 116),Z2147,Z2147⟩,Z3216⟩,⟨⟨(R u40 Z366 40),(R Z5086 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1530,(R Z6008 u68 68),Z1530,Z1530⟩,⟨Z2354,(R Z6981 u92 92),Z2354,Z2354⟩,Z3420⟩,⟨⟨(R u79 Z647 79),(R (R Z5401 u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1821,(R Z6256 u83 83),Z1821,Z1821⟩,⟨(R Z2673 u20 20),(R Z7171 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3692⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1957,Z6551,Z1957,Z1957⟩,⟨Z2990,(R (R Z7675 u92 92) u116 116),Z2990,Z2990⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4953 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5834 u48 48) u112 112),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2218,(R (R Z6824 u68 68) u92 92),Z2218,Z2218⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5153 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1627 u24 24),Z6060,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7030,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3505⟩,⟨⟨Z694,(R (R Z5469 u48 48) u112 112),Z694,Z694⟩,⟨Z1846,Z6328,Z1846,Z1846⟩,⟨(R u54 Z2774 54),(R Z7352 u83 83),(R u54 Z2774 54),(R u54 Z2774 54)⟩,Z3730⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5689 u48 48) u106 106) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2022,(R Z6591 u116 116),Z2022,Z2022⟩,⟨(R u127 Z3050 127),(R Z7724 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨Z270,(R Z4989 u76 76),Z270,Z270⟩,⟨Z1478,(R (R Z5863 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2252,(R Z6855 u68 68),Z2252,Z2252⟩,(R u63 Z3269 63)⟩,⟨⟨Z483,(R (R Z5330 u86 86) u90 90),Z483,Z483⟩,⟨Z1723,Z6099,Z1723,Z1723⟩,⟨(R u113 Z2527 113),(R Z7107 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3589⟩,⟨⟨Z714,(R Z5531 u90 90),Z714,Z714⟩,⟨Z1900,Z6448,Z1900,Z1900⟩,⟨Z2855,(R Z7458 u116 116),Z2855,Z2855⟩,Z3794⟩,⟨⟨Z1148,Z5746,Z1148,Z1148⟩,⟨(R (R u40 Z2052 40) u48 48),Z6660,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3095,Z7762,Z3095,Z3095⟩,(R (R (R Z4795 u48 48) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4822 u48 48) u90 90) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1165 88),(R Z5754 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2084,Z6675,Z2084,Z2084⟩,⟨(R Z3118 u116 116),(R Z7795 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z277,(R (R (R Z5008 u48 48) u76 76) u112 112),Z277,Z277⟩,⟨Z1494,(R (R Z5870 u48 48) u112 112),Z1494,Z1494⟩,⟨(R Z2263 u48 48),(R (R Z6875 u68 68) u116 116),(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1737,(R Z6123 u92 92),Z1737,Z1737⟩,⟨(R u113 Z2537 113),(R (R Z7115 u92 92) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3613⟩,⟨⟨Z719,(R Z5541 u90 90),Z719,Z719⟩,⟨Z1912,(R Z6459 u92 92),Z1912,Z1912⟩,⟨(R u54 (R u40 Z2871 40) 54),(R Z7577 u92 92),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1257,Z5788,Z1257,Z1257⟩,⟨Z2135,(R Z6721 u68 68),Z2135,Z2135⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1511,(R (R Z5968 u68 68) u83 83),Z1511,Z1511⟩,⟨Z2329,Z6945,Z2329,Z2329⟩,Z3352⟩,⟨⟨Z585,(R Z5370 u86 86),Z585,Z585⟩,⟨Z1799,(R Z6159 u116 116),Z1799,Z1799⟩,⟨(R u49 Z2598 49),Z7141,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3645⟩,⟨⟨(R u79 Z746 79),Z5596,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1935 40),Z6520,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2961,(R Z7646 u92 92),Z2961,Z2961⟩,Z3864⟩⟩,⟨⟨⟨Z146,(R Z4918 u76 76),Z146,Z146⟩,⟨Z1304,(R Z5818 u106 106),Z1304,Z1304⟩,⟨Z2152,(R Z6783 u68 68),Z2152,Z2152⟩,(R Z3228 u118 118)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z5111 u48 48) u90 90) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z6019 u68 68) u116 116),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2365,Z6992,Z2365,Z2365⟩,Z3454⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1828,(R Z6280 u83 83),Z1828,Z1828⟩,⟨(R u49 Z2719 49),(R (R Z7332 u83 83) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3701⟩,⟨⟨(R u15 Z766 15),(R (R Z5648 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6559 u116 116),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7684 u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R (R Z4576 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4968 u76 76) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1401,(R Z5846 u106 106),Z1401,Z1401⟩,⟨Z2235,(R Z6835 u68 68),Z2235,Z2235⟩,(R u127 Z3256 127)⟩,⟨⟨Z459,(R (R (R Z5174 u48 48) u106 106) u112 112),Z459,Z459⟩,⟨(R u88 Z1647 88),Z6068,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7058 u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3536⟩,⟨⟨Z703,(R (R Z5504 u48 48) u112 112),Z703,Z703⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6348,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z7423 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩,⟨⟨Z1064,(R (R Z5704 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u40 Z2031 40),Z6608,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z3062 127),Z7737,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z4747 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4845 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5768 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2105,Z6687,Z2105,Z2105⟩,⟨(R (R Z3123 u92 92) u116 116),Z7839,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z288,(R (R (R Z5017 u48 48) u76 76) u112 112),Z288,Z288⟩,⟨Z1499,(R Z5907 u92 92),Z1499,Z1499⟩,⟨(R (R Z2289 u106 106) u112 112),Z6888,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u15 Z518 15),(R Z5349 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1760 u106 106),Z6131,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2543 49),Z7120,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3617⟩,⟨⟨Z723,(R (R Z5552 u90 90) u106 106),Z723,Z723⟩,⟨Z1920,(R Z6474 u92 92),Z1920,Z1920⟩,⟨(R u49 Z2921 49),Z7596,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4891,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5798 u48 48) u106 106) u112 112),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2140,(R Z6733 u68 68),Z2140,Z2140⟩,(R u54 Z3194 54)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1515,(R (R Z5984 u68 68) u92 92),Z1515,Z1515⟩,⟨Z2342,(R Z6972 u92 92),Z2342,Z2342⟩,Z3372⟩,⟨⟨(R u15 Z619 15),(R (R Z5383 u86 86) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1812,(R Z6234 u83 83),Z1812,Z1812⟩,⟨(R (R Z2645 u83 83) u116 116),Z7159,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3661⟩,⟨⟨(R u79 Z750 79),(R Z5610 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1939 40),Z6532,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2977,(R Z7651 u92 92),Z2977,Z2977⟩,Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4939 u76 76) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1341,(R (R Z5824 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2156,(R Z6807 u68 68),Z2156,Z2156⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z5134 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6028 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2373,(R Z6998 u116 116),Z2373,Z2373⟩,Z3462⟩,⟨⟨Z682,(R (R (R Z5427 u48 48) u90 90) u112 112),Z682,Z682⟩,⟨Z1832,(R Z6292 u83 83),Z1832,Z1832⟩,⟨(R u113 Z2745 113),(R (R Z7338 u83 83) u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3719⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5656 u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1977,Z6568,Z1977,Z1977⟩,⟨(R u63 Z3023 63),Z7692,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4637⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1410,(R Z5851 u106 106),Z1410,Z1410⟩,⟨Z2240,(R Z6842 u68 68),Z2240,Z2240⟩,(R u127 Z3260 127)⟩,⟨⟨Z471,(R (R Z5187 u48 48) u112 112),Z471,Z471⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6083,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),(R Z7070 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3553⟩,⟨⟨Z707,(R Z5515 u90 90),Z707,Z707⟩,⟨Z1891,Z6411,Z1891,Z1891⟩,⟨(R u127 Z2837 127),(R (R Z7431 u92 92) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3756⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z5724,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u40 Z2037 40),(R Z6620 u116 116),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3085,Z7744,Z3085,Z3085⟩,(R Z4754 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4858,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5773 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2121,Z6699,Z2121,Z2121⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z296 u86 86),(R (R (R Z5025 u48 48) u76 76) u112 112),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1503,(R Z5943 u116 116),Z1503,Z1503⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6896,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3321⟩,⟨⟨(R u79 Z551 79),(R Z5354 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,Z6139,Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z7127,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3632⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u40 Z1925 40),(R (R Z6483 u92 92) u116 116),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2943 113),(R Z7635 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4899 u48 48) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1289,Z5802,Z1289,Z1289⟩,⟨Z2144,(R Z6739 u68 68),Z2144,Z2144⟩,Z3209⟩,⟨⟨Z349,(R Z5079 u86 86),Z349,Z349⟩,⟨Z1519,(R Z5995 u68 68),Z1519,Z1519⟩,⟨Z2347,(R Z6977 u92 92),Z2347,Z2347⟩,Z3395⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1817,(R (R Z6248 u83 83) u92 92),Z1817,Z1817⟩,⟨(R Z2670 u20 20),Z7166,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3689⟩,⟨⟨(R u79 Z754 79),Z5623,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u54 Z1943 54),Z6540,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2984,(R Z7666 u92 92),Z2984,Z2984⟩,Z3882⟩⟩,⟨⟨⟨Z194,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z194,Z194⟩,⟨(R (R Z1388 u83 83) u92 92),Z5831,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2212,(R Z6817 u68 68),Z2212,Z2212⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z440 65),Z5145,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6052,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2394,Z7023,Z2394,Z2394⟩,Z3467⟩,⟨⟨Z691,Z5443,Z691,Z691⟩,⟨(R u40 Z1836 40),Z6311,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u54 Z2769 54),(R Z7343 u83 83),(R u54 Z2769 54),(R u54 Z2769 54)⟩,Z3726⟩,⟨⟨(R u84 (R u82 Z906 82) 84),(R (R Z5668 u48 48) u112 112),(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z2015,Z6583,Z2015,Z2015⟩,⟨(R u63 Z3037 63),(R Z7702 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4709 u48 48) u112 112)⟩⟩,⟨⟨⟨Z263,(R Z4982 u76 76),Z263,Z263⟩,⟨Z1468,(R (R Z5857 u48 48) u112 112),Z1468,Z1468⟩,⟨Z2246,(R Z6847 u68 68),Z2246,Z2246⟩,(R u63 Z3265 63)⟩,⟨⟨Z478,(R (R Z5327 u86 86) u90 90),Z478,Z478⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6090 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z7096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3566⟩,⟨⟨Z711,(R Z5519 u90 90),Z711,Z711⟩,⟨Z1896,(R Z6438 u116 116),Z1896,Z1896⟩,⟨(R u127 Z2849 127),Z7443,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3769⟩,⟨⟨(R u54 Z1096 54),(R Z5737 u106 106),(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨(R u40 Z2046 40),Z6655,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3092,Z7758,Z3092,Z3092⟩,Z4763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4876 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1236,(R (R Z5783 u48 48) u112 112),Z1236,Z1236⟩,⟨(R Z2130 u106 106),(R Z6708 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5039 u76 76) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1507,(R Z5956 u68 68),Z1507,Z1507⟩,⟨Z2318,(R (R Z6920 u83 83) u92 92),Z2318,Z2318⟩,Z3325⟩,⟨⟨(R Z562 u76 76),(R Z5362 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1789,Z6151,Z1789,Z1789⟩,⟨Z2594,Z7132,Z2594,Z2594⟩,Z3639⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5581 u48 48) u90 90) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u54 Z1930 54),(R Z6492 u92 92),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2953 113),(R (R Z7640 u92 92) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4910 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1295,(R (R Z5812 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2148,(R Z6747 u68 68),Z2148,Z2148⟩,Z3222⟩,⟨⟨(R u40 Z371 40),(R Z5087 u86 86),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1536,(R Z6011 u68 68),Z1536,Z1536⟩,⟨Z2355,Z6982,Z2355,Z2355⟩,Z3434⟩,⟨⟨(R u79 Z648 79),(R (R Z5402 u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1822,(R Z6260 u83 83),Z1822,Z1822⟩,⟨Z2700,(R (R Z7295 u83 83) u92 92),Z2700,Z2700⟩,Z3694⟩,⟨⟨(R u15 Z760 15),(R Z5636 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1959,Z6552,Z1959,Z1959⟩,⟨Z2992,(R Z7677 u92 92),Z2992,Z2992⟩,(R Z4263 u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4954 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1395,Z5837,Z1395,Z1395⟩,⟨Z2219,(R (R (R Z6826 u68 68) u92 92) u116 116),Z2219,Z2219⟩,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z449 65),(R Z5158 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1629,Z6062,Z1629,Z1629⟩,⟨(R (R Z2400 u106 106) u112 112),Z7033,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3517⟩,⟨⟨Z695,(R (R Z5477 u48 48) u112 112),Z695,Z695⟩,⟨(R (R Z1865 u104 104) u116 116),Z6331,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u54 Z2776 54),(R Z7356 u83 83),(R u54 Z2776 54),(R u54 Z2776 54)⟩,Z3735⟩,⟨⟨(R Z941 u20 20),(R Z5692 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2024 u104 104),(R Z6592 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3051 127),Z7726,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨Z271,(R Z4991 u76 76),Z271,Z271⟩,⟨Z1479,(R (R Z5864 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2256,(R Z6869 u68 68),Z2256,Z2256⟩,(R u63 Z3271 63)⟩,⟨⟨Z484,(R (R Z5331 u86 86) u90 90),Z484,Z484⟩,⟨Z1733,Z6100,Z1733,Z1733⟩,⟨(R u113 Z2528 113),(R Z7108 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3591⟩,⟨⟨Z715,(R Z5533 u90 90),Z715,Z715⟩,⟨Z1901,(R Z6452 u92 92),Z1901,Z1901⟩,⟨Z2859,(R Z7487 u116 116),Z2859,Z2859⟩,Z3795⟩,⟨⟨(R Z1153 u24 24),(R (R Z5747 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2053 40),(R Z6663 u116 116),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3096,(R Z7763 u116 116),Z3096,Z3096⟩,(R (R Z4809 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4825 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1171,(R (R Z5757 u48 48) u112 112),Z1171,Z1171⟩,⟨Z2095,Z6676,Z2095,Z2095⟩,⟨(R (R Z3119 u92 92) u116 116),Z7833,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z282,(R Z5010 u76 76),Z282,Z282⟩,⟨Z1495,(R (R Z5871 u48 48) u112 112),Z1495,Z1495⟩,⟨(R Z2264 u48 48),(R Z6880 u68 68),(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5339 u86 86) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1750,(R Z6124 u92 92),Z1750,Z1750⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7117 u92 92),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3614⟩,⟨⟨Z720,(R (R Z5544 u90 90) u106 106),Z720,Z720⟩,⟨Z1917,(R Z6464 u92 92),Z1917,Z1917⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7587,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4886 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1259,(R (R Z5792 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2137,(R Z6722 u68 68),Z2137,Z2137⟩,Z3177⟩,⟨⟨(R u79 Z331 79),(R Z5050 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1512,(R Z5970 u68 68),Z1512,Z1512⟩,⟨Z2330,(R Z6959 u92 92),Z2330,Z2330⟩,Z3353⟩,⟨⟨Z587,(R Z5371 u86 86),Z587,Z587⟩,⟨Z1800,(R Z6160 u116 116),Z1800,Z1800⟩,⟨(R u49 Z2610 49),(R Z7142 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3647⟩,⟨⟨(R u79 Z747 79),Z5599,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u54 (R u40 Z1936 40) 54),(R Z6523 u116 116),(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨Z2965,(R Z7647 u92 92),Z2965,Z2965⟩,Z3866⟩⟩,⟨⟨⟨Z152,(R Z4919 u76 76),Z152,Z152⟩,⟨Z1307,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1307,Z1307⟩,⟨Z2153,(R Z6784 u68 68),Z2153,Z2153⟩,(R Z3229 u118 118)⟩,⟨⟨Z406,(R Z5112 u90 90),Z406,Z406⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z6020 u68 68) u116 116),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2366,Z6993,Z2366,Z2366⟩,Z3455⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1829 40),(R (R Z6284 u83 83) u116 116),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2738 113),(R (R Z7333 u83 83) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3703⟩,⟨⟨(R u79 Z786 79),Z5650,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6560 u116 116),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7686 u92 92) u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R (R Z4608 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4970 u76 76) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1404,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1404,Z1404⟩,⟨Z2236,(R (R Z6836 u68 68) u116 116),Z2236,Z2236⟩,(R u127 Z3257 127)⟩,⟨⟨Z462,(R Z5175 u106 106),Z462,Z462⟩,⟨(R Z1655 u92 92),Z6071,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7062 u83 83),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3538⟩,⟨⟨Z704,(R (R Z5505 u48 48) u112 112),Z704,Z704⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6404 u92 92),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2826 63),(R Z7424 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3743⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z5713 u48 48) u112 112),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u40 Z2033 40),Z6611,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3063 127),(R Z7738 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4855 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2107,Z6688,Z2107,Z2107⟩,⟨(R u63 Z3127 63),(R Z7841 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z291,(R Z5019 u76 76),Z291,Z291⟩,⟨Z1500,Z5915,Z1500,Z1500⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6889 u92 92),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3317⟩,⟨⟨(R u15 Z519 15),(R Z5350 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1761,Z6132,Z1761,Z1761⟩,⟨(R u49 Z2544 49),Z7123,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3618⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5555 u48 48) u90 90) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1922,(R Z6476 u92 92),Z1922,Z1922⟩,⟨(R u49 Z2930 49),(R Z7602 u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4894 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5799 u106 106),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2141,(R (R Z6736 u68 68) u92 92),Z2141,Z2141⟩,(R u54 Z3195 54)⟩,⟨⟨(R u79 Z343 79),(R Z5054 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1516,(R Z5986 u68 68),Z1516,Z1516⟩,⟨Z2343,(R Z6973 u92 92),Z2343,Z2343⟩,Z3375⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1813,(R Z6242 u83 83),Z1813,Z1813⟩,⟨Z2652,(R Z7160 u116 116),Z2652,Z2652⟩,Z3663⟩,⟨⟨(R u79 Z751 79),(R (R Z5613 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u54 (R u40 Z1940 40) 54),Z6535,(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨Z2978,(R (R Z7657 u92 92) u116 116),Z2978,Z2978⟩,Z3879⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4941 u76 76) u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1343,Z5825,Z1343,Z1343⟩,⟨Z2160,(R Z6808 u68 68),Z2160,Z2160⟩,(R u63 Z3239 63)⟩,⟨⟨(R u1 Z426 1),Z5136,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6031,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2382,(R Z7006 u116 116),Z2382,Z2382⟩,Z3463⟩,⟨⟨Z688,Z5431,Z688,Z688⟩,⟨Z1833,(R Z6304 u92 92),Z1833,Z1833⟩,⟨(R Z2750 u118 118),(R (R Z7339 u83 83) u92 92),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5659 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1978 40),Z6571,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3024 63),Z7693,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R (R Z4660 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4976 u76 76) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1413,(R Z5852 u106 106),Z1413,Z1413⟩,⟨Z2241,(R Z6843 u68 68),Z2241,Z2241⟩,(R u127 Z3261 127)⟩,⟨⟨Z472,(R (R Z5189 u48 48) u112 112),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6084,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),Z7077,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3559⟩,⟨⟨Z708,(R Z5516 u90 90),Z708,Z708⟩,⟨Z1892,Z6412,Z1892,Z1892⟩,⟨(R u127 Z2840 127),(R Z7433 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3763⟩,⟨⟨(R Z1075 u81 81),(R (R Z5728 u48 48) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u40 Z2040 40),Z6626,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3086,Z7754,Z3086,Z3086⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4864 u48 48) u112 112),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5774,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2122,Z6700,Z2122,Z2122⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z297 u86 86),(R Z5027 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1504,Z5951,Z1504,Z1504⟩,⟨Z2295,Z6897,Z2295,Z2295⟩,Z3322⟩,⟨⟨(R u79 Z555 79),(R (R Z5356 u86 86) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1786,Z6140,Z1786,Z1786⟩,⟨(R u113 Z2575 113),Z7128,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3633⟩,⟨⟨(R u15 Z735 15),(R (R Z5569 u90 90) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u54 (R u40 Z1927 40) 54),(R (R Z6484 u92 92) u116 116),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u113 Z2946 113),(R Z7637 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4900 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1291,(R (R Z5803 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2145,(R Z6742 u68 68),Z2145,Z2145⟩,Z3210⟩,⟨⟨Z353,(R (R Z5081 u86 86) u106 106),Z353,Z353⟩,⟨Z1520,(R Z6000 u68 68),Z1520,Z1520⟩,⟨Z2348,(R Z6978 u92 92),Z2348,Z2348⟩,Z3412⟩,⟨⟨(R u79 Z645 79),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1818,(R Z6250 u83 83),Z1818,Z1818⟩,⟨(R Z2671 u20 20),(R Z7167 u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3690⟩,⟨⟨(R u79 Z755 79),Z5624,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u54 Z1944 54),Z6547,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨Z2986,(R Z7673 u92 92),Z2986,Z2986⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4949 u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5832 u48 48) u112 112),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2214,(R (R Z6818 u68 68) u92 92),Z2214,Z2214⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z441 65),Z5146,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6054 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2395 u106 106) u112 112),Z7027,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3498⟩,⟨⟨Z692,(R (R Z5450 u48 48) u112 112),Z692,Z692⟩,⟨(R u40 Z1837 40),Z6312,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u54 Z2771 54),(R Z7348 u83 83),(R u54 Z2771 54),(R u54 Z2771 54)⟩,Z3727⟩,⟨⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z5676 u48 48) u112 112),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2016,Z6584,Z2016,Z2016⟩,⟨(R u127 Z3045 127),(R Z7709 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4711 u48 48) u112 112)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4987 u48 48) u76 76) u112 112),Z267,Z267⟩,⟨Z1470,(R (R Z5858 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2250,(R Z6851 u68 68),Z2250,Z2250⟩,(R u63 Z3266 63)⟩,⟨⟨Z480,(R (R Z5328 u86 86) u90 90),Z480,Z480⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6091 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z7097,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3572⟩,⟨⟨Z712,(R (R Z5525 u90 90) u106 106),Z712,Z712⟩,⟨Z1897,(R Z6439 u116 116),Z1897,Z1897⟩,⟨(R u127 Z2850 127),Z7444,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3773⟩,⟨⟨(R (R Z1097 u18 18) u24 24),(R (R Z5739 u48 48) u112 112),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u40 Z2049 40),Z6656,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3093,Z7759,Z3093,Z3093⟩,(R (R Z4764 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1241,(R (R Z5784 u48 48) u112 112),Z1241,Z1241⟩,⟨(R Z2131 u106 106),(R Z6713 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5040 u76 76) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1508,(R Z5959 u68 68),Z1508,Z1508⟩,⟨Z2319,(R Z6921 u83 83),Z2319,Z2319⟩,Z3326⟩,⟨⟨Z579,(R Z5364 u86 86),Z579,Z579⟩,⟨Z1796,Z6155,Z1796,Z1796⟩,⟨(R u49 Z2595 49),Z7133,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3641⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1931,Z6494,Z1931,Z1931⟩,⟨(R u113 Z2955 113),(R Z7642 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4912 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1298,(R (R Z5813 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2149,(R (R (R Z6767 u68 68) u83 83) u92 92),Z2149,Z2149⟩,(R Z3224 u118 118)⟩,⟨⟨(R Z374 u24 24),(R (R Z5098 u48 48) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1542,(R Z6015 u68 68),Z1542,Z1542⟩,⟨Z2356,Z6987,Z2356,Z2356⟩,Z3437⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1824 40),(R Z6264 u83 83),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u54 (R u49 Z2701 49) 54),(R Z7303 u83 83),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,Z3696⟩,⟨⟨(R u15 Z761 15),(R (R Z5639 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1968,Z6555,Z1968,Z1968⟩,⟨Z3002,(R Z7678 u92 92),Z3002,Z3002⟩,(R (R (R Z4405 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1397,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1397,Z1397⟩,⟨Z2223,(R (R Z6828 u68 68) u92 92),Z2223,Z2223⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5161 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1630 u24 24),Z6063,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2401,(R Z7035 u116 116),Z2401,Z2401⟩,Z3530⟩,⟨⟨Z696,(R (R (R Z5490 u48 48) u106 106) u112 112),Z696,Z696⟩,⟨(R (R Z1866 u68 68) u104 104),Z6332,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u54 Z2777 54),(R Z7361 u83 83),(R u54 Z2777 54),(R u54 Z2777 54)⟩,Z3737⟩,⟨⟨Z1023,(R (R Z5694 u48 48) u112 112),Z1023,Z1023⟩,⟨(R Z2025 u104 104),Z6599,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3056 127),(R Z7727 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨Z272,(R (R (R Z4998 u48 48) u76 76) u112 112),Z272,Z272⟩,⟨Z1480,(R (R Z5865 u48 48) u112 112),Z1480,Z1480⟩,⟨Z2257,(R Z6870 u68 68),Z2257,Z2257⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z5333 u86 86) u90 90) u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1734,(R Z6106 u83 83),Z1734,Z1734⟩,⟨(R u113 Z2530 113),(R Z7112 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3593⟩,⟨⟨Z716,(R (R Z5535 u90 90) u106 106),Z716,Z716⟩,⟨Z1905,(R Z6454 u92 92),Z1905,Z1905⟩,⟨(R u54 Z2860 54),(R Z7567 u92 92),(R u54 Z2860 54),(R u54 Z2860 54)⟩,Z3797⟩,⟨⟨(R Z1154 u24 24),(R (R Z5748 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z6664 u116 116),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z3097,Z7765,Z3097,Z3097⟩,(R Z4813 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23275 ok23275)
