import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102265520603180) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 102260219002924) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 7969741112153366380552) (lf 5302214727) (lf 5302214727)) (node (lf 16980549861) (lf 118758665027626) (lf 16980549861) (lf 16980549861))) (node (node (lf 900799099506311300) (lf 9298059812248247402512) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524299827) (lf 7379562422871689527354) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061472918) (lf 11140382732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548161054703836) (lf 1099008059235991612) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 83418980840616371656237074) (lf 112155823800344) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12416639157) (lf 138552827412566) (lf 12416639157) (lf 12416639157)) (node (lf 1925349) (lf 765693304540315668) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 120957017759898) (lf 109955994976296) (lf 120957017759898) (lf 120957017759898)) (node (lf 118211393167559) (lf 122609103093820) (lf 118211393167559) (lf 118211393167559)) (node (lf 110016824881924623630630988) (lf 972867685371576356) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3277139))) (node (node (node (lf 1138823) (lf 13691543628) (lf 1138823) (lf 1138823)) (node (lf 33538124898341) (lf 1080976068271767596) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583932489) (lf 828737105206640648) (lf 7583932489) (lf 7583932489)) (node (lf 16577896633) (lf 97863514685490) (lf 16577896633) (lf 16577896633))) (node (node (lf 909820593553129611) (lf 918820090991050776) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 101716973740181) (lf 112163071557696) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139091) (lf 101159096745996) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 120960775323736) (lf 2023663) (lf 2023663))) (node (node (lf 12282159251) (lf 1134992876326158364) (lf 12282159251) (lf 12282159251)) (node (lf 137451504287898) (lf 516108) (lf 137451504287898) (lf 137451504287898)) (node (lf 7852597349) (lf 81370840268820) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 1826971) (lf 1135007169977434152) (lf 1826971) (lf 1826971)) (node (lf 48933166964745) (lf 852063) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135039063399416012) (lf 972867686445547556) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3162467))) (node (node (node (lf 10000343173) (lf 810727101253746704) (lf 10000343173) (lf 10000343173)) (node (lf 1368207) (lf 7084387492795500675124) (lf 1368207) (lf 1368207)) (node (lf 120410953375891) (lf 134149546344456) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 108863999754296) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706443) (lf 109955994976280) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 13422461000) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 13556596748) (lf 51133398294557) (lf 51133398294557)) (lf 3195139)) (node (node (lf 84628054144109948558278664) (lf 9297969746852769595420) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738221912093) (lf 1062930883168428052) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911015) (lf 6789149506826970382372) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 303139) (lf 1135017065582231592) (lf 303139) (lf 303139)) (node (lf 99740291233316286277107722) (lf 828737101985054728) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974385) (lf 990883183661121574) (lf 1974385) (lf 1974385)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 837748699420786704) (lf 13356032135) (lf 13356032135)) (node (lf 133602945179827) (lf 117659824472116) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 1062930883167813644) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 14496235580) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10134659219) (lf 100061195714584) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685277846) (lf 138552156323916) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1135028616763637916) (lf 1099008059235991564) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3244301)) (node (node (lf 14698373275) (lf 8855337961075482624028) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 1004403883919212594) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 97867541135396) (lf 7181262891) (lf 7181262891)) (lf 3342663)) (node (node (lf 125356406513826) (lf 900818886352863276) (lf 125356406513826) (lf 125356406513826)) (node (lf 1679437) (lf 6125057697579801018376) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 97867943788586) (lf 16577880275) (lf 16577880275)) (lf 3539325)))) (node (node (node (node (lf 548869) (lf 1597484) (lf 548869) (lf 548869)) (node (lf 57728185999369) (lf 900825483422728236) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717199) (lf 9002758780282980319240) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023543) (lf 134151828045866) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 9298077826646756917264) (lf 1138699) (lf 1138699)) (node (lf 33538930286629) (lf 9298023806540972556346) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106603545) (lf 1062940778772611084) (lf 48934106603545) (lf 48934106603545)) (node (lf 1056863) (lf 13288407110) (lf 1056863) (lf 1056863))) (node (node (lf 99516339626131) (lf 688152) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 1826879) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 6789203541226405904404) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 270359) (lf 138546786959400) (lf 270359) (lf 270359)) (node (lf 127008023109831) (lf 129757338239036) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824868412175078228012) (lf 1098968476816998436) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3424599))) (node (node (node (lf 1204363) (lf 1335380) (lf 1204363) (lf 1204363)) (node (lf 59927477723179) (lf 688172) (lf 59927477723179) (lf 59927477723179)) (node (lf 1513271052682756168) (lf 972852292208787464) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 16443449529) (lf 120958225186866) (lf 16443449529) (lf 16443449529))) (node (node (lf 42334217805837) (lf 2953117720) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 1135012667535818816) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855819) (lf 972878680487821324) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 14764802140) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 900805692213264412) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 118753631862796) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564517) (lf 111060607123476) (lf 7852564517) (lf 7852564517)) (lf 3391789)) (node (node (lf 999887088542466190) (lf 12482723880) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047028745) (lf 15839518828) (lf 7047028745) (lf 7047028745)) (node (lf 7584211051) (lf 1098968476817358884) (lf 7584211051) (lf 7584211051)) (lf 3342691))) (node (node (node (lf 1105927) (lf 702640709391581200) (lf 1105927) (lf 1105927)) (node (lf 1581201) (lf 7527136372163099492404) (lf 1581201) (lf 1581201)) (node (lf 1089990970752647314) (lf 972852293282758664) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846315707) (lf 120958627840056) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 131948911886360) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 8855419050058031251528) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995575837) (lf 851980) (lf 51132995575837) (lf 51132995575837)) (lf 3285391)) (node (node (lf 84628054252200188107194376) (lf 7527109337371195686940) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570810925) (lf 11006631972) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108016365720617126) (lf 7969741127546529169444) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375425)) (node (node (lf 1351843) (lf 1135019264605519912) (lf 1351843) (lf 1351843)) (node (lf 129207314784459) (lf 990866690986311688) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161132323242088) (lf 111061815083046) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195253))) (node (node (node (lf 22541666230281) (lf 9664036880) (lf 22541666230281) (lf 22541666230281)) (node (lf 6863008549520194945170) (lf 102266795671606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215052822) (lf 90163980304396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792886373586534460) (lf 16375513148) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12013723795) (lf 102260219002904) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 117661569302606) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 6789140490831622602772) (lf 778327) (lf 778327)) (lf 3457297)) (node (node (lf 51129237020685) (lf 113260167282716) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750441873568) (lf 1004418177570586674) (lf 140750441873568) (lf 140750441873568)) (node (lf 15906726059) (lf 9002812838871671652388) (lf 15906726059) (lf 15906726059)) (lf 3260747)) (node (node (lf 1368103) (lf 981883680853491756) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 738665109706276872) (lf 51132458688525) (lf 51132458688525)) (node (lf 16309182643) (lf 7969822195638356869162) (lf 16309182643) (lf 16309182643)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 13087719478) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1135012667535654956) (lf 1400875) (lf 1400875)) (node (lf 1071978770998018190) (lf 7969759126551875895304) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023639) (lf 9003074050948594499626) (lf 2023639) (lf 2023639))) (node (node (lf 5033271307) (lf 117657408552976) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864357) (lf 12482936890) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384969) (lf 11408850956) (lf 14564384969) (lf 14564384969)) (node (lf 115457138689183988937637950) (lf 120959835799626) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 98966516703378) (lf 16107044888) (lf 98966516703378) (lf 98966516703378)) (node (lf 94905178124558541550665754) (lf 122604673794056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 801722104512135188) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 188431) (lf 98961684070440) (lf 188431) (lf 188431)) (node (lf 8486430125394151096454) (lf 13556768842) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127639757) (lf 118758262374436) (lf 139104127639757) (lf 139104127639757)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 14631067738) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 14630469676) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271052682723344) (lf 1098953083654209544) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 135256306548920) (lf 1098976173398753330) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 81000834017453136398098442) (lf 109955994943512) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 134702322458773) (lf 138551351017536) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675210) (lf 108856349261836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105597) (lf 16375513192) (lf 2105597) (lf 2105597))) (node (node (lf 18143619751945) (lf 1080949679992438812) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504349) (lf 1004392886789505044) (lf 33539064504349) (lf 33539064504349)) (node (lf 134156258156708) (lf 9932963860) (lf 134156258156708) (lf 134156258156708)) (lf 3277107)) (node (node (lf 4362346525) (lf 105558753935400) (lf 4362346525) (lf 4362346525)) (node (lf 13490503816) (lf 972888576562495562) (lf 13490503816) (lf 13490503816)) (node (lf 16175194343) (lf 801731997163995174) (lf 16175194343) (lf 16175194343)) (lf 3309929))) (node (node (node (lf 9597689991) (lf 702640712344371216) (lf 9597689991) (lf 9597689991)) (node (lf 16107700368) (lf 900818887158333492) (lf 16107700368) (lf 16107700368)) (node (lf 48933972369429) (lf 1098953083654569992) (lf 48933972369429) (lf 48933972369429)) (node (lf 9298289549712696230074) (lf 891813888269008952) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035172900632860393480) (lf 918833285130780696) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 113263388508236) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839352759550854397980) (lf 1062958370958917644) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3350935)) (node (node (lf 10537361555) (lf 7379562406379015110684) (lf 10537361555) (lf 10537361555)) (node (lf 95509714816837451367415836) (lf 1062972118612672548) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13282128667113555558440) (lf 9002758795676143108132) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506497)) (node (node (lf 1351717) (lf 14362001448) (lf 1351717) (lf 1351717)) (node (lf 120410416439435) (lf 6272559592575707807752) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 11140923430) (lf 1990771) (lf 1990771)) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 819734302656217104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8929061901273685835922) (lf 9298023804341949300790) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 945846087204503564) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719085) (lf 990910671452045372) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161436819) (lf 105558753935384) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 9298239990318203011150) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 738671709728833556) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 85837127663781805736280076) (lf 117658213859356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 122607895019576) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 7748461263454904713252) (lf 16846250155) (lf 16846250155)) (lf 3211601)) (node (node (lf 15503646887) (lf 100061195714604) (lf 15503646887) (lf 15503646887)) (node (lf 7315496973) (lf 738665112659066888) (lf 7315496973) (lf 7315496973)) (node (lf 13724936101522781798484) (lf 972870983906459690) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1597464)))) (node (node (node (node (lf 1138821) (lf 12886237248) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 1080973869248479276) (lf 12550758539) (lf 12550758539)) (node (lf 5302231057) (lf 9002812823478508863496) (lf 5302231057) (lf 5302231057)) (node (lf 16577781975) (lf 9002839868166017318962) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624270987) (lf 85764591550488) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299797) (lf 138550948364346) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961290) (lf 1098971775351734284) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105567) (lf 120960372670546) (lf 2105567) (lf 2105567))) (node (node (lf 3691192343) (lf 837755296490520604) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109979) (lf 122605478772748) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 8707691946493453205524) (lf 1990819) (lf 1990819)) (lf 3309863)) (node (node (lf 1319055) (lf 900819985864507432) (lf 1319055) (lf 1319055)) (node (lf 5973286983) (lf 14496292952) (lf 5973286983) (lf 5973286983)) (node (lf 139104127590605) (lf 134151425392676) (lf 139104127590605) (lf 139104127590605)) (lf 3244381))) (node (node (node (lf 2483101701) (lf 16912769148) (lf 2483101701) (lf 2483101701)) (node (lf 11068532865973856010252) (lf 7379517383576880857140) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 102158438020456222141603906) (lf 118756383326216) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615707) (lf 972878680487854136) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956871) (lf 138546786926616) (lf 9731956871) (lf 9731956871)) (node (lf 9002839869819446395028) (lf 113263120072776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956382669815962) (lf 6979813388) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105537)) (node (node (lf 48932092846101) (lf 7379508363183486566428) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860061) (lf 9932890132) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 972858890352525332) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 10805813393) (lf 1135012667535654952) (lf 10805813393) (lf 10805813393)) (node (lf 58829174300683) (lf 666607512983797768) (lf 58829174300683) (lf 58829174300683)) (node (lf 1958123) (lf 7969822193439333613606) (lf 1958123) (lf 1958123)) (lf 3260781))) (node (node (node (lf 11208351879) (lf 918813493921382416) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 113261777895476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672078421) (lf 828743699054886924) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926889558109) (lf 1098979471933636664) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1204243) (lf 1080962874132037656) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 13690896460) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053652125) (lf 1062968266563715084) (lf 139103053652125) (lf 139103053652125)) (lf 3293449)) (node (node (lf 12550627475) (lf 9298023790048298139676) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 122606955495466) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 8117333094534983532580) (lf 7449976939) (lf 7449976939)) (lf 3211591)) (node (node (lf 88255274414891845003001860) (lf 16912449576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8043708269824413548682) (lf 7969660047360073564168) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 990883184466690086) (lf 16577896691) (lf 16577896691)) (lf 3375485))) (node (node (node (lf 110510650499207) (lf 105562780467216) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638579221) (lf 117659958689846) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 1062939679260966924) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131228) (lf 120953259130940) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46731190542357) (lf 963880277192015896) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638497305) (lf 16107044948) (lf 31339638497305) (lf 31339638497305)) (node (lf 876647) (lf 747678906030800916) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 121506840682645) (lf 98959536521256) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834058006599) (lf 891813887665029176) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930637) (lf 9002839860469435924516) (lf 68727060930637) (lf 68727060930637)) (lf 3342673)) (node (node (lf 22542605918217) (lf 1135007169977434156) (lf 22542605918217) (lf 22542605918217)) (node (lf 15839371466) (lf 6567788562548890320904) (lf 15839371466) (lf 15839371466)) (node (lf 112434676543674628493180980) (lf 1098971775351881770) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 10940022812))))) (node (node (node (node (node (lf 90117) (lf 105564055535660) (lf 90117) (lf 90117)) (node (lf 31338833158153) (lf 12482723884) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302181903) (lf 8117315064743311228936) (lf 5302181903) (lf 5302181903)) (node (lf 16980549813) (lf 120957688315946) (lf 16980549813) (lf 16980549813))) (node (node (lf 109960357789828) (lf 918813494458548240) (lf 109960357789828) (lf 109960357789828)) (node (lf 29140480991253) (lf 7527136375461634375738) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 891803990382395404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204256988) (lf 115462009143366) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 83418980840614172431630340) (lf 13690830872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526455) (lf 131956025983066) (lf 12953526455) (lf 12953526455)) (node (lf 1990885) (lf 93468420816916) (lf 1990885) (lf 1990885)) (lf 3440927)) (node (node (lf 120956816408724) (lf 112155286667304) (lf 120956816408724) (lf 120956816408724)) (node (lf 127007486189767) (lf 122609640030268) (lf 127007486189767) (lf 127007486189767)) (node (lf 110016824881924623630630956) (lf 990882084149493796) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293523))) (node (node (node (lf 1204359) (lf 13825761358) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 113255335444524) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167980561) (lf 8707691939896383438856) (lf 5167980561) (lf 5167980561)) (node (lf 16577667257) (lf 1062947375842558002) (lf 16577667257) (lf 16577667257))) (node (node (lf 24740957921293) (lf 10469212184) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025331) (lf 8855355995265201438784) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439131) (lf 12348489740) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023647) (lf 14496366680) (lf 2023647) (lf 2023647))) (node (node (lf 14429642899) (lf 810733698323677212) (lf 14429642899) (lf 14429642899)) (node (lf 137451504222362) (lf 778252) (lf 137451504222362) (lf 137451504222362)) (node (lf 7047258149) (lf 1062930883168141332) (lf 7047258149) (lf 7047258149)) (lf 3244331)) (node (node (lf 1237135) (lf 864793387331960872) (lf 1237135) (lf 1237135)) (node (lf 57729259986953) (lf 1826920) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598604) (lf 8707836070477622345764) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195235))) (node (node (node (lf 11074084997) (lf 79170474541072) (lf 11074084997) (lf 11074084997)) (node (lf 1958055) (lf 837768492375031860) (lf 1958055) (lf 1958055)) (node (lf 1089990970954113218) (lf 7969939270536971042824) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599003) (lf 111063023042616) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171591) (lf 112155286667288) (lf 1171591) (lf 1171591)) (node (lf 65424633258023) (lf 1135017065582329928) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398229021) (lf 14093533196) (lf 51133398229021) (lf 51133398229021)) (lf 3219847)) (node (node (lf 84628054252200188107210772) (lf 7084369465202851627036) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311917) (lf 1004400584444756004) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781959) (lf 747687702123823140) (lf 16577781959) (lf 16577781959)) (lf 3178813)) (node (node (lf 319523) (lf 112155823800360) (lf 319523) (lf 319523)) (node (lf 120410416455883) (lf 74770817318920) (lf 120410416455883) (lf 120410416455883)) (node (lf 70926084186217) (lf 91266444918822) (lf 70926084186217) (lf 70926084186217)) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 900799095143497744) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816485367955) (lf 119858847760436) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106587207) (lf 747687700647411724) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658288700) (lf 14764703804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10403094675) (lf 12214255640) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685179542) (lf 9298239989218691383372) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138553297830044) (lf 6125057704176870785044) (lf 138553297830044) (lf 138553297830044)) (lf 3260685)) (node (node (lf 8043618171440365453450) (lf 9298059818845317169180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 122607492366386) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 7969795170742057713700) (lf 16040960235) (lf 16040960235)) (lf 3162443)) (node (node (lf 125355399856260) (lf 918833285130780716) (lf 125355399856260) (lf 125355399856260)) (node (lf 6241755211) (lf 6272631650169745866760) (lf 6241755211) (lf 6241755211)) (node (lf 16577880243) (lf 8707664936990316838954) (lf 16577880243) (lf 16577880243)) (lf 3359103)))) (node (node (node (node (lf 90119) (lf 819754099167117364) (lf 90119) (lf 90119)) (node (lf 10920724715757726105608) (lf 918839882200645676) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 131405532684431) (lf 6789167505832317108232) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 972870984980430890) (lf 7986667575) (lf 7986667575))) (node (node (lf 1006739467) (lf 113259361976336) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286613) (lf 109963645616186) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106505241) (lf 1098969576328445964) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007735) (lf 129755660517446) (lf 1007735) (lf 1007735))) (node (node (lf 99516339626117) (lf 131948912214040) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064487979) (lf 122604673400840) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 801722101559345172) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 778273) (lf 864790088797028392) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 134155384815676) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623227781164) (lf 108862657576996) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3227993))) (node (node (node (lf 1335435) (lf 1597524) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 131948912214060) (lf 59926403964941) (lf 59926403964941)) (node (lf 1513252360850833424) (lf 990866690986704904) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 17248755897) (lf 11946229810) (lf 17248755897) (lf 17248755897))) (node (node (lf 80999653353768227677749252) (lf 98959536488472) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973625493) (lf 117660629778496) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410684874907) (lf 101162049536012) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067569) (lf 129757136912476) (lf 8658067569) (lf 8658067569))) (node (node (lf 963870385950048390) (lf 918820090991181852) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026781) (lf 122610042732556) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443613413) (lf 115458653700116) (lf 16443613413) (lf 16443613413)) (lf 3457325)) (node (node (lf 1318945) (lf 1135009369000722472) (lf 1318945) (lf 1318945)) (node (lf 57730333745161) (lf 16375513183) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211047) (lf 9003074047650059616292) (lf 7584211047) (lf 7584211047)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 6641530507245635469328) (lf 2617319431) (lf 2617319431)) (node (lf 1974465) (lf 864790090139303988) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 8707836055084459556872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250203) (lf 12348883000) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973577) (lf 138546786959384) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957911) (lf 131954818023496) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 15838576652) (lf 68725718556701) (lf 68725718556701)) (lf 3293443)) (node (node (lf 3959660571) (lf 102265050841116) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 14966620196) (lf 68723570810909) (lf 68723570810909)) (node (lf 62129453998121) (lf 8117315080136474017828) (lf 62129453998121) (lf 62129453998121)) (lf 3408193)) (node (node (lf 1368227) (lf 13825065000) (lf 1368227) (lf 1368227)) (node (lf 120410282221707) (lf 74773770108936) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194349) (lf 115459861659686) (lf 16175194349) (lf 16175194349)) (lf 3228021))) (node (node (node (lf 40133852274697) (lf 810727103401459728) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061901273753084066) (lf 7527136373262611120182) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441748167) (lf 11006148620) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245805) (lf 972886377069330492) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14161207443) (lf 12482723864) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 119860592590926) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 738671706776043540) (lf 778319) (lf 778319)) (lf 3178773)) (node (node (lf 51131384569877) (lf 10469670940) (lf 51131384569877) (lf 51131384569877)) (node (lf 581699) (lf 972875382422962226) (lf 581699) (lf 581699)) (node (lf 16040943819) (lf 828752495416639524) (lf 16040943819) (lf 16040943819)) (lf 3293515)) (node (node (lf 10847144904496058220550) (lf 12080021548) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551710733) (lf 90169080578056) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056519836713138) (lf 828755796904312874) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 864793393975787578) (lf 286739) (lf 286739)) (node (lf 32438613270539) (lf 918844280247222316) (lf 32438613270539) (lf 32438613270539)) (node (lf 8781650092016033906830) (lf 765686710423339016) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023607) (lf 828760191998033970) (lf 2023607) (lf 2023607))) (node (node (lf 5033517067) (lf 119856431841296) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 117660227125306) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564376776) (lf 972870983906312204) (lf 14564376776) (lf 14564376776)) (node (lf 2105595) (lf 13556842570) (lf 2105595) (lf 2105595))) (node (node (lf 98966046916740) (lf 16912449560) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550600218) (lf 9127583752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 8707664924895688933396) (lf 1925315) (lf 1925315)) (lf 3326245)) (node (node (lf 86441664369572614215221262) (lf 12080021544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 14966931530) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 120957285662756) (lf 139104396091621) (lf 139104396091621)) (lf 3391835))) (node (node (node (lf 1089541) (lf 14631329882) (lf 1089541) (lf 1089541)) (node (lf 59927477723149) (lf 16107044908) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271052548505616) (lf 108860778528776) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 140753998905528) (lf 12348522552) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 81000834017453136196747268) (lf 112155286634520) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 828761849185206420) (lf 112163608428616) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8191345281055680184474) (lf 111055640952844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050865) (lf 134156257230956) (lf 17249050865) (lf 17249050865))) (node (node (lf 31338296188949) (lf 1134992876326191132) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723570860085) (lf 828743701672427540) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 129752305074196) (lf 1892455) (lf 1892455)) (lf 3309875)) (node (node (lf 2214797329) (lf 963875879145439272) (lf 2214797329) (lf 2214797329)) (node (lf 118760746303624) (lf 111057654505546) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175194319) (lf 97867675353126) (lf 16175194319) (lf 16175194319)) (lf 3178861))) (node (node (node (lf 10134560903) (lf 85771570872336) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 109963242962996) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 738671705165299724) (lf 64327672045651) (lf 64327672045651)) (node (lf 2072701) (lf 945857083797553208) (lf 2072701) (lf 2072701))) (node (node (lf 9731956873) (lf 98961684070424) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 8855365009061525962828) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766861) (lf 972888576092618764) (lf 139103053766861) (lf 139103053766861)) (lf 3178761)) (node (node (lf 10537361547) (lf 7527136358968959959068) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 1099000915631702052) (lf 532543) (lf 532543)) (node (lf 13282160193960348811304) (lf 6789167521225479897124) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3522881)) (node (node (lf 29140078370853) (lf 1135024762163740712) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509461643) (lf 6567707497755597504520) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679251) (lf 129753513033766) (lf 7852679251) (lf 7852679251)) (lf 3449251))) (node (node (node (lf 79791760605869319544422404) (lf 7379535378184181071888) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 972867685371379724) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719069) (lf 118754235842620) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7748434236364146507923) (lf 12885426200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 981902372551442516) (lf 31339772715033) (lf 31339772715033)) (node (lf 843877) (lf 8707601874500905631764) (lf 843877) (lf 843877)) (lf 3375385)) (node (node (lf 85837127663780156267462668) (lf 119857237147676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 12348547128) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 7969822192339821985828) (lf 15772246187) (lf 15772246187)) (lf 3244369)) (node (node (lf 15503515783) (lf 963870381587218476) (lf 15503515783) (lf 15503515783)) (node (lf 12249124504285601153036) (lf 8707601867903835865096) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13724936101522781798452) (lf 990885382684377130) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 89620667007004)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (node (lf 15772115115) (lf 1135017065582231596) (lf 15772115115) (lf 15772115115)) (node (lf 7583948873) (lf 828737102253850632) (lf 7583948873) (lf 7583948873)) (node (lf 16577781943) (lf 11945869362) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476885643) (lf 85764859985944) (lf 11476885643) (lf 11476885643)) (node (lf 64324987297813) (lf 900825484228100160) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 97860561813516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 14093713490) (lf 2056439) (lf 2056439))) (node (node (lf 5838675991) (lf 864776894657396764) (lf 5838675991) (lf 5838675991)) (node (lf 138001260044443) (lf 122607492284428) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 9002839851673342902292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326247)) (node (node (lf 1826977) (lf 918834384642424872) (lf 1826977) (lf 1826977)) (node (lf 7047028807) (lf 14967046232) (lf 7047028807) (lf 7047028807)) (node (lf 9298240007368016167116) (lf 7453376408669798318116) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277149))) (node (node (node (lf 1409392645) (lf 16913031292) (lf 1409392645) (lf 1409392645)) (node (lf 1400999) (lf 819754093865517108) (lf 1400999) (lf 1400999)) (node (lf 102158438002440724053245970) (lf 120955406614536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 101162049568824) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187983) (lf 98959536521240) (lf 1187983) (lf 1187983)) (node (lf 1098977826827436180) (lf 8855365006862502707272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 129749620326412) (lf 1810525) (lf 1810525)) (lf 17248952513)) (node (node (lf 48930482233353) (lf 810733700471226396) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738221977645) (lf 14966489108) (lf 35738221977645) (lf 35738221977645)) (node (lf 7047274535) (lf 8707836061681529323540) (lf 7047274535) (lf 7047274535)) (lf 3522871)) (node (node (lf 12953329821) (lf 109956800512040) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385855918146) (lf 738665108095467528) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911055) (lf 828753597881057318) (lf 16040911055) (lf 16040911055)) (lf 3309933))) (node (node (node (lf 13355835527) (lf 79170474672144) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319405306755432466) (lf 12080283700) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076821) (lf 81367887151116) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329366109) (lf 13288128572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3422724115) (lf 864791188308672536) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 117661435084876) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297944780) (lf 1062970465587003404) (lf 138553297944780) (lf 138553297944780)) (lf 3457291)) (node (node (lf 14698111123) (lf 7527172387765978988572) (lf 14698111123) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 11409285162) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255283307) (lf 765702103586127908) (lf 8255283307) (lf 8255283307)) (lf 3227975)) (node (node (lf 88255274414894044026257412) (lf 1135039055815114792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634004080183119200394) (lf 8117233999950018412552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 1062940778773151782) (lf 16846332147) (lf 16846332147)) (lf 3391869))) (node (node (node (lf 110510650499205) (lf 7527172381168909221904) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325255864371) (lf 119858981978166) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571270) (lf 1098968476816801804) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606975724) (lf 1098999263142838332) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 46732801155093) (lf 13422362648) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953443865) (lf 16912449620) (lf 35737953443865) (lf 35737953443865)) (node (lf 876611) (lf 91269397528596) (lf 876611) (lf 876611)) (lf 3440925)) (node (node (lf 87971467575444) (lf 100059182366760) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217821735768226848834) (lf 101162049855544) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68727060930605) (lf 11006345252) (lf 68727060930605) (lf 68727060930605)) (lf 3162451)) (node (node (lf 57727112241189) (lf 864793387331960876) (lf 57727112241189) (lf 57727112241189)) (node (lf 129757137707210) (lf 6789149491433807593480) (lf 129757137707210) (lf 129757137707210)) (node (lf 13724936101521842143284) (lf 108863060230186) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 4496654376))))) (node (node (node (node (node (lf 155653) (lf 13086916652) (lf 155653) (lf 155653)) (node (lf 57728185999397) (lf 1080966172666970156) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717255) (lf 747672311913824264) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443547829) (lf 11409358890) (lf 16443547829) (lf 16443547829))) (node (node (lf 109960827576454) (lf 7896125277042280857616) (lf 109960827576454) (lf 109960827576454)) (node (lf 64324987412517) (lf 864793388674187322) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 909818389160312844) (lf 1777753) (lf 1777753)) (node (lf 1056891) (lf 118760544075846) (lf 1056891) (lf 1056891))) (node (node (lf 83418980840616371454885892) (lf 1080976068271767576) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526453) (lf 138553095848026) (lf 12953526453) (lf 12953526453)) (node (lf 1876163) (lf 7969759133148945661972) (lf 1876163) (lf 1876163)) (lf 3473695)) (node (node (lf 120957017759892) (lf 360488) (lf 120957017759892) (lf 120957017759892)) (node (lf 113812943986823) (lf 122610042732604) (lf 113812943986823) (lf 113812943986823)) (node (lf 110016382146554406048989228) (lf 90166933291044) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359063))) (node (node (node (lf 1335431) (lf 13826023502) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 13825065004) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583932433) (lf 9127297032) (lf 7583932433) (lf 7583932433)) (node (lf 17248985305) (lf 1098976173398392882) (lf 17248985305) (lf 17248985305))) (node (node (lf 42333143965709) (lf 1080949679992307736) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517816152213) (lf 113262583201856) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003542139083) (lf 891813885987192844) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958111) (lf 129756868477016) (lf 1958111) (lf 1958111))) (node (node (lf 12282159239) (lf 837755296490553372) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 1826828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852630117) (lf 1098959680723976212) (lf 7852630117) (lf 7852630117)) (lf 3260715)) (node (node (lf 1826967) (lf 900822184887795752) (lf 1826967) (lf 1826967)) (node (lf 7047159881) (lf 15838576703) (lf 7047159881) (lf 7047159881)) (node (lf 1135039063399366860) (lf 990882084955062308) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3260771))) (node (node (node (lf 11074183301) (lf 9663873040) (lf 11074183301) (lf 11074183301)) (node (lf 1958031) (lf 102266661453876) (lf 1958031) (lf 1958031)) (node (lf 981902380672499858) (lf 8117513223126915891208) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980598971) (lf 115461069619256) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706439) (lf 5637505048) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 117661166649416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 14496235532) (lf 68725718605853) (lf 68725718605853)) (lf 3227907)) (node (node (lf 84628054252196339615170568) (lf 7084387479601361141788) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 1004403882979688484) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577781927) (lf 91270471270436) (lf 16577781927) (lf 16577781927)) (lf 3277117)) (node (node (lf 352291) (lf 13690830888) (lf 352291) (lf 352291)) (node (lf 129206509478091) (lf 9126903816) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194665) (lf 1062940778772791334) (lf 7584194665) (lf 7584194665)) (lf 3539313))) (node (node (node (lf 1122313) (lf 918813493921415184) (lf 1122313) (lf 1122313)) (node (lf 133603213615283) (lf 131953475846196) (lf 133603213615283) (lf 133603213615283)) (node (lf 103366625961301253300994070) (lf 765702099425329164) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 114852675792889672121417788) (lf 852028) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12013707411) (lf 1135007169977434136) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 963883575726997582) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 6272631656766815633428) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 1286173) (lf 918820091528314908) (lf 1286173) (lf 1286173)) (node (lf 12953526433) (lf 11946156082) (lf 12953526433) (lf 12953526433)) (node (lf 16846266603) (lf 801730900605157412) (lf 16846266603) (lf 16846266603)) (lf 3195211)) (node (node (lf 1026919682161262724) (lf 98961684070444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7315497035) (lf 6567779555349635563528) (lf 7315497035) (lf 7315497035)) (node (lf 16846315731) (lf 828755793951522858) (lf 16846315731) (lf 16846315731)) (lf 3383707)))) (node (node (node (node (lf 155655) (lf 12080930868) (lf 155655) (lf 155655)) (node (lf 10920940896786378440712) (lf 105558753935404) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998051014) (lf 765686707470549000) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023667) (lf 8707836073776157229098) (lf 2023667) (lf 2023667))) (node (node (lf 1812045835) (lf 9664364560) (lf 1812045835) (lf 1812045835)) (node (lf 64325524332597) (lf 9298059835337991585850) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972287513) (lf 828755793682972684) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007711) (lf 134153707094086) (lf 1007711) (lf 1007711))) (node (node (lf 810733704834072708) (lf 14362001432) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064487963) (lf 1004392885984198664) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892547) (lf 97866467393556) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 221207) (lf 900818886352863272) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 13288333382) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091627) (lf 111061680865316) (lf 139104396091627) (lf 139104396091627)) (lf 3277145))) (node (node (node (lf 1335443) (lf 14362632278) (lf 1335443) (lf 1335443)) (node (lf 33538124849165) (lf 138546787287084) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716463577138528272) (lf 74773770502152) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 140753999134936) (lf 129754318340146) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 81000833945388945089052676) (lf 102258474024984) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702591025317) (lf 119859653066816) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003407855771) (lf 1062950674377408524) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067521) (lf 134155183489116) (lf 8658067521) (lf 8658067521))) (node (node (lf 13745439023113) (lf 85767544471580) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723839311931) (lf 6980100108) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906676901) (lf 118757188632596) (lf 15906676901) (lf 15906676901)) (lf 3162419)) (node (node (lf 2214830105) (lf 900825483422728232) (lf 2214830105) (lf 2214830105)) (node (lf 119310502125705) (lf 16376389748) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211023) (lf 6789167522324991524902) (lf 7584211023) (lf 7584211023)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 7379400270195359711248) (lf 4764803079) (lf 4764803079)) (node (lf 1974417) (lf 7896071253637961613364) (lf 1974417) (lf 1974417)) (node (lf 51133264076883) (lf 990866691792273416) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846250171) (lf 129754720993336) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140957193) (lf 864790088797028376) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669491) (lf 138551887888456) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718491165) (lf 16375513100) (lf 68725718491165) (lf 68725718491165)) (lf 3318163)) (node (node (lf 6107144219) (lf 8855274910680699322396) (lf 6107144219) (lf 6107144219)) (node (lf 68723570745373) (lf 1004418176631062564) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282160193960349040712) (lf 747687705076613156) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440961)) (node (node (lf 1400995) (lf 688168) (lf 1400995) (lf 1400995)) (node (lf 129206375243915) (lf 1062924286097981448) (lf 129206375243915) (lf 129206375243915)) (node (lf 17248952557) (lf 118758396592166) (lf 17248952557) (lf 17248952557)) (lf 3277173))) (node (node (node (lf 40134926016521) (lf 98965710602256) (lf 40134926016521) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 864791189650931766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415315) (lf 891802890870751244) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245789) (lf 108858631045180) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013756563) (lf 900825483422728216) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 131955220676686) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 90169885884436) (lf 1827035) (lf 1827035)) (lf 3195157)) (node (node (lf 51131384569869) (lf 1080949679992766492) (lf 51131384569869) (lf 51131384569869)) (node (lf 614467) (lf 97863514972210) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 101166076067876) (lf 16040943787) (lf 16040943787)) (lf 3490125)) (node (node (lf 88859811120682653817520134) (lf 1135006070465789996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315628109) (lf 7969732104954111623176) (lf 7315628109) (lf 7315628109)) (node (lf 2007157) (lf 8707691958588081111082) (lf 2007157) (lf 2007157)) (lf 10939924496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483584058) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736873683535806474) (lf 109956800512044) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 5302231113) (lf 97865662087176) (lf 5302231113) (lf 5302231113)) (node (lf 16577880279) (lf 101167015591986) (lf 16577880279) (lf 16577880279))) (node (node (lf 80396297311661228071944203) (lf 131951059927056) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 33538661720085) (lf 119859250413626) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794139) (lf 990885382684229644) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 129755928952906) (lf 2105591) (lf 2105591))) (node (node (lf 98966516703364) (lf 85764860084252) (lf 98966516703364) (lf 98966516703364)) (node (lf 102816351084699) (lf 14966390792) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 828743699323617300) (lf 1925283) (lf 1925283)) (lf 3162407)) (node (node (lf 1319067) (lf 1135006070465789992) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 14093639762) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057823949) (lf 11006705700) (lf 132507057823949) (lf 132507057823949)) (lf 3440987))) (node (node (node (lf 872488965) (lf 16107462768) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059428) (lf 16912449580) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1728595) (lf 111059801817096) (lf 1728595) (lf 1728595)) (node (lf 140753864687800) (lf 891813885987225656) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 81000834017453136398098436) (lf 5637472280) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1098979476296319140) (lf 8855355999663247949896) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675162) (lf 118753161871372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050817) (lf 1099008059235991656) (lf 17249050817) (lf 17249050817))) (node (node (lf 31337759285257) (lf 6862999529118679597084) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064438813) (lf 1004403881905946644) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449944167) (lf 134150351650836) (lf 7449944167) (lf 7449944167)) (lf 3326259)) (node (node (lf 4362346521) (lf 981890277923356712) (lf 4362346521) (lf 4362346521)) (node (lf 14497161352) (lf 972892974609006674) (lf 14497161352) (lf 14497161352)) (node (lf 1974511) (lf 828753594928267302) (lf 1974511) (lf 1974511)) (lf 3195245))) (node (node (node (lf 11208302727) (lf 79167790317584) (lf 11208302727) (lf 11208302727)) (node (lf 32439284441139) (lf 918833285667848244) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 765693303332175884) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727732084829) (lf 972878681561825336) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10805715081) (lf 963869282075574296) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 963882476215369804) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733389981) (lf 111057654333452) (lf 121510733389981) (lf 121510733389981)) (lf 3211529)) (node (node (lf 12550643867) (lf 864776895999770652) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 11140849702) (lf 516155) (lf 516155)) (node (lf 13282160193960214593576) (lf 765702100633337892) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3547567)) (node (node (lf 55528357437477) (lf 14630469672) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314768011) (lf 666607515668217864) (lf 129207314768011) (lf 129207314768011)) (node (lf 7852679219) (lf 134151559610406) (lf 7852679219) (lf 7852679219)) (lf 3187075))) (node (node (node (lf 79791760605869320014209030) (lf 837748701165731856) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538930286643) (lf 113261912113206) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116164807) (lf 990882084149297164) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653533) (lf 1062968266563715132) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1220629) (lf 1135012667535654936) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 14362001492) (lf 35737953542185) (lf 35737953542185)) (node (lf 876645) (lf 9002749779680795328532) (lf 876645) (lf 876645)) (lf 3424537)) (node (node (lf 85837127663781805736230924) (lf 131951865233436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 12348809272) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 828752498369429540) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260753)) (node (node (lf 1035927981061849222) (lf 12214255660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306960629963) (lf 9002749773083725561864) (lf 130306960629963) (lf 130306960629963)) (node (lf 13724936101522781667380) (lf 93465468174378) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 837759151358033948)))) (node (node (node (node (lf 1335429) (lf 13423108168) (lf 1335429) (lf 1335429)) (node (lf 15771984011) (lf 963882476215304236) (lf 15771984011) (lf 15771984011)) (node (lf 5302198289) (lf 101164197019656) (lf 5302198289) (lf 5302198289)) (node (lf 16577650871) (lf 945853783786094642) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624369291) (lf 864776894657298456) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593222676) (lf 109964048269376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 104576584825608357357895706) (lf 11945787404) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 129756465823826) (lf 2056431) (lf 2056431))) (node (node (lf 5838659603) (lf 900805692213231644) (lf 5838659603) (lf 5838659603)) (node (lf 102816283967642) (lf 122607894986764) (lf 102816283967642) (lf 102816283967642)) (node (lf 1876069) (lf 9932603412) (lf 1876069) (lf 1876069)) (lf 3424553)) (node (node (lf 1269911) (lf 100061195714600) (lf 1269911) (lf 1269911)) (node (lf 4899528713) (lf 14764728412) (lf 4899528713) (lf 4899528713)) (node (lf 1135039063399416036) (lf 891802893152731172) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 702640708586242064) (lf 2483134469) (lf 2483134469)) (node (lf 1400975) (lf 7896026217641687826484) (lf 1400975) (lf 1400975)) (node (lf 102158438020455122562727954) (lf 9127657480) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 1062950674377441336) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 100059182366744) (lf 13892722831) (lf 13892722831)) (node (lf 1098979476296204436) (lf 963880277192114248) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51133398294605) (lf 134148203708428) (lf 51133398294605) (lf 51133398294605)) (lf 3162371)) (node (node (lf 48932092846089) (lf 98966515908636) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738221977629) (lf 972858889748545556) (lf 35738221977629) (lf 35738221977629)) (node (lf 6912794663) (lf 6272640672762163413028) (lf 6912794663) (lf 6912794663)) (lf 3211577)) (node (node (lf 12953329809) (lf 981894675969933352) (lf 12953329809) (lf 12953329809)) (node (lf 99739700883462732043010058) (lf 747672307484426248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958119) (lf 8707691956389057855526) (lf 1958119) (lf 1958119)) (lf 3342701))) (node (node (node (lf 11208417415) (lf 9664004112) (lf 11208417415) (lf 11208417415)) (node (lf 102816619602099) (lf 1080962874132299828) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610133) (lf 9932275724) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329366077) (lf 13556596796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5570207763) (lf 900819985864507416) (lf 5570207763) (lf 5570207763)) (node (lf 828762948696850582) (lf 119860458373196) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510666272924) (lf 129749620686860) (lf 121510666272924) (lf 121510666272924)) (lf 3178765)) (node (node (lf 12550627467) (lf 900805693018800156) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 14966669354) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 6789203550022498926628) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 125906229436549) (lf 837768490630152236) (lf 125906229436549) (lf 125906229436549)) (node (lf 8634058123378647646346) (lf 666607518621007880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 1098969576328986662) (lf 16443662547) (lf 16443662547)) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 900799095949033488) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538661834789) (lf 131953610063926) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191327264458147414166) (lf 828753594659684364) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609606975708) (lf 129749620686908) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 46732801187861) (lf 1080973869248479256) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511056563710483300376) (lf 119861129461846) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 106994141370981130044981282) (lf 747678908983590932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473693)) (node (node (lf 990879889489084564) (lf 102258474057768) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217785703672605851654) (lf 778300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722466349) (lf 891802890870947876) (lf 62129722466349) (lf 62129722466349)) (lf 3195219)) (node (node (lf 31338833174537) (lf 900822184887795756) (lf 31338833174537) (lf 31338833174537)) (node (lf 15839494349) (lf 747672308961034248) (lf 15839494349) (lf 15839494349)) (node (lf 16980549875) (lf 111062083518506) (lf 16980549875) (lf 16980549875)) (lf 1335336))))) (node (node (node (node (node (lf 286725) (lf 1335340) (lf 286725) (lf 286725)) (node (lf 57727112224777) (lf 1135009369000722476) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 8707610875103090622472) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135041812513980596) (lf 129753781469226) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 109960827576452) (lf 112159850332176) (lf 109960827576452) (lf 109960827576452)) (node (lf 64324987412501) (lf 105565599039546) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106603593) (lf 91266444738572) (lf 48934106603593) (lf 48934106603593)) (node (lf 1056887) (lf 120959567364166) (lf 1056887) (lf 1056887))) (node (node (lf 83418980840616371656237060) (lf 13825064984) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105565532897460) (lf 138554572243056) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876131) (lf 8707628896098669903892) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 270363) (lf 131948911886376) (lf 270363) (lf 270363)) (node (lf 127008023060679) (lf 129749620613180) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623630434348) (lf 1062939679261163556) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3408215))) (node (node (node (lf 1597575) (lf 1080977167783411747) (lf 1597575) (lf 1597575)) (node (lf 33538124898317) (lf 117653516222508) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583899665) (lf 891787497708158984) (lf 7583899665) (lf 7583899665)) (node (lf 17248985273) (lf 111062620389426) (lf 17248985273) (lf 17248985273))) (node (node (lf 42334217707533) (lf 1134992876326060056) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 12885590080) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510733373595) (lf 909828284765110284) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058960071049438) (lf 134154915053656) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14429642887) (lf 864776894657429532) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 122609640030220) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 108861583835156) (lf 7315693605) (lf 7315693605)) (lf 3309867)) (node (node (lf 1826959) (lf 102260219002920) (lf 1826959) (lf 1826959)) (node (lf 5973286921) (lf 15838576735) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 1062939679261524004) (lf 1957999) (lf 1957999)) (lf 3309923))) (node (node (node (lf 90169886703749) (lf 1134986279256260624) (lf 90169886703749) (lf 90169886703749)) (node (lf 130853293572238) (lf 7379562419573154644020) (lf 130853293572238) (lf 130853293572238)) (node (lf 1089988771729391762) (lf 8117540244724680163336) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315739) (lf 118759604551736) (lf 16846315739) (lf 16846315739))) (node (node (lf 1695887) (lf 360472) (lf 1695887) (lf 1695887)) (node (lf 93696104730989123407757334) (lf 119860189937736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556749) (lf 14764703756) (lf 68725718556749) (lf 68725718556749)) (lf 3260675)) (node (node (lf 84628054252200188107210760) (lf 7379535384781250838556) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33538661785629) (lf 122606552842276) (lf 33538661785629) (lf 33538661785629)) (node (lf 15503777959) (lf 7305658340891777351716) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 417827) (lf 1080976068271767592) (lf 417827) (lf 417827)) (node (lf 113813212455051) (lf 972852292208394248) (lf 113813212455051) (lf 113813212455051)) (node (lf 8657969261) (lf 1098969576328626214) (lf 8657969261) (lf 8657969261)) (lf 3178869))) (node (node (node (lf 13745036271623) (lf 79170474704912) (lf 13745036271623) (lf 13745036271623)) (node (lf 133603213631667) (lf 138550545711156) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 828752495148040204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852565098911132447113276) (lf 15838576700) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161191059) (lf 900822184887795736) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 13825114190) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 6567779561946705330196) (lf 778331) (lf 778331)) (lf 3326221)) (node (node (lf 33537050976269) (lf 112160655638556) (lf 33537050976269) (lf 33537050976269)) (node (lf 17248559289) (lf 14966734898) (lf 17248559289) (lf 17248559289)) (node (lf 15906726091) (lf 8707664933691781955620) (lf 15906726091) (lf 15906726091)) (lf 3244363)) (node (node (lf 1026919682161262724) (lf 963869282075574316) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5167996941) (lf 6789140484234552836104) (lf 5167996941) (lf 5167996941)) (node (lf 16846315699) (lf 101166478721066) (lf 16846315699) (lf 16846315699)) (lf 3441023)))) (node (node (node (node (lf 155659) (lf 13087703092) (lf 155659) (lf 155659)) (node (lf 10920940896786378424328) (lf 12885426220) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1071978770998050958) (lf 93467615510536) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2023655) (lf 1062942977796407338) (lf 2023655) (lf 2023655))) (node (node (lf 2885787659) (lf 1134986279256752144) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 113262180548666) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549287205854937160) (lf 93462515236876) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 974959) (lf 118760812511306) (lf 974959) (lf 974959))) (node (node (lf 85771907383428) (lf 14630469656) (lf 85771907383428) (lf 85771907383428)) (node (lf 67624059232307) (lf 1004393985495842824) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892515) (lf 7969795161945964691476) (lf 1892515) (lf 1892515)) (lf 3260709)) (node (node (lf 778267) (lf 918833285130780712) (lf 778267) (lf 778267)) (node (lf 7896134315035445444742) (lf 14966898758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507057873101) (lf 115459727441956) (lf 132507057873101) (lf 132507057873101)) (lf 3293529))) (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (node (lf 59927477723173) (lf 14362001452) (lf 59927477723173) (lf 59927477723173)) (node (lf 1513271052682756112) (lf 1062924286098374664) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 140753999134904) (lf 134152364916786) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 81000834017446539126980612) (lf 105557411561496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702591025301) (lf 131954281152576) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407790235) (lf 491532) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969217) (lf 15838576744) (lf 8657969217) (lf 8657969217))) (node (node (lf 48929945346057) (lf 10469343260) (lf 48929945346057) (lf 48929945346057)) (node (lf 33539064504365) (lf 134155384815628) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443547813) (lf 120956211920916) (lf 16443547813) (lf 16443547813)) (lf 3227955)) (node (node (lf 2214830097) (lf 918839882200645672) (lf 2214830097) (lf 2214830097)) (node (lf 14497161414) (lf 1004421477447696454) (lf 14497161414) (lf 14497161414)) (node (lf 16175194347) (lf 765703203097755686) (lf 16175194347) (lf 16175194347)) (lf 3228009))) (node (node (node (lf 4765048839) (lf 7600761199080276983824) (lf 4765048839) (lf 4765048839)) (node (lf 16174817425) (lf 105565196386356) (lf 16174817425) (lf 16174817425)) (node (lf 64327403610195) (lf 1062924286098735112) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846119099) (lf 134152767569976) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214731785) (lf 900818886352863256) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 9298239987019668127816) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788973043788) (lf 108858631045132) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3326211)) (node (node (lf 6107389979) (lf 9297996768450533867548) (lf 6107389979) (lf 6107389979)) (node (lf 95509714830349899919687724) (lf 1004421475165995044) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 108807456308923179341512744) (lf 8707610890496253411364) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473729)) (node (node (lf 1466531) (lf 138546787287080) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 6051198663690790535176) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541484) (lf 120957419880486) (lf 140753663541484) (lf 140753663541484)) (lf 3309941))) (node (node (node (lf 40134926082057) (lf 7379517363785671557136) (lf 40134926082057) (lf 40134926082057)) (node (lf 8929061900174174208146) (lf 105565330604086) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748119) (lf 909817289648668684) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067180253) (lf 1062958370958917692) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161240211) (lf 918839882200645656) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 138552290541646) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 7969732111551181389844) (lf 1827031) (lf 1827031)) (lf 3277077)) (node (node (lf 85837127663781805736280084) (lf 1134992876326518812) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1062972119552196658) (lf 680003) (lf 680003)) (node (lf 16846250187) (lf 7305739405685070168100) (lf 16846250187) (lf 16846250187)) (lf 3178833)) (node (node (lf 12282290311) (lf 864791188308672556) (lf 12282290311) (lf 12282290311)) (node (lf 6241755149) (lf 8117306057544056471560) (lf 6241755149) (lf 6241755149)) (node (lf 68727329169461) (lf 11408998442) (lf 68727329169461) (lf 68727329169461)) (lf 1335320)))) (node (node (node (node (lf 1106053) (lf 107215269298240) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 13422362668) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583948877) (lf 7969795155348894924808) (lf 7583948877) (lf 7583948877)) (node (lf 16577880247) (lf 7969822200036403380274) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476787339) (lf 138548129792016) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299813) (lf 131953878499386) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398278219) (lf 93465468026892) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 118761349382226) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 810733698323644444) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1004421473286946824) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 101165002326036) (lf 1990851) (lf 1990851)) (lf 3211559)) (node (node (lf 1319063) (lf 864791188308672552) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 14966997074) (lf 1646665) (lf 1646665)) (node (lf 139104396091597) (lf 129753378816036) (lf 139104396091597) (lf 139104396091597)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 16107724912) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 1135039055815114796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 50033618231379) (lf 115457848393736) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 909828284765143096) (lf 2056315) (lf 2056315))) (node (node (lf 9731956875) (lf 327704) (lf 9731956875) (lf 9731956875)) (node (lf 1098979476296319124) (lf 9298077857433082495048) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029609626) (lf 120952453562380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105585)) (node (node (lf 48929945329673) (lf 7084360458003596869660) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860077) (lf 122605479100436) (lf 68723570860077) (lf 68723570860077)) (node (lf 7986815079) (lf 7969939277134040809492) (lf 7986815079) (lf 7986815079)) (lf 3424565)) (node (node (lf 4362346513) (lf 12885426216) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 115455701016658) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 101166210285606) (lf 16040943823) (lf 16040943823)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 837748699420753936) (lf 13355786375) (lf 13355786375)) (node (lf 30240126951443) (lf 112162266251316) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327135158293) (lf 801722100888010764) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926889558125) (lf 1062950674377801784) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 87970662170760) (lf 12080021528) (lf 87970662170760) (lf 87970662170760)) (node (lf 135801968418983) (lf 981896874993287244) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 118754235842572) (lf 139103053766813) (lf 139103053766813)) (lf 3260681)) (node (node (lf 14698127515) (lf 105563585773596) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 14966636582) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 93469494558756) (lf 1925227) (lf 1925227)) (lf 3162439)) (node (node (lf 88255274378863047984037892) (lf 16107044904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8634058124478226456770) (lf 81372987424776) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 972868785957175334) (lf 7718199347) (lf 7718199347)) (lf 3219847))) (node (node (node (lf 79791760605869320014209028) (lf 7379562399781945344016) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339638579237) (lf 12214501430) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 90166933094412) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664527069) (lf 1098997064119550012) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29139004497941) (lf 109956800512024) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 14630469716) (lf 35737953542169) (lf 35737953542169)) (node (lf 942181) (lf 6567788569145960087572) (lf 942181) (lf 942181)) (lf 3490073)) (node (node (lf 121506572230805) (lf 138548935098396) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 14966784056) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 8707691955289546227748) (lf 1941613) (lf 1941613)) (lf 3293521)) (node (node (lf 31338833174565) (lf 1080963973643681836) (lf 31338833174565) (lf 31338833174565)) (node (lf 14765629642) (lf 6272640657369000624136) (lf 14765629642) (lf 14765629642)) (node (lf 13724904574675183108148) (lf 1062942977796046890) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 864780749122306076)))) (node (node (node (node (lf 1597573) (lf 13423370312) (lf 1597573) (lf 1597573)) (node (lf 1053944578863022218) (lf 13690830892) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583948817) (lf 7969822176946659196936) (lf 7583948817) (lf 7583948817)) (node (lf 16577896665) (lf 972875381952970802) (lf 16577896665) (lf 16577896665))) (node (node (lf 13624500363) (lf 900805692213133336) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740197) (lf 9298059838636526469184) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733439179) (lf 1062947375842476044) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 134154512400466) (lf 2056415) (lf 2056415))) (node (node (lf 5838921751) (lf 10469310492) (lf 5838921751) (lf 5838921751)) (node (lf 137451504287914) (lf 14965768204) (lf 137451504287914) (lf 137451504287914)) (node (lf 7315726437) (lf 972858889278554132) (lf 7315726437) (lf 7315726437)) (lf 3506473)) (node (node (lf 1269903) (lf 12214255656) (lf 1269903) (lf 1269903)) (node (lf 57730333745223) (lf 14967079004) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080994218402152652) (lf 8707755005684329529380) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 79167790186512) (lf 2483200005) (lf 2483200005)) (node (lf 1958059) (lf 100067638165556) (lf 1958059) (lf 1958059)) (node (lf 102158438020456222074355730) (lf 129751499767816) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599027) (lf 1098979471933276216) (lf 16980599027) (lf 16980599027))) (node (node (lf 1171595) (lf 105557411594264) (lf 1171595) (lf 1171595)) (node (lf 1499191) (lf 981894675970031688) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 13288128524) (lf 68725718605909) (lf 68725718605909)) (lf 3187075)) (node (node (lf 84626873552489231146975240) (lf 8855247889082935050268) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311925) (lf 81370840555540) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 6567788577942053109796) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 105563922071696) (lf 13422362664) (lf 105563922071696) (lf 105563922071696)) (node (lf 99740291179273090748661770) (lf 765686706262343688) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958095) (lf 11140562982) (lf 1958095) (lf 1958095)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 1134986279256391696) (lf 13355901063) (lf 13355901063)) (node (lf 100617462112403) (lf 1135006070466052148) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045589) (lf 972858889278226444) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329235005) (lf 14093533244) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570453523) (lf 918834384642424856) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685277862) (lf 131955086458956) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138553297944732) (lf 134148204068876) (lf 138553297944732) (lf 138553297944732)) (lf 3195149)) (node (node (lf 14698111115) (lf 109961632350236) (lf 14698111115) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 1062972119015325738) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 801730897652367396) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 98967120789636) (lf 864790088797028396) (lf 98967120789636) (lf 98967120789636)) (node (lf 8634058124478159274122) (lf 8707529810309797806088) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 801734196187250730) (lf 16443662515) (lf 16443662515)) (lf 3506557))) (node (node (node (lf 900799099506311300) (lf 109960827043856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661834773) (lf 138550679928886) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 91263491948556) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606910172) (lf 134148204068924) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 83417800140907063963435012) (lf 1135017065582231576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106115288719541) (lf 131955757547606) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892581) (lf 6789167512429386874900) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 990879889489084564) (lf 105557411594280) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821732469624815622) (lf 1826876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792233005) (lf 909817289648865316) (lf 68726792233005) (lf 68726792233005)) (lf 3227987)) (node (node (lf 57728185999399) (lf 918836583665713196) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 91268592222216) (lf 1695823) (lf 1695823)) (node (lf 16443662517) (lf 115460130095146) (lf 16443662517) (lf 16443662517)) (lf 1597480))))))
set_option maxRecDepth 524288 in
private def p28394 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52360c6c100291af635e80149ed30ff41ee431186aa0c42189c3550625126e273849a88cf13a4233446589d21192234c4e908d13af62108ebc877b0db41de43c186da0f021ddc36d077510f61b7843c9eb3072c7ac4f65839a3da279cc3751ec93c3e2a38f0e83e7158479c40c3818607ca789c5e91e253bb62938eec9dc3073c7704f0186d63c0276ac4d71da9077e02281de83c307240f044b189da12c21efc37307bd0f661b983d887af0dcc1eb4ed1839e3b42206c4f108191046278841088870dd422141f5839607d210fc1cd043d09a60e7826884db073c136444b86ea112a222c37508890e4e1b88392890713bc241448189de120223fc4ef08fd09c60e7827084d7073c135426f839e09ba1cac37107290e461b88390871b0dc41c6438f86e20e3a1edc37307b50f761b983dc88930dd4224447b89de11ea23ec4ef08f912e627684b8896b13b425a44b389da12ca25bc4ed096d3b1e1b98ec69f1b0dc47c64f5786ea3d5a7a2c1cd1e89079629781e48b1713bc2c54185839e06127cbc0db04b23c9408246f58fa61bd27caced307651c763e9871c8e731f4c39c4f9382aa05ea6e5cdcb1ba93e4637887ce9f1f16342c9851a9f1b01842a383949f17073c322863f04e13e2606180bf00613e1e00f850503c53e165ed85ce9f073e0c227845d1a553e0e74b84571a593e0632184d70cf9111e1ba84469b97372c22b8cfa9eff07240218f5909fe078a7bec1b10656052c0b74f7b88ae3a623c8c4571d351e1e0af80b703511be60a584e91ef210dc3c887930fca1f7437c878702de062423347018eaa1c027bcc14f0c7a10dc24d4f778c8a0c7a7bac21b063d3dce6c78ced08aa364a5edc5b10b5e146a5e4cf73179205ac0b68bb897932f6c0b38bc89ee72f545e1816918553dc602a8f6f808201f27b6cd351d4e114474f44478bd2111a7b5c4ef0c320e1c240444781e2111a7b4c3730ae6146a7b3c04300aa01f27b2c0e708913d8e00f802700f93d867aa8f589ebf01040878f5d804601f27adc271006208640ae83229eb301540fa4f5789da13bc2214f558a8a15043534259838e0962623c37501ce111a622c6450641310e6218c4508a2311a621c45b08aa310a783c6b31e0d3d4e35a83689ea30dd42234f4f8a5a078a36cc7b10f3a1b62762c6a31d893d3602080829e970b8c09280829e9319141914f4782aa06027a2c573013e087a7a1c08f0abe02ac36e895a9e8316f42dc851a92b70714047821690f721ec4ad80a314253cfe75183a31d09316679f813d026e316279fcca9026a317a79ec3ef07ce3a4236ec7210db933fe6058cff026e37a279dc69b0d2618ca79cc1c50126085a378c79d0de13cde284850b0ca13b4e2a38ed29e6b03f40b74f338d3a1a6c0f882e51e63068c12341f38d3a07cc1234f2f8d6a19fa796c6ad06bd07960e482b103c93bd60478ef49e57149432e85889e53149c2af81c5011e3bb410a8f278e421c22792c72d0dd53c8e78686b10d4d3c8609b845d02053c7e04982148e5b1f543964f1d9e3a15ec2be8ae09e3b287c2bc8a349e37072415581e5808a079278cc0bd01ad3c5e78b85290a4e3aca78bcd970a4a366278ac51b0bfa166a789c0f108950b161ab82c49e230dc402d80c707293c3e1648ed29e1b190431f851a9da7072c7694f0b8c86135c33f440f89e2031c2074f098c9a3c1e2d786a69e0b13b432786a6830b17a4078826c8307060c0ca81849ddf13f4777858894d70bec1798a6a9e07148c0ec4f018a7a013c1bf4eff80e23bf638586d58fae1b5231ac6450d4d18c631a86950c613bee35986789df31edc3864ef78f0a1f943794ef5806a0fc406680ae9de7157c1158ee49de313f4777c7b30faa1e82776c1c1007a08c40ed47b78fa21eda775c65d0bf13ba62e2854e9dcf187409482e09dcb17142c24ee3804200640404ee18bce193c1374ecb88ae037408246ef8a520a6c0ed458b8c3a04a423f4115820a1c3c088c7bf0ddd021e08a801b0221021604380170109161e1b98eca89eb162c27a85869dbf038c0864ecb8ae6027c1ed47ad8c9a0c7a3c0c4f90a9d038e07180e103511c562a886838f021c52207c5bf081d104e27885bf08251a0634086930d051d8e0e782a91d951c6e278840e8da31b4438d475f8f3a1d7a3abc7d50ec51afe35f87568f031f543d547218faa1c82364c6c90f011b0e36187ac8e631b2439847598d861d620efc1c90556077a76ec7670fa21dfa38bc7d70e2d3b6e2968eae8ed707240ef46cd8d9a1daa0f1c1c903c51cbe3ea87148e471cbc3e8872283cf07240f34ed98a761542374c7c30dd116960918127006116862d285010b413b5e092812100613b56321815709693b4e03081f48fb31cfc3f287d886c30d4c1b04ed1854203941364ecf9d9e0cec1938a029d9f2a1c1978a0e950b0cbc5424ecd9c8e11347224ecb81ca177c1364ec9832e06740c04ec782a6055c1ee4ec582ee05e40d44ec38332067c0c04ec1874a39920ebc1c103ad35a66b48ec11d8a362413b8e249ad33b0c1468275051235a2762c27b0522357a760cec11d873b0c14082971ab93b0e6bc827d1c313b066b58e13050a38fa75fce3b0b8a38f275ec41b15a13aee211841511153ae6210841715713ade75b8eb9006a00e46294eb99d6e2f3c01e8bb89d6f00dc01d803f1775) (q (ReplayFast.packedGroup 6 0x173a857cef11dc942b614c81671d9542ae2b4859ea153186428d50a78a1607d208ac29502ce04540ed50a58ace0f6a851c57307b942867da81d69dcb0fc4772509f845e32f284ec6e70f7a413a84dc3f1019a02d284cd091212f1adc353509589b6055c271509382ae12e2848c6110925423e34882c6a09f15742e2904ea11b14e41d1804d06f9418e29c83a320c53bae14c8eeb02ce1f3c3788eca92b7157c115895aa117191433d50898a763fea774c3a91dd1421e38b86c0a02318748085085871a0e5402b83b4a10700f401c8bc4a103127c79c507f8a5217540ec82590e5a1c2283ec0df0bae10f283dc67720f314ac3035077826e01ca83ac00f04b541ce19689dea0e3096c39a87048e871cb43a1506f81ce043a836c6bd0dd541ae2af85849dd7115c2e98eeaa0d3140c28885a2a0cf08c40eb43c1892e0f0277ccef90b09418e0269062a0cb01c436c854ea0c710041be4727a0621c9c3729032a0c317747a8505f8ebe1c0a158c52f0562079a82ec5090b45416e2e085a0a0b313fc284859ea0af03941385055893e110a829c0170046044a828c08f015d413e1f28584a09b3ed42a7504b8abe1c1a81ec561077d1f4e81e8f910fa540f6290828720793ede2918fb70ea941263ac86c0a07b175481e50479d762ae420c887ea08b015c04150438dca02ca1bdc53906f54106235903f80ae0e4a81ec45d0bed40ee07885e904e140e681780aea06f14bc0f150358bbe09aa819c08f016540c6185855f12b540be370870ca05b19dc303437f874614e4026837ea05711ac623443b8bae037c21d5029819a2102813c01b03cd40962ea85f6a047010c810c52f03cd407e5658ab9083e21fa7dec5e71f79199631d8664a03b067425c4f9f8e3610441e78f9ea03706e40c040b982c2193c25a40b7816e02e40184311829618ec18850198c360b9280bc60b023e0b1a12fced70062097c1704d19984604dc68c5015898a130457d50139e8a073425c809b02b6087c2898030a02304a424149f38232046c4f940ef81de03ac0d4500f83023d1c0a9821ea01b038c805c041021d40260aa81a89fab03142d98fd4a00f0554191500582ae0f2425b50038b7e031c2084f5b81823d6a162c11f058940061528fb89fff04ac0d447418e821d2a7fec15518893cd60a684c11e693fee02581ec9ff318e43324ff7808201fa7fac12105b93fce07282688e7704a424046918e761a42162c60b05893fc61e186930d2e12dc7f7c19f0e3505c638081709fdb1c043314feb8d861e827f4c7590dbd3f9e0c18ec30302035c02080791f9d3f9607181129fc701043d380309fc31e9c03e4fdf8dea1d341b14f618c863d827eecc2f1b8a07e46c34fdb8082044a7ecc52f03c13f5e021852d03cd3f561c284109fa70e041d74fd1886e1262189c14b06253f3e0a8815300610c4e19c83129f9b04640a34f819f0205fc7e5c5dd188d3f260d482d5048d3f1e0aa8f489f8b1a5434d867e9f8716247e0c6e70f793efe30a86a69f7b178c3534fbb83763d1a7dcc04503cd3ede2a88fb58d861c2a7d9c14b065605c27cdc3451f350c4e31d8312830b06141904fb18d5a3ebe1b08fad8cca3eae3df874a8f4b1e943c484689f53055c7b04fa78d861ed27d2c64f09713e8e08f84689f43140c13646f981f2182c37c47018e021f820a7c14f0c7a0c4a7cfc3830a353e7608d81469f371ab41b04f998a5a07827c1c157096d3de62a383929edb067c06b449d829a131431c849c8fbf1d1c3ef4f61878612da7adc3c701413d0e1e1840e9e5b058432784b69e5303e40b74f2183623c7e35783608e5716d42e7423986c208e4395874e9e2b010c0f347c58ea61f12783c6f70ea13c0e1fe83f90786137a3d3c05100a606a20c9c1930f4d3bd62d984108fd716cc2e747e9870212023f3c0430ed51f9607885e904dd1f8e0e78f5a8df3130437c47dd8a563c523edc1cb1ec11f5e1158f428fab3e0c7b647d3806e3c823c3c4ed0f0d1f462738f788f9b190478347c386a63cb23cfc2311e511e762b08f1e8f2f08ac77a46ef807e1bba3aac1c11e050d8e1a98362842f071410b4215838a08521bdc36b06f50dfe1b5837e858f0d5c16341ed838607b20f5c1c303d50efe1b683be83b307040ec41db8382076a12dc1c704b50d7e1a9835e86bb0d4c1ae435b86a60d6a21dc36f08750df61b5837c88730dbc21c443f86de10fa24ec4e70939126627384988ea71d543a9473b8eaa1cea0c9c79f03251bfe3cf86fe8edb1e7c3b647478f3e1e5a37bc79f0ded00563a380148e271d1c38946e78e8e1b9a39ac7470e691b2e3ce86ca8f1f1e743c747778f3a1dda372c79d0dc91e0e3ce8782812b1f0c04a47c18f861f02395c7c30e551cde3e987368f131f4c3c447bf8fba1f6a3c9c7dd0f251d063ee87408e531f7439447a38fca1e8a3c2c7e50f091cfe3f2873e8f531efc3e6479b8f7e1e6a3c6c7bf0f191d163df87448f331f443cc47738fa21dca3b3c7d10ecd1b863e886e08ee31f5c3b8473d8fae1cf2383c7d50e0d1af63ea86bc8ef71f543bd46918fd61a423d3c7e90d211e963f386908f471f8c34844fd8f4a13f23d0c7a309f91c1e3d084fc8e0b1ea427e47038f4e13f20c9c70703251b6e38281928d9f1c0c0c940958db6025200ac6cf00291b2e36580148d8f1b1c00a46c58d8a) (ReplayFast.packedGroup 6 0x43b644e893701f6255260bcbed182e09f461450a7864e0cac49e4fb38b6e146a7abc09d094e0f72793c6b10c593c4e0dc8f1896af06ec1b44b1d88a211748888bac95a706c47d94abd87ca100456944fd8baa096208ac2a304d90366888904b023a04545cd846301b242742778abd09fa0472585c0071615045608a904b01b2273208ac1150a5e442c58a820921da2dda08acb57022a001c3148b1c822b03645a58523007e43445cb8b7f164a037408a4b57840a2d2a3cec28f03b11bbe3778b43052a2d8a377c28304fe2d1a27ec377075d079e0e086ef1e4e1e7206cc1e701b2434427e828f172e2ddc228862917351cc620b89ca89fb036486881e7007e148c08e8b9708a22e6c3148b77040a076438586c30a460f041cd855081b3079c01f8523038204741b583c109de13b42788b57175a0a6c22b8b9706ea3c4c2228f5716ce0364014850b0ba214441ef8b93214e2c547ac82bf04b21cc427e823b0ac22d72853c52303820dac02690ff0e121afc35e8707077242320f3d10d1696429c27784ed16ae2e5c2228f570036008c28585032202079a853c1a509de1a8c2768b57172e0dd478984451eae0b8401190a6a22343445cb510f8a5e43b2886c11d08ae11445a58bad1736442c1bb84ef0762124a885c52f2209442633d84dea20f00a41ef504da09a076208ec4ef09e20472882c04303c5440e1569022a2030c040fa50ff840e0762875c52f054e3c52873c72f0da52c3e0fd8207161d434e27784f121894326864827705122d8a864cb7104fa2d8258dc0e516353fae2a6855d1fd542761cf8b9aa097001c5924fd7838a147c82542a581ca0a94137850303cd2e060a18f0706bd2c660038b188f4b01140f1400789da13c400387a51702159c1ef80191fae4272857c0290032043a84ecf4f16612e065c08b3a9713131457b4b8197462ea400390e11702434c34f81a1172e174c2eb8bad16ce0c8c8784b81a1a6147c8708b5d07822e5c0e2822b0abe0dbc8574b59808a1daa3d2c7a51752001c87087a516b22e8c35286990b8a173c5194b5fa1c22d725acc23104462d7a3d2c0070f4a088c11690e116b11e96276800709e2159c1ef80290112006486490ef17462cec5cf87a50dca1c44879827302251e961f0803d016605b45bf42b1845a0a5c8794013880243aa003c01316761e941588ba917260fac2ae8091000e2e8c28f84ed1702194c2c487bb0dca02cc0b283f909b92e060098b3b0f4a0ac45d48ba30a3e001c5c9809107d613b426f8165213a02ca370c0411eba044a004c53b009608040f54007972600f45d483eb1696157400480071746147c86983c1172e07945d685d31dde19745bf42b18f4a2cec34c86a30dc22e241168b51008a0ac40ef862e8dc308cc5c083eb0f4a2e8c35286990dc11e9659d87a516122d2c83ec22d16fd1e9600987a5167540062b4821e8f4b1e947ebcb4b161301147a747a58f4a434c5d184ed007a2c2433b84db09be0f840b28b9316ce2dfc048827d016640bc8794b09975a2e8c29181c10f4a2e4c5cb83c116ce0db42eb828521e61c24383856116ba08ec58447a58f4a40045a547a597461e94584c98503f62d5a3d2c23b130a08145bb82a10d3e068416483231fe51b862e783f90cb3171456f465581462892009c01316750fa6277849280272e7c1f4801321fd17c627784f10dc1004e0098b928a6b14b478d43c189de13c429d8539023b2d5c7c68b8e80272eb48698b9708a6174c5d18521161212142728fd700262d2c0e0811d09f215845ae90e70f921b0c2a881fb04762d5a08ec453092e174c290836d07821da436687a90d921c0c2f88439087a14d429b85390caa196408e87a48027148483e8b6708a6125c2e9836d161213948808439087a004c08e910307821da436687a90e0617c429a85370a72195432c87a4a20715748008ba8a0fb114c2e9907d22031dec3e390e78be2197c5bf4fd7975a434c5cb84530ba62e8c290809106da1a6435183970c5e440c5c783a30a722c5487c8b570386013c8808b6720fa439c364803d09fa2d2c2ae82ab1fae2ea2880c041033606840729100a207434c5cb809109de066c0d084f11f1a0e3c5ab80170092008c02b81c3162a00d48738b6722030a840c0810ca1cf0db483e80df21cd43fe1f490fd8d321a8c31650fba1a62e5a87cc04121ef015404150018a5a40021f4cb9f17260fdc1f490d109da2e5c24b8adca1eb15a42ce50f38a4600f40ed507d892e41f2878c5df01ca0aa413750ef87ea4322876c2ad03c126764d882f1133943ae027853d06f943a62e990d91d95439e36486c6a1cb1a6435182e70c5d1b3e3c486cea1c7140410f505d89fe4172870c4ed09e2437e04f857307bd43762ef826e9f573eac33050cd89de13b486650db81ca044a081c10321b33e442fc50d7833606840c046e1875a4312362c6e10d890d76357835ca1ab3eac33150d389de13b486750d18bba3d5a867c0e7088943361ba8f12a197010c7a74fb98a5a3ee2864c4ed09e2431e2b383d6a18b015c1c750c38c9e05841914faf8d5a18e47d74f7980c23de2860c6b70c6518d635986349e4b3c9412d50bf81de3d427b6c1951ed942f602781ea878302441f483c0a17708c43774115845a045285cc10502221b8a85bc77b0dd542d605c83dea1671adc31690b18d42))) (q (q (ReplayFast.packedGroup 6 0x1e44678520b9b1e33b422b8d98a413043c15d5207958a122447d52058836272a901c9b7123e0cac4d452019042108441a4db99b7239541008c1e9d733ae455951ff8c063c9a6d7cdaf0402081c69e4daf9ab607e46d751fd981e0ea470251fb984a47e61d48e649c1f088c70751f380963bfa8f8ccef026a35ca77fc0391dfe07628e1c1cf238547062f491c0a3df00fc5eb4fc38abe08ac0478fc3015d473e8f9895688d31a94350849309ba47bc234917e950347c44a88a09066a2a028d4d1cf235147de34e86970cfd47d65578aa108422a728f9ca87066a283a8f8d1f106820cac4fe51f192520ca44a351ef833a124c26e84a3090537de1cd8e40997732e41188d84950732ec6fb82231b0d27fe195834113fd281619a8a82929b03bc2224931940a24c4194894c9d733ae456551ed836a1fba0c3c6a5030d47ae54e916ba2d62aba8f4c69d0d2e0ab433e41738a4605ca8f3c6af06c547960da814094fb29f41788910a3c7039408751e1a3b2252c194892e8b931abc2e451df826e34528eec6970d42476e301862e940b0d041958a04a3b30d041958a0282e7088c0b951d799ae0ea45e351d5832e068c06b51d39cc60f8c72e51d18d4a472c07182baa39f06d40d888a2a39b473419683451295473654c832b12ed126e31c814d098a126a8e5d1bb04e13ca602781ec8fb3132c79443138fb20c4a69bc4371a6d472620c8aeca38f158c2cd51c59a2a384c1418d6aa38746ec01851c181e211228d1c25d23460c828dfc55d1ddd446e88d8878a2ff1a74350917ea37b23ec20d890693f705544fd8320a3771a940749168a373255c5438339156146de29f8394a36b177c13651b3817a104a55ece37157a38d28d8ce65075630928d7c02904dd46b629f838c9c3309fc70c51ab9c7e34541438e12a35323cc0d68956a34f2abc55284171541469645180fd11ad468e0ce82e0a34310d405c47d98fb219920c6c34101f213040c6519f80a604aa4c8c91701f22642842d085075d467686184dca33703dc19e818d835a06341af519981f206d41a284cb0f8606363a687510dea1bfc0c647438e860d42492c92512460cac4ee4925867a0c9c49242678d3a1a84133919905c91c062658700a333067419251978ac616728cac1cb039e0b7a0c6c18d0285464e34e86970cf546462b1859e9f6716ec7d9518f84ca0c828c6c6a501c6043a5c0c2f717010b16162874c924f0d2c4934b81836a03dc19e8b80a3170dd41b8847aa313073c1ba85e90a35202640388090a35461e13082e0858b182c08f869d0d421e2439c82c4a30b02c445d9183918a03f444d42c588ce0b1421a82530bd52b4e0548ad2a2ef12048bb847aa3033d4425c517f897245f60ce84828e03198c380816ea2f7285c5128415143d45e61a2892e9f07135c7c140a5814a24a252ec25d1dcd25b609482e4927f047c233479392da1e4c49f496d81ee03e452e479381f625b2058c7930162248a3c9c0f701f227923afc3030c5d1a463af879286af0d5c3058691202d3bde77b8146a2ef048c22451759e0e4432556c4bd155945ce7c683b0a2e31ce4163516f8746362a8b6c0e3025545ae20d8aa4a2d303b40d451678836289285ec16102b21122828c12905c51e4e29e90bc83131e4c3a5418781de11220b9c03d02e641420bac03d000605ce81781d682e305340b88ff8829305cc0c38174828b05240c48144831b06340b7516580c216fc89051638972137a8b0c4bb07f9457e02e81f4a2bb014c2415147a28e365a8adc57b0afa2ada8acc1610649281e02e8a06a2af15ec2be89c8a2ab14ec00486830a9d454e02f84730725454600c80210105453e3148530a29b1d3439b829ca2970bdc4bf475f8e321d7c7804a07859e07d2496c739202d11a623781a886f30de423440b581ca09b2058c0fb1259000e05a8003016127ee150817a86670ccc19f8327140d0cce4fd8333142145264bf8989065a25f28a3c3f118d541b68368104a1cf439c0385145837205ea4edc987138e15fc4ed514380ae0e428a0cf4507f144fe2ea80db04b544f64dc834d123544ee06d84fc922b262448a834512fd43a622b90e8a17f434485f472784661c9a774c51f1dd141fe142907e9dd71494775509b806a426a772c51f1dc943fe29190fea0cf00f4833479d807e1e7285dc1c1217542b601d90aca09f147c8275031845240c210ac22b042942261a08f20a00b0804844431186720c427d4c4d520093e6e0d88f9a9ec3134c7b04f7589aa3ea2326c64d1ee944e607a904a9dab13b476a513782aa0c9210ac08f0abe085289ac49f07b93f9e0dc8fe6a267015c1d68f4c8e77187439d512fa25e2b1a80fd127203d44c60ab84b4a25f224c20e8aeaa25b1a8434e85eb17b544ae02f838e9e7f3cfc61c5129833a065c0be5127a24e10742138aeca24f222c20d8894a24b15ac1ef512389aa1122890c53f0721447e02d81a89d773aec443841d15a1447688e88950842221a88ec42708462b7a88dcaa5083a2a7288ccacd15f612344894d639ac6343c13e8cee9ac70a5413f8d629867044c0be439d873a30cc1cd8c3c98670e7461951178a7607aa1cec3a9073a3a2288ac2a102fd444e7de826ea22313c405e81a8a21b06d40a150ed83960dc42a38f0c91e31e643bf48cda1da233452580f711e1233607e80f91199) (ReplayFast.packedGroup 6 0x17862f285e10d4d49762298d8ea4b7176c2ec86a6a4b304240858f88a4af0c84079864f0c92110a92ac60f0c1a146a929c6b9060a2d5a928c6b71f1e18342fe862ea49f1844926c3810fd2068c2084f079e0e479a343c68706c5492e321863f0d361244793860122ee0e1c78652498702400a923c02b07b949160dc80d6a48717f479352418d66173a03bc47700be0e4a03ac6110901000603b800100e948fe0858182a47b159c1ef523b8a861a9a917ceb10f2234c23efc1cb048d016e02d838e8fa31f7c3e850d5a1aa0d82839cea908aa3a6a542d0730819290e2ee844293cb2a1452189e5064e2802521c33b0652290a542ca0d150a292a916c4ff0a121672040c08100a2015c208522b9ab608a46c250738726016c38d49ed93ba41cc4f6522580ae02020b8c1af069a028c0b852038d3a1a4c2e7410781b22e8a080c107000a040248cc32d1231473684a914509c546361b8918c9347246c4dc8339134546e68e691b8a3bb2c0c58384c512e947465668a9d068a257a7f4cfe900053bae01d8eeaa30f185c8c350ff807243fa833c52720cd3e0e3218f82a0a318748284fa98c963ea2838c1c720e1457602b915ca07b40f421951cb8aae087a6fbcdf71c9546ee8dd820503fe35228ddcda103ee375a024c04923b9463629f851a9beb48b46fa517d9c9a0fc46514ded93fe37b281ec7710f69406e0ab901a9d7b07ec3484eb98036008c04140498b6a0122647c9ff1505319620b8822841b083438e874c93ff3194647492b941627fc4954e0f9b4e383c66e4df599960f9c74a4049809248aa632c233045208bc6324c8f9bea31a41128c8e9beb08c49174cbb8b8a32ea4fdc01d004a020a498c057224111a61628eb88093012435091fe882b361465c82231be9061e7a283f68093180c02490cb030d0b1675e841515bd063621089d6830f0b1402485bd0b7e450c124869d0d2e19f4242856305ce1a940c3859909a6136424983010fb608fc4fd818d126211a24fdc69d0d423ddc191918922f911a66a59224831b2b2c81e8a9d0d5e257c5608a17031a2b1a0c3c049058a45442df90a50d3a1a5c33e85bd228602ec2b186a50d42167c28185050a0e035423489fb09ae124c0c383010906472c8e8819d1fc60aea20acebd082a2bb27ffc1471e0e0d6a6ecc53f080a450a261c4c315ed0b1612482c499f7352c6bd8def195e088c4c24c4d999a317422b8cc2902f39a472f84571a3920166268221045a3242162c6030092432c06a80d300f601e41218f8719f60a8416284d9228a46440a9850523850b1667d91bb0542121417386a506021244223812b03520b140ae91c30ffe352c37c896b100a0d0440b46f99b96482c4da81fb0f223ac2162c5632396140c2cf84d3058a473c6a542c5a352247c90186f906b6267c16289d09a9736fc6bd81fb1cc933ee35282bb01c64634248830102ee3ffa4dacced136733ec0fd8d30932f320463581fb199122be6e78d9303f63aa2398c9d70e6227123dec6e70f7a13d237cc997139a22bc4d189b30df226d2024c5b500912fbe5f78d4b040e07e46ec523994de0bcc47952379b6a306c0fc8d6aa46b12244e8522b8d3a1a5c91540498c061a7434b80490cf53bfe29183a3009a3bfa5decbcb03fe2ef2919c2fb05de238a4cdc8b3135e0bc44cd4c07a466313c0ff8c06a46708240fe8dda9bdb35dc65682231bd948c66248c0103f62fb2873c03521cd48be11582331aa948b61f283f11981334e1f883e519a548ae301867a8dbb1e5c36e821488cb046c2324c05980a376c6d381f9189d30166028bf303f6301a602c207180948a660f83a91ca9489e60d8db5040238ea8f4c1b923c302ec06b51cfa3c2473a8ecd1b11cc145ae4db891f06822612024c04923b93df6037814680930c1411f80bb0b7e1a747b680d7064606e402491fb126345ac498841b23b225a2024c0bb01ae06e40d5869d047e3db419185bf05ce090c02489bf1502483c8f48a9d207a12ec1ad875112be2a2c56086ff01f23df2912d20513ad40f68de88fc8127024c81e404980920ed2626cd57044e31aa601ccb51b02088c6f84bbf84422efa5f7cc0317de07ec62640498c060122911cc7703f2321a910c1bd1ea50126024921f8d2e1a843174f878d3a1a5c33e40498ac601240e48f4f1f0e14b414f91e90036167c269869d0d423d042f584910889012612180c9092216fc05d823f01ae06e41d891b70046012400b810e809309cc15d84470092484c4e6920f1452478e90f8bbb03ab089c5f14049888e3adc1cb83b1236e0124910920f23c628a46d781d5044e3692910c9cd00e2372c36986d50e5e1c2c0f584f303b2482a90fd20d04462fda906cbbd03f62f2a6d2cc770402318a6a5cda50402352a0eacdaf03aa47cc1038223190d478e6e581f9241935061b883b0980b353c1008da697f70af48f182b497e30af416482ba97c335045fd8bf117c207fc5f34bfb97f608140fb8c0497f72fec6104d419a8208240fe82031a99350690f8d41040235d290fc20703f236ea90ec5230a4e3aba5fdc1fb17f5486e29d921983f63eda90bc4770971485672784571c89484e5eb8c4108ae30da8f9c1f923e548466ca8d4504022faa5fbcc1303f62fda907d20f185a2fa40fd8bfca41f483c6c282011a85483e0fc82071b8548366e582011b52)) (q (ReplayFast.packedGroup 6 0x1dc43bb87b50f62153427c8581086319745be442b8f1e01fe5d3807f08620f845d5842b09a22c8c5c883bd0eca1d643b888851626133c5c683ad00ae123c5ca84571e991346218842b00fe0f845d58b2317220ef43b487650d921d643b8900d110a2e54589848f171a133e1cd837a88572eac218807f08560fd42b383e1056213ac2748b23173a133c5c684d1162622143b7877b201a2e542358ae524f5133e27584e707360dec3ae875b0f361dcc26744d187ea2e741f084e70c2a2e54806877f0f3213440b492768c2b0eb427384e908d643141e18af288570fd45ce845f08a62ce45ca842b07360ea45c68b132056142c30a442b87c20fd45ce8453172a117c59c80e7164613ac274878b08561dbc35f837b171a11ac22283c315d11e2e0668b1321962d242478b8d06f61d843899274891f0eb493f407f88622eac03f83f50f162e6422c8b9c80ff0f8427583f717320e945918b91077a1da43b2878d0eb21dc4247837b110a10ac22e844f171a2c4c0648b39172a010402b906f00fe1354854478b973210c41fa856707c20ac427584e7074a123c5ce878b0ee61e64267c429099e1704329859c910b13ac1d48884a083159c28d4ad58ee61d6a442c0cd08551e0e2e586a68eaf1e0c3e74615875a4102218d0b7174e2c8c15884e709ca13a4218876f0d7e1d5c3bd837b171a0dc456a8b490392432c58980cd0c2a0f9c1f78b91173a159c2cf85a30b96173433786a70a864a0c28d4615839213942748a1f077a2e442b3859f16fa089c5ad90a30b0e1854126888488630ac421880cd1626432c56a8b48886313ac218842b0b820f9c2cf856717212b561588bab09ce139427492810e121dec5be822d143e0f9c1f78b91173a159c2cf85cb0b9a2b54941c5d11f7a17845b28b9501be10fa940d275175542a627584e709d22bf41c08aea8c2b167c2d185b30d66190c3538615215142de5d5839707360ea41d28ba7171a2c4c5cc90cb169249fc5ca90b708ae49da93fc46b092541160219044a16f40343bd87c70ba6148485b527389f216021ddc4eb07ca0eec21487710ec942b627584e915d242062d98ecb8d6e173a478c6b70eeb184431645858046043a247c4e9091d10e627585c507e208c421487710eee1ed43d8858509f21532158cbab08721dd41588ba70f1f0fc459142b187c23b2c281852d17422d2459183e717222df415887090e221afc378878f06f623c45c68b9924fe2e548568b39210203240668b1300ae0eb47fb50818a5a2d245d08b7d05621c4438787a90eee0a5c765851d09d610c42e090810ca61682840c5d30be52b562e083e7172213ac38487110d7e1ddc3c7837b086223c45c680cd014e2e6458983ad142d1dd621c8bab0eea2c8c5be852d16922e84765850309d60ac438487110d7e1d5c3bb878f06f60ef42158b8d172203341fa88f116262b545cc477d8b8a2e823bacba708722eac765850309d62c8c3be83f9174214c42e284290eea1e344788b991d962e842758ba70b8a10a43b786bf06f62e343bc86e70e5e416c589879716b608ec0048b54a0b7010c02b83ad01051df65d38bab1d9613ac3be842b0ede1d5c1dd8b910eea1e343bc86e70ef61afc21c85030a02139c2748ba106f62e344788b9915aa2c4c3cb803516b6027c89a8b950ba610fc00780af04662df256ac3ad156523c6274848f08ba113c59c908117291df65d38bab1d9613ac06480cd16262e8429885c5008610a43b786bf06f649cc5c6465f803201f221ccba1173a2eac21c83ef164510e65ce8ecb09ce13a421c8b9908b2123c3c58799099e197c5be44399d962e7427584e709d223c45ca85d308a610e43be877f0eb21dc43cc837b085613445c68b23019a05a493b8b1291e3140c7658b9d11e22e9c941928515aa140c76584eb09d2416c1bd8b8d08d62b94221505b9d96140c4788ba71646139c3ae879b09a205a49404ad589d6139c56a846b171a0dec3ae875b0f361dcc26784290ca6416a942d2831d962e4459183f7077a2b543b2846b0eb20dec5c652838a063b2c5ce88f1174e117c940cb391d96140c8158b8d0a5a2d241bd87610e262c8c93ac2b116f923c627585c511e210a45ca876f0eea1afc3cd837b24ea2e3422f8459167240ac5cc4ae587862b9256ac4e915a949fe24f927d88d6110a1dec4eb09ce0ef293dc4e715ed49d62739274a01b139c27485d308713b2e1cb8ba107522c4c042839717420e6c5c683a916260e945cc84ff207e11ac5ca914300ae454c28e80bd1d96035402b839709ca48945a4927b08ae403459c527b8ba6139c27484390ef61f1c85bd0b724ef44cc59c50b7853617da765c5d30a0e141427384e509d205940dc81a91f9e00cc020804316722d2422b829b087242dc76548f189ce13a42e9845324ee23c421c52799d72043a93bc4e70cb6114c2674f4d9e9a2ce293ac65b099d0eee27584e70aba0eea1bdc4eb09d20dea3cec2050f390ef604883bca44b010c041442f885e0324912527380ae01f22c1c65d0a4a160a938c41f14b149be8238ab2a4db17f43008fb2a4d7184c35350a3813e428a933c06124cd49a6308862ea4c3498414d82851a19029605380a4a2df2fac8b78d94a4cf151c1c85265910201a447f52638c321202930cced050e358292fcfbd04d5247648e8069113d26964d2806911cd) (ReplayFast.packedGroup 6 0x1fc295878d07f22b62594c615064a1e647e98ac0899f0dd41b98371099d2b26192927a8c2b0c9430a48858a56166a419c30316ad1de61c08778903b0fc45d347e18bb61774898477d87860fe23a9c579174d102e0b0864f06410c9619284e908162432331c7e10ea60d82205c32509ce13a457e807f0efa25c43318a6101f620745808ed51f96102a40ec4e9064a01fc3318a61103a0d24517481d8ca613a4192807f0cc61df44b884e715fa207430385db0fd23dd42d991c715b62bfc2bc8b86903b01fc274852b215a2bfc5c384e90af628ba3f4c4e524b5198e274877d12e2139c57e85ed0d1a062c344860324a62c0455587e90cc61f843a987c305f62742331c6630cc212ec263857715b60f0c1fd47e989d22c041a18a2e8efb13a42f6868d031e062c344877d14c2180c58087d9069a28ba3bec4e901f205942f6868d031e062c3448273010e102c580865986961f62205c4e9105a20bc2738afd09ca190c936926b0d4e29e431082ed16650ef61a287d8864b0c940d180bd077a01fc27384e5106620c4449861108162b1c2138b030b66496c35385cf0a56159428d8389091d102e30884910fd10ef61de83250816184425844f9956621fc2128aca896302f40d184e50d4e13e41b88389080e0e0403f84b1087214ac3c685cf223a2aca27cc48309521032258c821103a108c3f6440b877a0f0c2068325033e3d84272807f24b6068c346818f03161a243088f050d4e192c205847f090312841fb440b87120dc41e185ed08d612c426a8ac90a3614ac1fc43bd864a02f40d1819f00fe17b4346818f03161a24350869d0b7616dc20584090902120c1ba85dd09220ef42478ab3103a23ec7ba8f610a36257c56686050fb20d2c52943bd8b661e347d98835084a1fb2192c325092213e41de877f00fe13943be871b078620845d0925b0776173c32c8ba68efb0ef434e832509f21df423584050962424c2d9837100fe22142698b28959320e43f787f915922052594c07f07f214ac8cb4885904249b4271477d882610441e1877d156513e61de877f064a124427c84131652104227cc07f077a13e4192846b08e22ce42028885096219dc5d34b398c86139435344f9864a124427c4b2d832e05ea53dca7b17392bce42e842513ad11061e883730b4a00c4220842a89f30f841de877f064a01fc57983cf0c3e2ca427c852b0b4513e62728a7b09f12ca61e7837300fe0f842d984050562123c3ee8ae495e71c6c442878d0b66471c5d347d989961f62564c4cb06721f667f687d894f70fb45d344f98d4e12945ce43bd877a13e438d8413070216cc2db807f09ce20c45638b03231a108429583f915b913e6924832509ce13e4235848f158d1dfe2dd838908211df6202848f891e2e8227cc325077a0dcc03f84e70c52243c4188ac709f210441c483bb0b9e2c0c2108add078a146c3028a6316ea0be44ea44f9958e20c41b984051f6640443028df714f60bb453143bd864a01fc27384e50bbe0ef49248ac70bfe18a45318ee7121e29ec1768b7b24b60e6c2028b78877b139c38d84130b660e0456384e7077a2c0a21fc07f0bba177c2e884f90ef90ef603f85dd0bbe17442108b6509ce13a45c88b951646037c21f8edd07791df627384e917662db45db80df087e1dfc3b383bd16590c9603f84e709d20c9459c85b30efa17442ef85dd0ef20e042028ac71606243c210848d17622ed45b580df087e1dfc3b383bd16511df6350918b22ee0e042d9807f09ce2bcc7d9852b174e1e643be8ac896730c94273841107022c4e56387998f322e62579c4e710610eee1b9852b20810c9603f84e5064a1c6c2088373079e0e041c483bb24b6146c5cc881d0f330e945d043bb80fe14ac2e78ba717322e841d285c515950c9603f85b3064a14ac1dd84050f320ebc572cacb0d931df45d3432580fe1b242ee86a1231616dc2dd83250a350eee5728b9117322e841d285c507752b9603f852b174d1e3603f852b110a2e9a364c6a10f1a1de2192c32507c216cc7e982b0864b1a74192819d10420f0c90b8412864b16cc34e86a1090211fc3f484051042207441a84270fda0c9488884a307ed0c967ba87f9039e07340ca8f61064a20e43648814910b0f945c8479b8d2e1a54926450f8a16143c1c4879a82b7056c01847b5869a28923cdcfb3081a10441e781a324c6146a3cccb9907322e323c6c69d080a407423f478b833e101c25c477988fa11ec0d186a108211dce2468b9886bf3eb41af476fa48e146a3b4c40d08261a84388c1a3090512c625884b30d3a3fba386c1611f491b2619c8b7c8c2b13a457a44f9965a0f9c5d944d1881a1c6c2358389033e10e425c44cfa2fe103221cc6470c96146a218c5b30e3510be05e841088571a8420284828563480440e407f974201fc3c782b08853139c2748afc86f711ac24f91350a22110a158cb2306f610ac5d5807f0b8a148427582b1085210e43bc877716921b9c3d8905b16261e5c5ad84310a7610ba218cee9040210be11d8b5485630dec5d5807f05620ea4589842f220a2d22217c3a91626015c1cb8f4d07522c4c21883970b8a13ac85d87110eee10ba218c2310b8a010459c90bb0e1a1edc21884f486f70dec247c39b17190dee5c6807f0b8a13ac1bd875b0ee61e3c214442b975601fc2e2852109d62e641d2842b0852)))) (q (q (q (ReplayFast.packedGroup 6 0x3e8a5adc5dd08912d5635086970c650f4e06083d2969348746cb851f1b292d062fe86010a351c0635c8700967f398468e845d1cd12cf605f809d03512ce635a908a966734d422c8d2e9653027c1fc4b138a8618441ca465f8cbe332257ec61305c92bae308847e954b10645524ae58832272a564c5d504b5085e1859075042d0f4e1e9871a910b19dc4424ab98b6646da42ac4d907f900362ea827b001920fe55c8ac910aa01bc41f4ac980da01ac4544ab99302218c03488c092db18744b6450f8a1e3662547c2ad054e3b9a052c0a510c529ee36c85509123178422448338bba127c2244467a342119a416c5010a22181a40ec51108911fa612a8e128fc313bc7df47df85fe07d23eecfbd04e111e623c83948f9b06e40bf47b59222240c20b89068f370674190479987ea103a3c7c20724451e36324918e8f171914797477d8d7206f41b447738d722d5a3b4ce81045637e23a9c6b910651c4626c86808e030c0c30986328943128422146c9a42a345a330c66119991a360a28689836a3f7a339c3ef07da332a331c3e71b1919861f88eb28cbf0fc475746598ace0f7232ace650736396a325d16d0351185665183e71c85166e1fb923d07f916261198c668a33462c23f81a901ce02da287c1d124c238bc1418d3489f3148c72540ab807a076c81780aa89d7334c75244e7839a1f7a272c12122d2123e30982e088833f3c0bd443d93fe381c6cb8223199507ae84381ea816700ec0b380b28857149c77c9066885314ec2a7440981c63f6a1e8cea51a66114474e4259836a06dc42241ed8abe1622006c53b058207fc2a887ab0e5e1cb40f6800d04b10f3e7e09032864b107c51242b18042197a127c5d30879063e308847a831716f4353407f879e13a427582b115d21244308832512d201fc2f6868d031e062c3448ae7049e490c2ff8aef14b21964483424f89d60ac457383cf09d22ba4248861107a20e1c1928969049e2094411807f0bda1a34272818f03161a2428d890701f2102459f842915de3c8c3e6856315da17145a044298f6a1f62204c90715ce25a42f680870c060abc57786330fb21ae41a28aa482b7057c0ad43cf87a20ac42758ab90f32499c2748ae900fe18a48288b75120e0f3c53a43d1856213ac1e8848f15710f4615884eb09d22ba424883ae879f0bcc4e5432587a213ac15884e715d60c9426a8ad109ae093c1e743d189d60ac403f84e715d60c9426b824f0a22181c9298aa509d22ba4308864b09aa2b4427283d11116109457685af212d0f4627584e715d6055c48389cb05f62dd41579144879f1e3c2d18ba6864b01fc15884eb09ce2bac3f08157049e209441184e915d20f3c5688a7b064a060476481b9208e12447b543cf80fe0ac427584e715d6093c412882309d22ba427283fd079e2a3c0c1864f0fc23ea428d861902ae0c8415486070ce20f421e7c4e909d60ac4574882300fe139c57587e1049e20947d4851b0c3215dc0ab84e5030206ec55283cf15de19c432183d19e821a9a1e7c07f0bda1a340c58689065a0ef63318660864b10e41dd84b6849f13ac158807f0a56093c53d83fd15a1093e03f82b109d6139c57585ed0d1a062c34484bb16460c9456884d509a625a41278aef154a0d1486a432580fe14ac40e424f80fe14ac1588b2309d625a412786c915d9093e127865511150ac6220842b05621e6403f852b064a0ef43cd8ae4856310ac1928695077a462c3cd840907a21a5c287842908820ac428d83cf0e3602f4268d11d09f1110635b8324885310ac19283bd0f3610241e886970d2601fc7f883c31eea19cc38d86070d6e067c05e86b9088210a45838acd084e225a220cac115f2109c446442988560c941de879b09a21a4c03f85ed0d1a063c0c58689085203d41548701064246e2214c42b064a0ef43cd84d1088210a2268c95f099f25d42138852888310ac19283bd0f3601fc2f6868d031e062c34487d901f2474459e83a5167d10a647d8911084e21121dec409064a1a4c03f85ed0d1a063c0c5868909d210a47f88f750ce625c45808af50d722aac1de890c885310a4274882d105e10241e883250d2e2b6c35b8aff084a10844488ac5017a3e7a214c4e9064a01fc29584090efa2b6c53d867316022e9c2bf8a2e88130c94214869700fe139c312924f16250f46204807f0bba0c9434b869509ce13a457e83d107022b1c215890f09ce1dcc57b442b864a189403f440988560c94349869700fe177421f83c30812144453d86710b9a2212215c3250d261a5c03f85dd087e0f0c20484b5033a1a542748adb0c4a11fa204c32500fe19cc34986970bba10fc1e184090d6e10aa21fc40d0f161c6a215c4e915fe2c04281851115b6166c3a94409864a01fc2ee86970d261a541e883810f161c6c1e1862500fe19cc28c85170a22142c35b87dd0f322b2c566875315650f463888410864b01fc19286150882176c2ee83d10ed20e0493d878b0e3616cc5608af9087e152c4e643d1864a139c57b83c307a201fc22085dd0a32145c30a832515b21fa42d9840908562be40cb85a5084a10844468ac100f6035a258c0f714b5110630a83251592133c594882908823ecc26883cf0786146c30c84b10efd1106192807f10522b2430a852b0fd62be43c683c315b21094210888d158202f41c083b1082201e403d84408f1b) (ReplayFast.packedGroup 6 0x3e3e025804d02393e262e985d5172e43345b34df99bf2173a49fc60b127d20ee17f883b23460b843498ff09f0b1ae47f8848e8f0717343c14f818b1e165428d467989da012430186b10c8619e43538f758b2216646344f63883e2be27a0c6050bfe146a79ac6bb0bc13c8e861827092db25b41ca47cd89aa055c3e64f0d9452231c2448a2e9e0f017c88f4171898a05c277fc1610c9e02e422383209daf35240be4ed583761ad40ab8ed509ae3e02062c0c500613aee20792669b5f107c42e437da0be0df22aac6430cf5154e07d82f70912046c8ba835a89e7155427985529b0700dc83b4b418a7e48ea00fc01f16811dbe00f876e8873007c21c415b803e056a220c01f0881352600f8fce9a83007c9254d3d803e4942634c01f24a9319600f92589867007c9364bf7803e470a5f1c01f1f652f6e00f912c9767007c7f340b7803e02da12fc01f04bd2df600f8f4095fb007c7f14a83803e3e3a52fc01f17b51f8e00f87e29073007c7914835803e3c32418c01f1dad169600f85a48063007c018451b803e146a414c3f5218d208e1f58dc890433e9c2a648198786169a409c1cf03960c0412d480d98c620346a7480b90161cca406c22b1a79202e3bb842c900f36bc5fb8be2900706d47ff47678ece0fe2400c611092243023fecc7d03f632aa332c1cf03962bf2289c3370cc9116622c85128e47010439147f9817a2df23fbcebb24dd1fd6248924e8fe70c045d944798a8611e2250c5e509411e76291879c8fdf183492143d38b6e0f4a3f6c01f003a3e22274c2f723350d5e27483568fd3177485f44c38992130a3e2c2071dfd1d9e1fe84d507bd169e05e871a86bb360c1118cb6864f0c9c17487e881271d9c049402b94be31a200ec7fd003a09343f681cb039a00ac40381c90fde01a48f1920e805700741268d40803b007441088351a4e319200ec01d106a1fb4693841f104500762838515005600742ce88350fee02ec27385a704920d743f984d5203518f66de8e5703f635da1aec1c9039607346c38dc503f607dc0168a831005007601580bb09ce1a7434b82490092134c00e867d0bda206405d84e70d42073c0e5883506ba0b9c17a82ef05be202a1aec2490fe60d743a687370c7a201c40681d3053918f63fc880d01ee1fba00ec4d30176139c024801c805b17243e2835c803b06e40ab801c8057092440c80bb09ce1a7412487f70fea20040158d270c7a12ec2cd401d805a00746194801839e073489b463d8fee09243fa88011062205431e8813107247b47d848139a4e00ac7d148019a92201c19488148feb1fcc40c87f50ff220d40d880bb09ce3c843a886ff10623ebc41c8049101a3cd441447f590621fd43fc47f7839207344ff88068feb130441447f39a921fcc40187f7066a204a3f9c7f50fe60cac40047f586520d043fa4d49839e073418e831f033e1a742734d41804a007403e4d298f1e48345dd4d27818e16fc2734a5f83f632e2332c6ab0cc91a162dc82468cd33efc3188613060d199e33486850ccd24ee17f8b5690771a6c34a8f75064120de2358f78905708041038d48903f007c35b8f849037187c31286a690232b344af84c5158d154629d852303f61542407c6a10d2e18b23ffc60f0a911fc61008dca8a27113c74c450d88b2113474f45058982132c5824375836206bc43c437386e60cfc19e896e86e7297c1a2893a82df30941d18e64805f3db40bd40278906124a00fc50d0fe20dcc41b87ff101e009c00f83050602206c40881b51e0e207a00fc83706e6203c2e087ff0a0a144c00f86030b3a20ec2bd8e4c803f009c4158373101e1fc441b87ff02de00bc00f83750d924854087925310361abc3464517836a3c1c88640279a82009a1b9c7f10a2e09cc017801f022620ac07d83730802349a1b9c3731a5120de41b8027049a3d8a40fc7ff02de3f32013c027103d35060328d409f7f1adc3164cd38c2643021b8c60b1f7d009e013801f06e2334a7b1c3711ec60ec2806c6770b451ffe3ff87f09e9b1ac48ed47ff9e9a1ffc40d4f4d86b23d327f8c19706d11cf639e870a8fff0bec3ff4f4783723d1a7f7c61305c53fb62f78d349fa71a6c33e4fcb836a479a7dfc437127d349e1b88d269f5b15ec7d84df98aee3ec2669c083073920be35d8b56904b114474c4809889a34aa0f9c5d703e51d061d28e888a2f334c412416f82de20bc2428df88a1b145c28285130a1a20220b7c82b09121fc20a6c1b1029a05ba188c74106213ea60d086a68e470abc089425b8c260b7a0f9c0df0616096c39181f28f37055418e42dd84ba0b7c16e869b0f353ca629e8f289f4b1a6c33d4fa389b2166a7a6cf4d0492206a7cfc4932122120a6d2c2d103e91e3e3c78da48ccb15ec3324f75832a0da27b5c1d31b0d3d367a6881a9ec306ec7a94f4d8496334c1b88f631def0ec480f4edd9d86091a5dfcbc3177e2eea709c069179137e6308918a99a716fc1b8837308192ede2d9840c976b031c2094bb384ba123a5d8c5e508852eae24888f09743132c4b34b9d8306058a5ccc30114b92e56295859e9723190c2244b8d8d4e12a44484b878cea19bc3534b7d87ea1c6a189c33906252dee302863096f3150c308903e8a1f498428748d98ac6159435348a58f26229407e88d896eb1ac43194b6d893e137a5b5c6050a612d96305811b1dee)) (q (ReplayFast.packedGroup 6 0x2c3605b80d69617430c8e04aff819a30c257ec42f01012ba64eb89bf0836217421789ca9077097441d47ed870e0eba02ec7ed048d016602e805902392b3e2908ed89577035408e4a7b862a047250cc1fb1b89284e20b8a24929b0a1c89d41a18082068248bcd2f1a56114c69a48e98c8a19f246cc0c71de9224604d811c8ebf184c3af484f83763e4a2bfc57f1432284c2bc8a1a8aff456c55a857f159d20e608e8d49034120a629585d9a0f220b42ec85db0f061672413c611092218ca40dc81b104e04f409b8ce8904f2f9c09c8bce903747c45f64007800e3cd23eec0071e0d1f6e0038fe08f4f001c5a04783800e1e0a397c00710351c66003925e8e07001c59e46ef800e236236bc00717191b4e00388908d9b001c5c3464b800e192a353c0071fc9146600385188d4b001c3ee418b800e062a204c0070811139600384e48d47001c4a6469f800e444a2f0c0070bc11a66003925a8c6b001c93545f1800e18d2278c007213113be0038fbc89db001c80440ef800e03ba1f4c00715f90f060038fc886fb001c3d342c1800e3d520d4c0070fb5069e0038838834b001c78441a1800e3b7a071c00701c5066e00386a6823b001c0d440dd916e48d44e640d9800e072c33586710b223d5428d407395fe106c574400ba07243ca003c07301ba2e6c2f88b8f023a2e4c20084f1144a001c03990cb169641f4592400780e603745cd85f1171e04745c98401161a001c5d68f891752149400586a50d3213c45d185cf07360362005c3e50aba1004352869909e20e5c5d185cf07821714413870306fa1b3400583be823b01cc06e8b9b0be22c340038bad1f122e245cf90e121de2d745d48b250456157c5d183c11fae1ecc77241079dda00f481c40dd800e121487e40d98b8a2aea003cb25000e03645d18b0b0782041c03981a50d321a8c3198fcd22062d2a06cc0dd000e00ec06c40dd8122023c5af40d9a1a22e5c06e80730be22e3c083804f0c522ddc5d181ff038607a41b786bd0d961c2438c879d1e522d2c160882916cd01ce58a80d921ca44e40cd807309de0e5c24981a080e701cc06c8b3b026a04720cdc19b00e6036409e811c80e701cc5a540d980e62d2c58a803901b206945d183c1040e0fa41cb8fb681b303645cd41a1872e2c5c5d140d9962a2ddc27681a10d321a8c06c8b19055e18b206cc1a7026e01cc34c86a3174618b406c8b0f1169069e0d08073034e2d4c86882af169a114458c41a783421a7c15781a68d3f066c34c86a3163204dc08e862c89db1a6435185ed0c59069e5d68b1d089e43ec59d41a1833601cc0d286990d462e8c31683c101b2434458781a7169a412c09b84510341069e01c8fb683430694469419b87562e8a08ec1a51746041c37790fe80e701cc08e88e880e72e8c08e8b7703360474825869f01b22c541008f8f006e43440d281a7026a01cc369872f200a0b040d08b69054e2c9c06b902883430364100904b026a3e3c01b80730da61cbc80282c10dae04440f481a517122e7c27680dd01fe06840b2851f09be19dc5b78829854e2d1234fc4ef072e124c7e741a1826a03641008f8f006e0f0453d8072823b44e408e869f20962e8c89c81a503360684156810702f62c945bf8b150402059c48b411da272412c0cd81a102f613c42768b89173e20a45d181a7164a2dfc58a8b9302ce035c0668849109e0804200811c8d3f066c0d0817b17122e7c34f869909da4422586c36b171d2c2e1cb8fce8ddf3bf45a341a5834a1bbc5978b0b161a2dfc14a8b19000e2c6c3914b0d966a2d2a585cb3516562c44586829516152cae5988b2f034a2d0c5a780070c522caa5a7cb2f034a0a543148b8496872cbc59a81a50c522d3a598cba3165e041c1008b350dde09cc5c48b9f16c22d0c82585df01ea41ec598851f16a12d865d18b2f020e0804291913916632e8c1d58f8f07822c6453d8d82965f2cd45988b5317160a540038b2e968f00e402581f900e52cd659882731fb22eb2598d04b05322dfa58fc029043d06960d288e98d461a6431741a5966a1bbc5b081a50d46041c0f482e30ec62cc459a86ef16c2177c13986a3034a041c0f482e304da006c81046ef8dde09fc82546ef84a62cd434f81a1163e0a1c5b886ef06422e2c868910317062c4401b8ba3020e0f04100804b0c522e147d38451075601cc369872f1ff609544744b1f800e2c7a59ad04b05262cd40838bac966b412c1498bad166a412c13c828b04e607a41738b63168b14bc35181a505c6177c59bd02704d92cd659a8b3716a60a345a34b37966a0a441448b8a966b041c59a82e716612cd617386a3034a07a417186990c5e0b9c3b190c9168609d45a34b3196622d1459a8289166d2d16147829516e12cc65a28b3105162d1a4d6c2ed14dd23b64d682f905ea23b24d6c8b105ee26b2086c04102192c5e1d4839b175e2c5a7e7d09d09de13c45cd8b8f0756431458a4b5f96be2e4a7d3cb11026e2e125c4cfcf1fc62e247d38fe70c06296c0438b1901ee25aa5d7d0d3175d3f9e7f189089ec73d8c5734b0f83d22c3c1008b0c9fc73f3c8688b9708aa412a7e7c6990d3e12ec33e8b899f4e3f3c5c48afa9f9f13b42828fcf097e25da7e7c4ed0a0a25ca5c4cfa712d613b45c44fcd807e48627d9c0190052044a7d3c4bb21ad2b5e24b845515ad3e8e28885030b3d) (ReplayFast.packedGroup 6 0x2ff65f481f717f930b68d091c31b0a080c61651c3840a08245f451a19c7635ac1038c1a9b87468461681fd1b85468610481ff17f936d66da8d6b1a8607fc6c24db59b6a08140fb8dc2a337115c72f518f811e041a613c3f1195d0e7e616839f184d3956377852b0cd6168a6b9c19d168e192c15d4c1f9ae639541038c1ea31b00f4005518b808249e28bfc97f11520bc44bd4d3d9a7a183c7a651758b5e16c47a0921ea2db1acc8ff87ef0b9e183c5415169943623045048929233228528adc4a509b5154e0da8552943b12fc51848c39186287408d8a0b9186200c5055159967e2b0289ec52116a13cf679e8cc6a27722dc6128e33026a3472858d0b1184944e66db8201183944de90789be9b6b36d40fd8e3a9ab300740c0818300823522606cbc30446303263acc75044e356264ac22d0442325289accaf1af6088c6f75131833a0284418512d845a364271cc19d1c72179c172511f813a2b7288ecd490c9524de19a893692930ca41a08948a227074c5295109a3f62dc411091fca1ff0aec87ec4470fa943ee8fd89bea1b3188486c50f7863203b413850f386520d0449a50ef994235ac1118de49be7164c2c685cd18d22f3c335878286bb0d746f950e5900a483a56bd1d315ad38e60af815d0ca137a64188031023a03b41724ca99c7232a41138de89807201460146638cc631aa870c2bb1f2609c2538c9b905e629c2868d1d50fe529e687088e321a229e2870c119100543663778f409d0b22dc4db82f1133d0f8e1f783e319812d8e071810e95bb0df45b1474195ba2b64260896687372734264891e87330e64742839b1d450e661cc87408c3318642a450d79b6e35b40fd8e4aa1ab07fc1028d448ffb1ff463350d39bce328c1118d6ca1a3046c40150cd89be166a85dcc251cca42c61008dbe9fd7007485d4f29983a0ea4725452f839214bc7a081e09b371a5485847559996381c1138e6684af3ca412b87549a8f36746a38d9b0a3e070c29d836d1fd543261128231192d42fe15f8306a177007c33d4b5184022d42639cc73164a32d2015c02b18fd3d2e87b8f4a8ee31dc4219507d87be129c1fe4c8f813a056c1ef442d8026100421649598ade19424a7cc8f128b41f44a78945066e256285cc229192142de7268ca30456379a58ece75163a368a856c22d195942a611782311941410618a9040a13b026c0185099862e3b625a9c7dd16a6047284bcdc5185e080473e4bed9b4208245f65087825229ec773478fa41e301411782330f1e2eea30ec1290c3a0974172494f86520d0c4a7507d86820d3419a8a88a0f71acc33d50778d3213bc15d507586760d1c1a489589f13179c15a4bb997723e22832c61705c9405604d821e8c7726a431d89d88a0b40542828af69f93123452d41a5833606947e4505f98d218b2825c5670141411e377859ca08304740748b42a073193c8ac502f8dde1942814c12902390f261fc83fd0792137a28ac5990b22185a283c5150a0e1672776c0211dd9409e7738f78a04317847a8501d878e1c6a80dc793114a242a3afc6b90ebd403630b819aa0130c047a0862e9fff142c7a84ffb901e2d547a083069fe3184c1808f4c9fcf1ac431a4b938ed6078400b8b929fcb16d400e86b718d2066a4d0c2f113413f8e16081f49fc3066c160861703e93f5e168819a935b293c4d688f29f9f15947e4c6490a353ef63f086190a353a3693484929d0f2a9c479848915553a0e84886d30fa90e8e1d18e831d1a114c7434c598b6a00742c98b5c9897007c90f4bdf8f4e3c425c5cb8b17be04e46254bb998b22ee409c8bc69f4f127c86f4f8f81de3d427c4cc5917812db62718b6d07f1186e22e845b1d59185e30d86170a353d562388f8c9e6b15bc0cd4f098c42189c0cd4f0788be3aaa782c5690a353bb6014812a9dbf13bc7684ed98c4618ac0cd4e5d8bce194271fc471033538761a688f4971304f45c44e178092465a6d2d0d90209250e1a689429a57168c31f851a98631adc7a08bcf98d218ba5d7c0a9014e21320b7c16f1cb50036290800c975b1bbc36685a29753161c6fa4ba3970a2e7e34d8f4c973700740cf819902f631947dc4b978a5a43d25c9c4ff03e92e3e2a28da4971b2d742ce4b8b827a04d469d4b89826a347a5c3cc1b23be38e216bc4ef05ae1bbc28d4ad79cba398c68e8ad71cbd2e163018b838d6219ea5bfc19f033205fa5bbc69b0d2618ba5b8cbeb0752365254fcb6f153e25425b7c3430682258a5b4c5f11e0a136a5b3cb6706860d044b74b6795520d344aa4ad5a27a0d041a18920885b2b542164b63825604725b0c52b2019202e71f829b1a2913f640584fc96bf3b4c1d84b5d98d2069a54fc34d153d2d4e239838e96a3012c29d9064969f0a4c6c44851a18218c42958c689097352408e484190a2212c42080fd1079212e07c80fb10952146421886b01ee21425a6c439165d29365268868969716942414b4781d204aa526ca17083a289246aca4d11aa0bc451e41078462041a2abc5570f412d1601d90b900052d0e277826c9683106c5834b3d883625a259dca5314b2106c5324b358ba63872598c4af165f15bc1ef44ad895a3ea2595c31b043d2c9e577841d112d2c961178b1d845a33621e5c15b0796028258dc283051e385a58cc15d162f05640184b1590ba10744e54b11813a0f72587c12101e5))) (q (q (ReplayFast.packedGroup 6 0x11446c74a27a56a35ea462c5cb0d6e289c7df8bdf0356231495c90d9a25a33127dfd1a916ce23125efd02f02f5289e2bb8e611d0e09643e18afa93e339c41d682510d6e172c83b801d22da3b4c1bb80651f7e0aec54a90ff0c1e09c45ef8f81048e0c5456e81ab21b22b6446292b9111a029c66248c59e1a27c44628b65144d4ae674392b786862bea95ace651a3a3f346df50d99a9627323f6c6b70fda436447846698d6e184c18086690c6a3efc2cb85db20f1395672a8d84915f3a8445780dc8eaf10ec3ab9024a0ff171463c41e79d623a4c70281e71a61037e72f8e1b1cd2352c65780df007a41fa0b5d2b5198e05ac62e52b582da059c6974e7d807e076a50cca191cf94ace338866b201938e616580e9059a047401886ef1c72066a958c99703f60f9c74952afa146103a8dbc5bf236d427616580e9213a047211bc0a9046d4ab620584de98e70e0c1e2851a965b06745964b1d9cc22c741198c72a557103c7c652a98b8a10b2953c15b097137a63098de8a54b188c6f48306a5472d9c51452a1a00e09c294fc0e9006139de73b85a0a53b162c1d690109ef7093492d85a09d3f072c1678838922f3dec48b845f1d3d4a6e309862ca3ff14ac377866b0b3929260f887fe91df23bc52443d79e6a0f5a256c4ad23fd4a664ef88bb05f625e2524c8d105f6292294bd1b501d303b4074811c92173cd41ee48bf85f20bd445f47938f26242a94ac6b10c5d3bce7798d3094a323dc52880f712b94a4e00f84de91df0be417a88eea3bf1ad48ef4f358ad63cd2948c4df07f9207640e83dea51f2d6c575503f8c4e18a43098dd91e121a6436b858b1ef240fc17284ff21ba19143035125965e449431a5271a3d62cec1ef87cd2352266c19e835b0e9a1bd493891bda37a2442938c0f70289452e24f8444858b0b1455950a194ca49c44364ff9a29622a279ec5510a464282476cff911da3cf4523528da18a40fc2dd85a6a5173f9c1835289a50643d2943c66d15294a1631a8fe2a5071fbc5be91f0a5031a842d38b12a4f718040d35279881e36ba93bc48914c149d62b8856d1e1149be30986eea4db16843588e770c59208e4118c80a4d71ac45e752638d6219f2177c2fb05de2392930d0031665497e1ed83d90a223c8a8e3c049238d496e02486cca4b3135c0c149a19342268a8f1c4a507f145fe309825e9547478c8bf4905920a0bec55152579d0e48cc06e5219a006161a8f1d1e313de0bcc45f4fa78ae2486410f403f807a00fc62e4ad1910e2b4420f8ade967b3e2c5c24a958d361a4c3164a6d96da0ff24e7c3f91f4e0ff24d8c32d135126764ce8a9514da0bcc48449a7934e26c419689ce9337257c59e897491bf237c4cd51f18d6247c292acf4d245943ce281859ca0eb0eec1fb4daf93ae36bc4e54f5d97c61042240c4a909013bce758845f1d5139de29586710dde167a401c803155d39c600d8f5c9a3f39dc68f845f1ce1395672a829504fa344272ace2105063482334c6b70e02184c31a83011caa19a206cc59901b1385e28f8ef2972318fc5c84441803a1102492ce171249249e83a89269c2f0cec8794c598b1a3162324c24d1c2d0a9602282a484cb192413241158bbe0452928c6b511d13e161818f849f0300747c050f78bce43da23cc05f08f1493e00e851a83d7070c0f547d9835a1f628cac15924ad10ae118842aa2ab08048aa425fa32a097a926cdc907ce32027e6c53b1f99492e52f8548a48f131c4bb5243899a25aa83ec26105652ea614a82971a352cce1f08ba88c3741f430d8b32a0fb3a84753845f1a593eae68b84511c8929ae83e83f891bf29ac46f4aa995523eac19f83451279466617c8a4ea17b429c4798a4f05f226da47ac2f505f223d2853d0a705ee0bd445b50a791ae0bec4c94f3d85f6233a1f1c3e31e793a7e22a8e9e9ff323b44c64fab949e0d2c4ab4aa992ee2ac419e8a6692ab2aa41a589548fcb17a485e87e487df39241f78ca2935b26b47d588d705d2238a7d5c2f105ee28fa132c265063d26764ce88b491bf23bc17788de952b0bec17788e0816f007405b49198d6e18ba195c32b1231268e53888f49343268445c49219d0a360248dc91b1242293c1988a869243429c19e8a449237255c853894a8657268c1a2832b1355246649089191235133626484cd15f50d7e7fc8a94836306c41af4e6b949e235c5338a45036a0cb41af4e1f959a23ec5608a9d2332257a6c0c9d9116e27344db9199123d0d7e356835e9ac7358c68f8d810506387a3e2ce731b0230a43e28e6a8f871ab47d587c2a4772a2c2468a90a46b1a04918c55509b9488e479848b15554876451895f091a25aa90cc3170575485e7518ea7198a364429080aa9ef73ab47bd891680c716942358062a3ff03bc3694fbd8c222dd2541c33f13111f862c986b3150620d43f04a119f7a066a4f6c92713d524ce19989ec924f24cc4938a10a2f345e450751f198d2417c335819aa3db02741ec45dd8bba0aea44dc89b117d40be0ab902ea3b7121439d8a1723b6231a8f1c2fb05de22f28efc6430335476e2458a2e9a7b34f45d15179a2f228d2465c32d1405212e0dc80d300f201ec425482ba46220ac6eb81f91b41226e4658345113540be7d48155205d470e18c869e92670cfc19e8932a343285c463848d14512ece00e8bb297fb2ff410181fd1a85) (ReplayFast.packedGroup 6 0x4fa001c0030016041c65c8cb318fe4aa465841c1800607040058527020e13ac6438ccf19be33541b5853d0cba46fa275c5c513ae07ec6428c831916100432e8af08017002c055ccd119123af466e400b807a02ac00585291d69000e35180031a9a31dc2758d9c8007171428f8d470a7215343d587b10f5e1afc37287b71e02000c8278c848d47367c6a78c7909d73fa478043fb81aa034c0ac807b00f20cb400e85190062026c08e83011ae612440c78219207648220acc07b00f2035406981590882038c089801d00f201ec0ac8d4901aa110406980e30062028419688a1075d056606f801d065a1dbc183861302b21ac433d869d1e4e453c45741598ede0c1c30980d301aa068419680df2006007403d807907f612443158159006213ac351870307ae0b2c86188ca8d47138c00e913101421e1c0ae91b90d462b5a275c3fd0796137a1fdc76f01a603540d0830701be007403d8079065a0b9c032873b02b200c41fd87c9014205744a78f0d09d627b446147c9813a1c0c165850f063a1f220acc1a101d203bc2878b0f02b21f221fdc307003a00c41e584df07f61c0c407884a8edf034c06a851901be01ec180876f167a48223b7c0d301aa146406f807b00f21dbc24888a11bea043c1fc8ad90576473422389168edf0c0406980d50a320cb406f807b00f2231408782bb0ede184440f8f2322ed1dbe180801d0a3200c4173806515ba1dbc0ae894f118e3c344f984eb2372282a4f8c509134f3d6434248c5803a1464018810f05760f2c8e084df031e1dbc1fd40df81be01ec03c80d501a60cb400e84411a92038c1d784911fb60c0432548a189221dba425c2cf048d037e03d807901aa034c126832d003a037c11d8569200608fc1d787ff0922188c76c8b8d0a063e3c42585870b421b343228643200200a404d90af15ba2b5c48b830113c9212e06980d5047e3b6431b8623047600742bb82e7114216641838087254a427404f82190a1e0fdc25d8e6a84cf09342d040df803a01ec03c80d501a6093419682670b423e8c35883af0922188c06f8f8f0dde19f42cf869d09fe091c7ac82cf05920c0441c87238a1e245c52d4267865a007403d807901aa034c126884b092218ac31188a1060e021c3918599115e090c5be8267123633ea457ca49034d1c8e183801d208e1c8c28183f71f1e245c52d850f05960b2471c870317ed228600e83010a321dbc8cf803107ee1e1c92d84de90970cb41d7481f831e1cec83785e905760c1a06fc01d09c6496c26e86cd060e430c0ad8243057e047489882cb093e246c06f476f803a0c0428c911f00611c8e00e83f509be056c050811d006220c428c83068bd703f407d88a0870f2ae42e7432d870e17ac313832d0ccb1cac12844b3918a2b62227c81f04a10e1e2f583ad00ae034c06a807b070e0c1c22781290b16199408e80ef02b64a3a227c0d501a617ac02b84b3089d139e79a876f07060f5a259c07b0882038c391444f870e0c1c03d80d501a617ac1968057236e139c2598247213a113a259d1b709ce189c31082cf0a8e3e3408e840f02b6027479a92931ed1113e2f58057236e3c2406984e7070e03540d0830700f6093419683ad089e091c6f483830052027c04d8b3307f2295c42584b317222b7c4938e55143e1cc42e28f6a90974a1c3ab44b389661d04457438781a617ac1808ed3003a212c1c38f4124ea1a12425c07b0bd60abc02b80d5088200741808ed30bfe180c1968b6b04e6034c1d683971f1e46dc1238f0924ea146c1c18b330eae0ff45138ad88eaf137c8f191cc8bd70cb41d690b304a217ac183805701aa01ec00e8757109604844b6c11308811d5e1d68a95101e17ac1838fe7003a0cb403d80d501a6015c0d08757059208ec18f88cb8a1e1f264a789ea8eaf113c1238de90706427404f8b330a1e0fe452b46698a1e295a2f5c3ad065a42cc12883011da60eb4407832d01a6035403d8247075a203c2738301152a14c402b85190062087404f809b18d20fe46fa85ea8bef41fc63b45eb95ba04741c384770a3617ac15087d515b1146607180e905750cb61d6801d0cd2093419683070c261464313852b24de154694190468a330cb418386130cd201ec06a80d3049a00741d68057101e2a54793922d089e0b3c164823b1d3e212c18f850f149e249459f8a5a889f37a4123809f213a103c4b640df81be35ea196c669049a0cb430286210c4e180c823432d860219a403d83ad072e203c76980d3049a007412385692512015c06980d51da6203c123856913e22a5413980c9003a147428185990fc60aec07180310112027c10c809b2502192c28c846108ee113c8578165065a485c2fb8a351196283a196ca2d141a28041968550889f09cc3e48757089e36641168ccc889f269c1168cc5089e330a4d3cd91089e363a3abc9a70eae375475881fb1b311d5e4cb822d1b1e1d5c6b047c99cc215442fbce69089e397a2a8c5511cd217dc8128b348aa31f243618d7b1cca15446df47e381d21f8a4f8ca95049a168493686b10cfa18449408b131eae35cc88848c595b6122448147eda49a4ac4331466980ae3dbc738801d075a0ddc1cb82e700ca094435b85cb0cd23b4c183827320ee45b43f68f5113e217b43108f090c6e2314513ca2717be3c346c88d2d1b9a3f347514bdfa1b203744cb89b5045a)) (q (ReplayFast.packedGroup 6 0x1dfc16244ad849a400c25291cd0bee0b12252c3fd07f2129459743c980063ae41e48fdb060e0214069915113f612b4275855100ae1cfc7f3863f0c82190c322844904de087c799824716ba0e4c167914f15d5154680186b10cf6155431f8645224a09bc1fc8df50cd113ae25680031d720f247ed8307010a0354069915109d61cfc2a8824d0caa47342fb82c5081e3d148518eff02c240a232ac3fd07f23d142b986551e86137c0aa91448cab431453590288aa3091c787843d0a1e27aa275cfdb049a019480184eb24c20b141fe83f9139e437c80884d509261b9a275d003087a476c8bd824d05ce0fe4275868524e113ae1648654895b0f24183861300063ae47ed808501aa034c8a884eb0aa212b439f8fe70d9a091c3218645059e2e7408e473f8b7e24c2256c6b10c263c9c2498129202204743f284ad04860b922a8d001047e19147f344eb8006021412687030b4248b475c83c91fb60c1c06a80d309d6015c1c99143025216fc7a187f9023a112457589170aa21a8e2878a5a89d7000c042824d0e06168475c83c91fb6454480184eb219a1a8c39f90008d47430c13786558a1e2cea275c3071d723f6c0c191232022124c3ea84ea89670e94253ccc91b2a08c475743c98eba000c042824d01aa3ae48a889fb07920aec02083e9231600c40bb805707fa17dc80182c487931d741808003010a09340698eb922a20a8459e83c9239a17dc50f843d047e3e9c1628ed9081e14c458e857321463d1425980b90efe46221e4c003010a454475c80d301aa0c043ae82a1167a1ec41fe83f916da137c1e184a707922d4c3ea8a2915822d9c35143c980060214180875d22a23ae406980d505422cf43d883fd16da1d5c1fc84df094e2b7430883c913f60b9c23d84850c56453c70f818b0a3619543c691ce8f633e4c87091450306142c28891cd1eb2087c53585bf048d1d7600187b10eb91f26511841b14551ec6180808501aa034c75c915113f601243d882bb07d243e48c5824702aa40023d8c6b11f161a940d4819b048e184418a8adc8ebb000c042824d01aa3ae48a889fb0b421d7415d804107d2462c018815702ee015c3b7d0030b351d760018085049a1c0c2d08301245a3d642bb80d501a63ae48a882a121c209c48d4873f2286103c2df8f4307ea091c8e089171f4e3b645148b670d462afc4088ac31f5e2a6a39fc5a105ce400c866864f218608fc76c83990e6a2a7c8ac4735a34245a2381c51121e51b9e1fe8a6d09be1f54253811d14b60b2c28746a39d8239821a2c3450361154631591c31db113ae1cc8ac0865b1d9c53640c38a5615a487a86492565000e001832d0185063e3778550818718a41d740038006030c27586b70cc9030e19680c3060e063c30980030562007427585cb0f061a8c8018a49214a16545a646a38dc20c1c30987830c6e172c35b85771ce20b9c5248c590d4641a43738a5707c612ec5b48e6a8dcf3d44287826f1dc22da40c1892715ad1a8e2bb801d0b2a0fdc7c081a5097613bc2878e6a8d2310948e440c38186000c5d582508ce72a9443c45f78ce63aac1f88cc68187000c19685f709d61adc06186650b6a31643ff8f710575030e27586b70bee030c180800305620cb41738665200642941d7848505763d7c21683e3143e0194550890315c20d0c53c45f78602000c73885f7167a3e2c27586478b1a164c7f245f7865a000c18080c3054213ac22385f70d6e0ac448b8ad90cca400c85281832546474a2fbce710562425427184db02f6066477a85f70b0e497a2fbd0930e1a191c13841e78b2e0942061c1e701860c040018e7105620cb427586b7200616d43528eff0b35079e06182a1060209cc0018e71056200741968397075e111c315862304a2170433285b507ea1e0c2ca86a51f4e069429981e70ba3201489a454da56e2a9a0f3c1e7241628a20f3c1e70a46130e2a68fb51cf9030e261800305620cb415d8f6f09d63f5400e83af07fa166c1fb86230f06165477f8f45018610e228ccb07112e107c57744c38006130a275c00304a1130e15d8f5f085b01040bc81770fb50fee401891086bf184402486b11a82066a0d0c01d0b0e06844f8811d1dda0f6a11bc4c312d5070620b8ae68343056c8f6418f89221cea0a7c74b0f7e1d2439f818f0342070454b814f160507062bd851306bd068654c814f1609063e518814f1405052e497814b140505662be8236820f25c424488a281bf124403a400380f601e406a80d3003a056400183070c264274083811d1062027c001830700f6007406a80d300f20564309909d020e0474090896d01bd041e0ce823b05c9037e03c815901a6035403d801d00060c1c84e81a10a1e0cb420980df049a0fe4055ca5714ca105c52c400b94b6001693b88d680070fec5d9807b00f2035422082a101ea056400e80d30a3200c404d811d022e0cb404f8413011209cc06f824d01920e5c1738065060235cc23084910c22063c11d80030c5a1aa4005400382ca0f8426c91230ba2000c00280ab020e08c465d8cb318fe10b46584107943237143488e6e815708bc11680aa800b041c0028d851b0e35fc6be92a91a8500161198004820f17dc6318c6d085a31ba002cd9f1a9e36ac6b38da718f23c0429087610eba1cd437387a9015a17cc00283371591000e0e080028017469c3da81b51fbe) (ReplayFast.packedGroup 6 0x32ac1038c66825f04f44c2812f0c62180c5bd8f3b16aa206c09e87f503fa078c15381e5002e4a1435c83b51c8e2a8c2478a8f033a065c7bc817b1e7e0df4460481b827a0ed48d0480985f6283a1beca0905f645a209ec825047604f41be91d723b2089c700437d904a08ec404813d18060df47a78045195220b4104881b076a22c240dcca910360df2416ccd71ce6089c7054825827a202c412438da0a20e34895854305c5209609e81fd076a26fa40fd0ab2322091a40dcbb9171204d41138d04901304f47528cc5046639820fecdb903fa202460047b18b7e1ec2405cc3907523a8a0fec1ff03fa3122404c20903fa375a401c803101238341138e74901308cc1158df09007324c66c822919691fd63c78c1e8f63031c123447b88f62ef410481fd190d04f609e87b121821844309824b24ad1ec609e86b7003a04bc3d886310bfe181481b8a5f002e430479d8611250a03743f2d1391c951ec609e86b7003a04bc31885ff0c0a297c86086110c2603745f08ed30b9e430430785ff049a3e041d790030fed161600b85848ecf094405d82468eaf08b46064667994638cc1198e4c8bf737ac60582011b5911ee6558bc1040231f21fdc47b07f642b46bb458991fa15ec47f448781d209c223dc3fb2152162209ec12f0c62180c09e891312120ed447d8487121a184431986b911e60d0c8d8413d8ece04f42bd83b50bf504f63b38f3b0c62199c09783b5027a1ec40f28be1055230b41a18337069a4874929823b063e2a1a09ec6310c062dec87a847b03ca2ee43ab813d02722f441138bd48eaf1d5c67f447b96f618c430190f50b3a1fd440d87e5103618c43018b7b21ea11ea3fac2a9185a1eb419b923a8fcb04f409c820517b91ec65c58d188ecf04bc3188603076a44622fdcacb091a2be22fac487121113de2fd84f70be9199e333812f116e04f409c86310c0603744ec86110c661ae474289b717323b9c1a190f117a91d762bd86ab02e1199e097863116aa17b430180dd0c2218cc35c89d701ba22dc4e689d9136e12342bd81b523ce0d0c4df874b0f861efc31d86670976132c3fa891f1e8e36ba3abc227170d1cfe463806910d11cee85389b68cd31c0c83c4609a14e4664479447d97c6169a23dccff044230b203aced322be01d2231c4c5112504be1da812e85eb04ec7bc42ed8cd21d5c17582f911b904ee2c58ed308f611f42a2915e825f18c47ec82ed05ea04bc4c091a1183d04be17a82ed0c623f6409d8e472182182479d8b550d6e18d412689bf14a62f8412581d303d22a745f3846304b20cec1ad8069025e1d348b8886e82770bd417686311fb204ec60f89be82770bd44df82f522260bd409d88fa88c7233c79d8b550c661a6431a92850c222374769802311f208ec6b791b508c635746b88255089640e4473413b8c623f641768be705ea17b4034813b026e2b2c529887f04922a7419d86af229a0d8a252c61121810bd617692290eba0bb63188fd905da1e3c17682f511da1c0439d866885eb18c4176876716aa3cec17a873f04a21adc25290c08e7f1ae438086330c221cfa17ac2eb05f20bd439d825119a6236a39dc7010e751d9e7ec878f0ece0924476478f97da080c1028c488ecf1d9c12484b68ecf1d9c7e488d68ecf3f6417582f905ea2d5479d824911b63f9c47a834918590bb64c988b705da1d9c380899e8ecf0bdc4db475d983a0eac72546558d7219523abc8b105da266239fc8d709160bcc51e473b85f20bac47147358e6a0be417588bc8e6b22a4176897a8dcf03b419146699472233c179898c894b18d430884a48cab1adc128457f901635aa270c0e904dd12de94c88bf1ff1129646a848b11ad0fee6508d6b046238f21edd15713b50e665f0898486fb2f1c614822718210c8611d878e858b109443641a18342000c3f3829f03be440c18090cb0fce010c54a8b851efe203c882850103920b140429151244a034c06a8057048e0df41cc8afd24c229ac55942c5952a203c16280d301aa01e4123844107b6138c190821f09c23d1404d84b686430c8410c8b1687b70fe41fe92ad1e890b164078ecb04a10686001905b220a140c28080430fce077c88190cb0c560c041fd86650e56400c0d0915107b637d416241a181aa034c03c8491088206847c78df515b2245c91891cc87f718ac001905b220a14048658665200603541fd9151244a29ac1be43fb8006432c1fc80430c56199406a80d30e56416c80187e70602121414f91050a02077c0e48079092211046478add023a00a408b84a5170a0c841fd44e188824a4427085f715b246e459f437386e6255452543fb8006432c1738065237239941fd85c51ccd0a0e1418e1a8aa3184c2a8433f867e2bea275c4eb08b62022275c8251a5d12b622a8e9689473d1420743c98252404408e8449031f128c25583f68007000c042824d01a63ae48a889fb0792189c0c783071fb612b439f8f090d3213ac27f850903e2181c1238645043d13ae02b8393228604a481f840e895b18a431384ad0c42400c39d839920c22b041e884eb0bfa18042a8cb7d115d13ae173882d0afe12943b38f090e6a08fc4ff44ad8a5649bc9418828831f000c04283c90c52189c310824d01aa034c75c915113f60c0430282af0c0617fc0c78b7d1e1212b4769824724ea3d0410f8f9306361d5c56e83fd0bee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x255c46d86588e831d0452d4a7b90d21094519457f992a0d72148c2430d990a362bf8291051a2d3c675428d851a0a2c67a457f8afe2ea46bc829919d10a461478289052234924a4c949187509ee13d91aa90bf217c9074a79996e03346154a6f9e223e34123440d870616ec2064a6da00e4672525caff1979104e38d84130b760e4a21cc43914a514a62948d990a42365251ecfcf1db1030606084108537347414d8e6888732994213886c82b7056c21c4a398062030480e41379a3a04dc6124a2f83761102515c88d112e12fc4494a2782164472511c2a10815268e95583b0933f111c28682ba899328042c24237899208da483c46b1f19105e20b8ad09063067c0cc817a90173ecc089883101ca0b921d3c3a710150b2e16582cd13463ea408e488b91160a5c62881f91bb9222e14b820703f6302242fc85f133e0a0442b8d3f04023592422cc4107523ac233dc01d07863d7433d8f368d232114483841f1221105e348888b082e225250cc4050761031657989c4818303040624a0d8822030432c48498d2a3f4a19cc3391091282e416882a940b0e2430c485fa41e267c42f43a7874e0e9461e42cf84820b3c500c17902ee0472403ca010616201a500cc151b6607e46b049ff97fe07ec61e49f3814216924f6ced3048640321f3ce9307ce33224edcd7b1c360a1473449b19fe63b442f3c5e7200d268e08e831909c126863218bb08a5314a42918eb092f725ec6c9499f84fa0a5c60c82071c612666103894892f32fbc4a48453040e25e24cacc3b1b26081c754450d8bc2311a0f9ce291c063a640f98e9088b3143422c497ba4ba3662229ce9b08a63ac24a4cc3708a63102286c50d12921434753474192f6295a11bc2370e8123de47b89bb00d221f219fc33f154d26364ec89b1136d116675084591d5925ce5568aa089931d0425e84c912e5262e4cf88b713ae26dc08c8516930f25dc25f89729303490c56c497f8c8a1c62346c0690d1925f66cc8c4103f237524bdc4bd14c525e692e885e92e309f414b8e2e90bf2fd46d482011aa1215e5fa828117c90ce642f833910ad000e182800292db09f4686496992ea214c20f896892af159c5884955a0063b4c3d849538f623b4c5da494988a63a5a47fcb0b207523b63d3851a858b0b1452b45dda382177422448e787c2196426e83e291bb203c5a1850e858b0b1453248c39da60eba45fcbbb041231da45ec335069a2a32453c96b0146223204dc09b16551a962b88317163e1a9244ec01b0052438c0f14439887212e2448c949140a254a43dc0cd16a12166265891e900323744e2473fa14602e47a2467b833e0c722d8d1790b622ac41a689568b630d0c1a0897685272e84570427b8b620a4c13d8d0a8b63349413c8e2488db40ec32791c0870f20d433d4097812e2242052c0a510f50bbe17788a711390bbe1a08e1c814b2ebc05241d788da1b5a092c1d70d6e1cfc12d8fef0c26048431790dd0bbe16c483c873f0d6e075c7f7819706d204940ce905105de0e1c45f839d11d91cfe17781d7049626b22d8c8010be116be7a886c885df0bbc0eb8f990d6e0bbc2e785af0b6214bc90f42ef803a1cfc6f982ef0e7d200600e85af0b62312a39fc1d704962f8471985fb918625e4541897e85df0bbc5bb907a85df1adc00e85fd0c02297c2e741d783ae096c35b86130c5e0a9c1548ff11fde065c1b4825d17c206740bd832b227507f61c183890925075e12581fd11fe1adc0eb86311d1a1adc317860f003a49a48ba83b11e22091c2b48c310a5a2f8474241d78d6e18c47468f291c661adc317860f0c1a3e04934824d003a34f48ba83b11e22091c2b48c310a5a2f8415a82bd03ae216439e80e515aa0e140958ec483fb007469e824b03fa0bbc74243bd8d5a0ef2177cdc305de2a8c1a1923883fb239c47f8f290c0a092c126801d1a7a45d445e81fd244e1cbc2b28c310ffe17ec2498389153a29341a18acc8bf7093400e91750c0a23fc45e81fd0e5e159461887ff06ee2f847a7801b0032005c153824b08f6489c69e88010256255439f896d048e17ec5cd822722f125b6800823d063604740d58897160225b453f473f97c23d3c00d80170256006423d92270e7e091c2fd819f1736089c18e8931125d1cfe800823d063604740d5897106861cfc4fa8b65145d25c65378879155625b60668b6492ab255447948a78686229a4aac8c70686244a328c3170ca121661f78858929f028c65749318672280a47fc01d22ea3b2a47ec929067227f247ccf89109521be2af886e91eb02641ee48dd884621722a7cb15137d075e5f085c11c9635b4291854f2106075a42cc24d11ba2162473c24d11ba2172471c1a32261237665180cd1839153e38586c30a9e14ec6db48db81320472461c8c313720cec4ca48d5995e37bc1158e668a9315240d248cb968e29ea462c28105323422461c3490686262a45fc5cf07621f7455c473d8e7a271245ec485025d22c69118a9c915f392c60e82071ad922866118dbd0402395a437c5271df2076a425c2b520ae0af2339c673154120b69038ac08e7b2b9442e4579930e26242bc898285fb0bf439e81d885df268c17789a08ca315c4328438da4ce0e32412c0e904d9206e6808c5b0456348a193c97f12f625e4193897c8feb47fc0cd413d827a2f021becb290061087610e8246827b) (ReplayFast.packedGroup 6 0x1b8473880070d623e640bf880f11ba40843ea8a5a82ff04840d0803f0dc239c40038f99075a188c1259003147207640bf8dae83b326847a8844524c6134c7d1417f8df20a4448b4121800e1ac401f83b507621244311812103b205fc12841d99f3209440f385930f06172c5d686450c8643b45d8920f12f227920a8c9e5241d048600386b1007e0ed431186ef076212441818121010e3ecc0a8817f03b229ec4d841d99ffa36bc10f895482ff00742cb85930f0620d41c1873c82a3021c76a90cf03760ec47698f9902a249444bc8ff302fd04861d883b50c461244003803f1f32076409089930a1e111c48b86cd0b9616fc6d741d9876a188c24883b1000e00fc7cc8121126e111c28789a11db21e0c2df90a082430c0c76986230d623e640908a5b147216fc3d8850f0d4a3b62090c7830b96191438c86a2800f001c0d086b9024205b624887748243001c0d086b9060600fc3708e711f3204844e681d90e0616847a8816d122d07662e58b43067d0486003803f03420c0c12586e11ce23e64381922d1ea209b47ac86f90d45001e01f83b50922001c090885d0bf627344c98a4b0bde26e445c855313a5048601f8121000e0ed4315862309220ec412885cb0a1a1e0c04383071f3207644ca8a5b0666483c42f89e5062e3b72199cf0f04761e6c19989da83b3021c167920f03b2222c90841d99a5227ac1169210824300fc00383b50c56188c24883b10242217412887830bf63e640ec89cd122e111c19fc50f1325076625089cd242603346574121860e3e6412887830b960764183833f241e0dcc4bc85e1088e3d4409082e486e7060c1b9433fa5563c3c2878a5b132a1784254844283b3128449b8a5b0a1e0b2419f920e800f0ed4315803f0c4612441d88303000e021c0dd81d904961c0c9168f1101c6044c00b8181236e40ba0ecc087037605dc3ee864b049648b4788417f90be296a0a8d20f02ee1f74325823d21ca039442f831d100e2772003c303076a188c24883b1007e3e641cb800702a20d941258703245a3c447c788250e4505461818ed302a216840b6c3f524f105467cc85290b821e0c25089cd245e372c9098eb710f63132003c3b106063b4c1da803f0c4612447cc836503b2001c381922d1e220f9a003c7830b96001c48b817e800f001c22381511ea205b4075919482ff483c5148a5b10be179c1a490f702fe25ba0eccf9907623b4c1258703245a16841fa8f11081e209442f90a0807f0c14128830503420ec41da84910c560e5c323854d0cc60c047698273003a17042cb8593007e498c7c38645106a14341c181d9241e25e43398a2906522a4201fc5930b2e170418083b11da60ed4315862304e60e5c00e86830b961e0c0d3863f0c8614cc273803f13891a0e2cb8bef0f06190c0c182368cc70c140d0801d0a5a3c6c7a792631f0e060c00c801b0c8620d481088e70706166c441454d860a094418281a1076a0ec4248862b072e191c33182730b82172c2a686830a1a07664e6852912f6252401c870b03b11a0e2e5899f1559153618281a1076a0e5c1d884910c560c0476986470cc6172c76c86230d06143490789950a991a0e76985cb03420aec4cf920f148243dc4ca82471452066488a8b668cc709447a7801b0a5a3c6c0c181a1003a248c8108917156225ac4468bc900d22422323c3050cc619bc32382508cc70c043158623060a0944769848503420b9c00e85c10cc614a43418783139a12844b289411b0125969178dcb22aa484a341c1a10b961e0c2508ed3003a483c34185b1128331940bb81790fba289a341ced305761fc452090e51451198e2e08ed3034200742968f1b1e9e248c00d90210cc62734909922f1b96002434184f28cc71fc485d854d8a9a28a21f3c8251f1e143c4ca8a5a807f14a433183e7007e1fb48264883922e060c4b289011106384c4e149359786080463f49239e9e0a7c00b89228fe3484c3f8922e92472f6c2358ab882db2fbc694920f10be05b449a8923066e250222ac4551c89216642c89d8803f007c634818a91c7184c4714489952612244754ab185562ab648b89cc955731a448c45ab97aa34841038cea8a0b14142d5470b8e161b0c279845388a63aa2552d23324712a860f8825a953f1854331820507cd2a6e1028e32816b02d42778d68951f0e0c7ae4a3194b6299c25f8a629027204c5184a8d849a471a524c5bd14912816180917e88970fc470b433388960cca10ec5bb140902fe05f821c951302745984a83839a3c1253fc6951d05018e00b80629463184c80442d7839e0b5a33cc4d30cf1261e3588fea92e725cc55345ab930e25aa2d4c5a90b561c1a0a9cfbb0302054c80044c5946a28c4262892e94f708fc5204a399ec62232516c5bf070a28e24f9c28d21b635a205ac28d016a35a21c2c38501812666364922f03fe372a192ca33064a21a22bfc54707610d762bf8c7506b924ae0ce81a313e507560ea8be88dcf2f846d745e7868e0d2c51640b981720fda225c33b065e0d2454440b99e8a027c05c923d00620e14801426b84da1b9c135415182fe05440ab844a81cb039405a85e704d12246448892a91c7238c170499592f626544cc845294831a940cd49dfa55e1ec24abca7b143d236e46d8eed0cb124de917920b040e484a076c26d04d603b47a44925924a290449b89de91b7)) (q (ReplayFast.packedGroup 6 0x12ec2a48ed70552044a130c07b00f23a1401480bf04c209ec865836089b709344c289b7116e275c4ec863b036a3eb21b0c98d047623544c2427b85ce035406983610bf6044c270827b13250d8606a80b684c30b9c014824d047603542818703220a02dc0a7c43d096d02fe00e807b00f20b9c06a80d31d0a139412d8de920a20f540a780bf0a06177c130910502260a344c9414f80f20eb48db863113ba43c406e89b10656398205fc2e7003a3a141ea905100f601e406a80d31bd21394309824d200602fc5bb921f0c5e3d443b389dd0d52027c80980b907f21cc205cc21100f609342d080b9097622dc4db81b50322053c1b041918322452205fc01d00f601e406a80d31d0a37a452480bf0c0a1cea05fc51b16fa02fa1eac613252a2dd42fe8601075a15421e6c0d501a601e403d824d0092180c1af876712de00c407182b685ab19741a840b7856a0af45fd82d5016e3562154c0d501a6038c173807900f6092450d810f803a00c415486051fe2238c2ff8aa1021e146c6ac83cd07aa136a50dc0d3049a2a8c4f886050c06167421e496f9dda025a34ac695059a2d0a106c06f036a1abc2a5820d12dd284e358923494233cec5aa92848ac719dc5b0905d0ac627ce29589f30e5d28367bc90029413283486349f38aca34aa4eec0290032086402e479d853e0b245c94001840e1e7409a800093b7059c49740019dfa00024e9c613252920f6066883c937b11ac955472581a62aea1c9ca1107250d46818830b0e4a1d141a849b9921600a436948c584f6231470c8d1a936306e403d8079088126ae34a8fa48faf0c2c3eb499f8bce2ed2498cbb50f6216fc71f8f788adb087c284856d034d20961c690108fbb40cc7e081ec833f4a6c183410b8216011a0aac19f02aa1f72165c2cb104911466c7845119d90e8665d85c512620e824c7c1cb24f5262e2da919692ff093404249798baa036c6d2496f85f60d8a4b2c62f0b9e18343078f80928f046c2458f7c92833db419149358c723f42499c567172924c61178cba915b06f458648a9913222b419a88a8925b0c0c0d047b5849a1ed417d91a691df23bc4d788b305ee263a494c6c9145124968288270924735b4651918f1bcd23f636683f69013202446348f398aa31841128c5286230c447cd48e784e627ca2a9c24d23d609348de82f114fa154c53948bd8c222d2a42ccecd1c9117c6742898a8a9321644e64535810a04ba18dc0ef10650a1e143913e832b007429685690a6a3e647a790cb055a006400d9001032a09342da80030d6e0c14180905f18d228f47f2823b0be2152418d823d0b46017c08e850b003606fc91f912303fa104c8fd88bd111a2934553841d06862bba45ec7f10a9d104e56087f1137d017e239805e836347444948a1b036228220cacf4f0032006c00b8f99053e0ab429a852d08263e647a7801920020a7c29690f5188a067c0ca90cb01ad104e80090f5188a067c32290ab081615a400e800304a208fc1b39251033628441fa8a7f082628e23f0c4d90305186623586188eaf08743f04579a13209c20eacbbf0eae075225fc9c1137612fc4de43a392920e8c22943db87b615e245cc74d158a24b4539410983720604084810b016d229600e8f27152a3dd45c148838d62464c4bf8b82901b12144068f0c88fb167c2b3847c8843295c2108a648f27093443d8cbb0f25211e518835c8a5314a4423487b8162460a432c01b1f41217e8fd910912650a6e14d8d7a908f211c6bd4857953a0d044af48479b7e47cc612402f837200ba095cee50b8a40f2031c0630061017e02f812a907b17145a842638052098c800480f965a13b2406c6111e4d1e4e452879288df11bc7c7465189de19440cd480782ce332a3c9c24d0f2505d60ba920a816f02dc50047ef9f56391a3eed015048d1e9e6d085c51b45181e3188b750c0d0e4e3d38392870f0074298838683e739247318e2904ea07ca0c6c18d13891f261028203187912be04e84af1f511eb63e48a14873f37b41cf81ff040a2032251c4a312a91dd6554850f1eee2492391c52d215500360068cc904663992006c7230466328c6668c81001a3272391cdbf1cd2386c0068e328e3308cc5f444af895e0f72385c99514291be61218fd68d4b0a1c73f46a38d463ac42928eae8d47147c2908eb28a9b1eb42a6468390ae09f414b8c1886770cec494833d14110a0e1418d7a86770cec1a389508ce730541d48e2a8cc7198c45e8963066e251a331c8fd1435191e6648edb04563812313c1f71ba117be73c8c2b040237022f3cf79048e1ec48d645d98d361a4c8ff4553883629d20c6c18d137d1536132851a874308cc63b4321864210f21cfce0f245643247074329943e284c5194259873e0eac1d08e6c8367096419481b310f1150e2a183948a1b39a470d84e7850e3472250c0cd10c90ca612c88f283230ca41a189aa81a3064406844458a1207c480c821f1e610f9e423834d10790dce6138e66867f0ccc11382331c0d0cce85c8cca8523028c136c935197107664978931146906ae703808f199505fe1008dd482fb30fc61a83eb178905b60d5817d235104861a18fb0807f33e41438db0800f0a0414c8cf680070074003852b0c52189c31080030cd61fbc1d786ef11d9000e00386290a560ed486580030bb1001e00386b102da04840d08303007e) (ReplayFast.packedGroup 6 0x9340ae831f1405003605f800d194500462af8ef120d5003e2e28d74801b02fc0078097016e0e5c1fd910b001a3932007c0b7012e01ec1cb807901a6035405f809d039a02bc04480311fea022c0468011001e01fc7268e4b1b6e030c0a28e1501aa034c0778e450bae038c725853b0a3e2dcc0e6824d113a23243f3910b13ee0c2458c8c451f2609cc7278119058641c451b892f0ab6156432b81ad032502be8be824d0192030c05c80af0ee21b7a05cc1cd22fa00ec68b80e306fa288204ece4d1c2a379c725844b0f661c848188e32812f02dc05f80d501a601e403d80c9072e025c04e81910172030e72685c51c9502e605c90eb194639346f38e4b1b6e1a8c225853b104102e68be8ca321ae044a04ec0b9017e025c03c809d081e0e5427f910507f202868be83fb143d027603d81cf00f2034c06a80e9006202e41d680b720a20e0404e892b0432035406984870bbe18c204ec1cf023a2c6404e90510a860b8a04ec4872076142c2f1847f0729025e04e80b9039e02dc06a80d300f201ec0748031012e2c6410c80a0812f073c06980d501d200c412680970492043a04bc097081e08fc23c820b0d9a0fdc82c8fa30389027605c81cf016e0354069807900f606440748031013a030c7ad80e9049a0574191810f1ea6082e9168703038b24941ca410f81d209343b391b720a2121c13485030c91030e05c83ad049a24cc31840b9817e0354069807900f6043c0c88615021e02dc05f807900f60e5c05c80c28323073c04f929e8187073c06a80d3019203a4018809f23660fe40618cab194a32b463e92a9194d030e1268e4d1c9617145108233157902e605b80bf2196435c1d780d5021e02fc03d81cf00f2034c0748031012e093405c90ab1f46168429588b3049a271c242811701aa034c4e1846f242a145c91089ae81730ebc087807b039e01e406980d501d200c404f8097049a0fdc248844712de0b6405c85df0a56030c81640b980f601e4018809f016e1d7c94a8b77243e18bc95386a913ba02e2089ce4b1ada05cc6f3410f817e328c05f810f2196434c0878397017e02dc86581131b6e05166b6812b807a07ec79e4113817e392a087c0bf22fa02dc05f8397022642dc0958deb1b7632ac7288e571c7607141b5853d0abe43ac72c810f0cba14943d98eef0d7e174c7808e5308c2111a095c0bf216e0e5c064812b191a32b428f85c5207a41aa095c12b017e379a095c0bf216e032472683970abe04aa089c07b00f2034c06a80b7028a09cc0e7824d01d20574089819d163220e486e828c822709cc19190dd02260a320aec6930d3a0da43b34145817e0354069807900f6073c0748031019237b404489231cae32b48c68d76821f3cac7728e58816f0354069807900f6043c285850303ea139413091050bfe02da087c77d02ba01ec03c80d5048607a405f80d300ca093411d819104c2043c0e8903721963dfc3188b77216e184c242849123463e3c1b0820b0e3e1bdc13d82b701ea0514463427b80f640dc1308f7f0c262ddc8d1823b017e432c85b82a51251043e130824d00f2035405f824300f605743be823b0322034c0878b63056609ec12e91b91c6509ee07487e304e21a4c18c882715b9043e130823b01aa034c03c807b0882038c0878b77056a02dc950410f81c6072c0878a270922230a130c24d00f202fc121815d0efa08ec0c887e7017e0354069807b0d4e26c455490ef13d506460e586b107aa4a147bf869b16ee47fc7a68ded13d5057603c80d50486072c05f80d300f60934139877d04761f9c0ae86a713620a340c886b107aa284494280ed0c3e47fc322866d238a45f41fe8890832309cc3f380bf13620a3449390791c7a1e4c68a415d849a01ec03c80d301aa02fc12182730efa08ec3f381cb0a16144428181f5171a2d742728ded022626c4493887b1a29053e8a382050cbd02fe12482e701aa034c03c824d003a02fc35883d5104e26b47a680490c1a09ec1e6876701d2232c13840bf84c201ec03c80d301aa007405f814f02ba064417390372196078c3188503075a12447c79003073e027c154439f85ce00c450280e313322672130c0bf029e20241738db5132e08b46ca81ff1a89064600e82e70fce26b4309880b08822aa46da415d829e02fc00e82e701a609343b386850b7a487c8858f4110520e7c25b414f80f2093411d814f15463dfc0fa922d0879053e00e823b05ce0354069807900f613940f8803102ba06440a782612539053e03d801d00f2035406982e709ca00c40a78f4107a6184c1ca83d3017e0ebc31286ef1e6a0aa61fc87b483230b9c00e823b03e205740a7807b00f2035406984e5006202fc31883ad0922400c0c882a9016e034c25d824d03c61ed41e588090aa217ec3aa86470b8a2aba2fdc24d05f623ac4868913121e24443e885128aa32a9c1e0c2fb12110aa61fe87b483230b9c06a90cb016d053e03d801d00f2035406982e709ca00c412687e7096e053c2d087030796138447183bb07ea239c423415d80f6007403c80d501a60b9c27280310476090c0ae40bf803a0b9c06a80d300f201ec74280bf09ca00c205fc0bf00f20354121827b1d0a08ec069819102bb05741e0831c84f7007417386b107aa4a145cf89ac84c304a43c38b5a8323007401480bf047601ec03c80d504c2442c4db819109b6))) (q (q (ReplayFast.packedGroup 6 0x474411d8528839b03c403182a5114a43d20c2c249030a018c183812e830b03c40e681850a2a475411f823b05ca1ac47f38645200200a434f418580c62e5c1da83a7047a491410c91d1030908660de80d6830b08ec89b40f181e2022c03182a50c6103c6031812f047a035c0de8f6d00c60e9c1da82a5047e03c47a285a708d103c62d086b124da067c3088c45054243f45604063830a018c078824905be0a944e98e8522d638ca0c2c0f100c608fc76c86450cde3d140c385a70e6104365fe923681e3092416f810d0476473c80080191e9e03c4907410d854a08fc11d806301e219142b481cd1db22f84296926a81e300348a890011d72432c06a82490342018c11f80bb05be0a9407882bd021a31144e986b120810436152800d22a240040318645047608fc0b081270b4e277c1fa926281e30734131810c80c708ec12482df054a07345cb80f1001a06848a880d51d7240040318db51552098c15e406381e2003475c80d522a2018c3818b970476092411f82df090a0a941088577043215240c289d6843340040d081cd15520864131c2b5062a0fa20c2c18513a226dc35789d9123e22dc18984e91352264c30e892084332aa4131832a830b46a44db86af1e3e276448f88b70e9a3ebc1898fb102361e244ea89a90d16119a078c0f105be09245cb823b030a086417082010a910b865f581fb130a2b54612421997fe35141038548830b374461e8d9503f2261456a8e6481e3018c5cb823b01923aa45f78c3b1b9e0ea4025800921ce331a031c5a10e062e5c11d8249047e02ec16f82a5019212ec1fa87f9030a137c0318087215e40043868a2320562f841d88ae880c708ec12480470176073417082190e1a102c0788063088d0b868e7920f09b5098e15e82bb04c609742bc418587ea00348a8900101aa00348a881a105c24334249918b0d2605843869087057a061216fc2df037215a480742df854a0b7c124867523d20b8600681a11d190b7e0dc85690b421c0c916900f017606e40e680d707ea003420791511d72124c8a19001224622f4020880e8597003404142c39eba049a152c52b054a43d2154c99111550a960e6852b0d6215a40a3418f91de3fc446f41478cd6007a093c08b00e5048e63b8d5b044e105208bd167146501ce1528073001a019406a818f033a049c091922522a227ec1f482a90efa093423483f907fa048c08b8611237a47ac2a981b5058618c431988330d521fbc1b1874d0dea2b043d684b3028d0b0e2398df707f6285a154c073031e049c0ce811701a60354152800d049a46f403282a90efa47ac0da82cb0aa612146fb82c3028d0b2e00689fb049a18c47de852b245a1c0c28d8a83134d0aa61c88b531f7a48b20c7c073049a003423487250c2200341268eb922a227ec0c7848322ba0e44890850914d648b435887f52529063e0c7844916b6207428585110a06487c5c683f8854b01cc308824d001a11a409482e1071a20942f480f101aa034c1e44253854a2b32039c2cb001a0c642a9824d237a47ac17b8b3b1fe20b9c15482fb05c6266c039811b218a0324032831f054a3e6c3a686f523ca03e4129824315d1094e30982df04a609741888a90863f0b2c0068319049a46f418f91ea86330b2c173877c85c70b2c006824d237a0b8c19c91eb063226fa19cc24d001a0b8c16591bd063f0bec4df42e3801a093412482e323d50c6617c925316750b8e006824d237a0b2c17d82d9a40a09344eb42cb80ca093400691bd00e609248f582cb036a122c7ce86f50e9a3f2c032824d001a46f4039824923d60b2c0da848b1f3a1bd43a686f30f0a046c576868706f10b2e006824d049247ac03291bd036a01cc1548f9d05871bd43a68fcb159501ce0398ac4855346f4416848b00e50a965a08aee8527189c6ca42858526260213dc5bb0b4e103404242698a561672130c5230b8a0fc43c0842a84af0134824837e841716cc27841c5803a1d5a0e1c0cd2279064e436841d14b106460c1892e80b73de43d8805b0bcd05ce2ca924b1f01057652e8f7905bd0516035833882573f148fb81a680bb044c5ab869700b9044e12885b5048d043e00e817702f210b40068eb922a20fa2080ca1d146903be1008715200903a612685891181030e0808f91204902fe80a817a817311446c840b783ee08146e840af88a20a3c13b8d0c813f287c43484191449027674e8eb308ae34ca04bd0d521ad0236126847c801b0034045c249034101ee2e2858280f3201c699401383f6004a027c0d501a61022018c4ef0595004e0098231045e31fa009cdc5045a3222006c0bf1c9602fc6518031001a432c04b80bf049a0e5c00983e11ada18541f7803d1c2a159c44280791c9d004e00690cb017e35b40188097017e032401e81fb02e6385400980bf009e391c1d68e40809f00c400680bf049a0e5c2428de7039a15a403c8e4f0a56013c87a4079850a486a018c0b7017e36da009c0b7017e36dc05f8ca3012e02fc70a8377001a432c05b80bf01aa034c03c807b072e022c0188012809f2d548f840139ada00f402781c306d6392c86b8e430122004c3b086d10e26095c00a40318ad2073404f8f45243200c480183f501de42d2045c00d219602fc1cb808b1aa637ac6f2822d0255022e00690cb017e0e5c04590ef1c7604ac6b5408b844e0c2c04b80b701aa) (ReplayFast.packedGroup 6 0x1e41a28caf0426005c1f08273190208ec19f81ec842706545e28017055601e41898cc9002b0f8429d82010cba171477487ab0f5e1cb43db8287066a13d2008c5c5038e0dac0268539047637bc2af80110e0a41c41098014868b005c15686a307c20654189829f04e600ec0b391fb184a386c7338e691cca03340e380db0baa17140e18dbf068a396c29c823b11aa37bc1b58010868b3b4c93382bf07fe13f219ec5d51f2d0ce601d8037178907b60f68c90863331340b3919b1cd10b7e2928e6685ab3a2c6fd82d5197d099668f845d08b639ea0d8c1670076036c2ea830b1e4a04120cac305034105160218057208a044e006807c814b0684013c2490109005e013852d06260a7c15682ab03923d3c8658195002e006401980a50006044c6128c0f178a023c113892f0f360514422867306160a1c43087330846410a0a2c22713fa0c2c60a41138626009c8658c2502ce2f12052c24d0c9200bc1248767171e02945e48f7b0ff20d82052cc25181e24bc1138bc4804f0aac29680a5004e3d3c00c81131062051400181b10b4210c43fb41b1855614b405280271e9e005c0ca8183106209948c881b10d99099605282ab030619bc7a78017032a20c43c185cb03632e3c12341138ace196492c85a2804f0aac05281450a5a0ab40e481951e9e005c00d818309aa0fd43f088310362163c2e585cd0da6009c1828112804f2cb40018b8f1d76009c82f41b1a45a167412887df0d0905160528065055600ba052c0a50006065412681450a5a09247a78017151a019415682ab0ece2e3c7bd824d0a5a167c2b381c91f4602341d883b507c6241c48b8ad8814b02940ca8065036209341c641b19e9e005c0e4852d032a05140d890590b4246441248767171e069a0d8c52d028a167c2b3856520b23d3c00b80a5032a01941d3839d04a20d9c4988390814b05142968195014a3d3c00b81b1232209243b38b8f1ef60c620d8c363014b06540a2852d053e0724126833d014a32bc19c883f066a0d7a0a2c1c905560ab42bb852d06f2163c1268003028a06540d882650b2e198c2e685cb0bc2417c76c883f06be18dc4a78344828b06540d8826506f20934001859700ca47ec1c28145115106c61bc819500ca3e040d882df071e0e7216fc379049a000c2cb82df0496474216fc379049a06c47c08003032a0a7c16f838f8a8e1ec216fcf810b2e09340328bb705be0fd41e187831022151453c85ef10b906c61bc824d0006065403281b1071b47f48fd883f044e0ea4664438580da01bc1f3883e83630de412680030b2e06c441f835f069a0a4693289c0836306c41bc824d0006019415682ab070a2cfc43e8a1512ba0a444dd438583623d3c00b8379049a000c1c2838f1f0207242968a5f055a0aac30c806508250e160d88379039214b452f87ff1f0106c61bc824d0006165c29680651f02151c1ce8f4f002e2e3c3c1824b23a21a4c31b81c914be006c15682ab070a15dc1268597000601941ce83450362245c50a894f12b906c612680030b2e15dc17384bb060a06c44a7895112c606dc6fc434585ce2134440838d09760d141828876871b245c43e4385889212043c1437d86023b4a1bcc52d06c607240ca8f4f0032005c1bc830112a90de61248361860219243b3836103ea48f433c922c86c70c14128435f923a2132189c30503420aac5eb82ab18ba0aac18981950a5a0c14180835f1e9e005c1b08003107e34741138d0286c30934324876703ea2e3c82c88fd24590d7e189852d060a068418082ab03923d3c0ca835f062a255400c90a5247a0fd4861923f150234721afc567060a0684001824d0c922e342bf876686270aac1898d32867b3ddc82e854c867326944394319849a167c2b383e315650c5669883a917ad0c4e1558c5d06320ab41558d35062a1974189852504e634c41f885c509ea0cae3dc83298f5217ca18fd0a308163d1218cc2ad055634d414f85d51a1907b632e85250abe07b43d982178e421cb42ea8216862b0aac68e431385563474155823318b90b1e1d489be82872eec38c8bf2827f10f404f402d805a252c189824d152e1df454390890e9a1bd447589a905f6050c0978c1b027e01bc08d8a8b09222a4a0a1c24d152e003471d854b151504fe17d8485058e4432016c94b0626092418a8a4503420c0447581ad05ce093454b8a8723ce1d3437a802d027e04dc534811905ce06b40a182c781f22a4209fc8eb060229a408c81a113520b9c1268a97150e479c3a686f501ea077c28b813f090a01bc54582c703d2483a163cf951a8500b64758a45060229a408c89a9035a0b9c1268a9723ce1d3439c86f5102a0c6407a813f00de081c0fc8a8b202e0b1c549868f06be00b42bd8a98863307444d48a9101f216aa18ac9a904e623ac4a580f70626074c18a808719d50c567cc876b03c2077c00c8501043e206a189c94b068e473c3be830514890a7607b833d053904561648114813f0ca4126809e8207036c2ea81028433031c4cf4025804a0862188c00d07690bbe006928c85c71a8434a42e1801a4912031c24d00c50b7e27f867a854b09cc46e41538376054a131c1cb13d9075e0eb90208433005c1c241cd89d634b20e0c2ef113506160e08af881e30944031c063054a18c404580bb01e2018c15280c9030a09cc0e6852d0b320ed41d392450432)) (q (ReplayFast.packedGroup 6 0x1ccc3ac8111129a0a1c84680ff127e047c186840302621b3a03dc1ab012207b474a403b802e002406583a91d5d002600b82ad0d46033c06180110196005418982ab04e6002401d8cc50426332201dc65d02ce08cc01d83510166117430d87d51d1e07b470040098022030c32e8017055a1a8c067801506260aac13980091992059c119803b06a202cc3c88ef31c0a07b474940098022030c00b82ad0d46033c0658015062609cc004808919220ccc2af82170f6601ea044c65d006e036c0b382331dd600ec1a8845f1bfe380c0448dfd01670fac05940898baa071c24f807905aa0224230914b088600a428883dc811314e41b5825706fe02243ac855707b901e623580788013005c15686a3001209cc18980c3002208cc32e80cf02ce04dc18485d5019600dc06d81c7002a0a7c18f823b0206012c29d8201222e1fec38b81eb0f4202248e54103904602cc6e440098022030c00b82ad0d46033c2ea83130196071c00a82ab04e60b9c081845f189a331c0f68cc106da157409687050da2032c11d8009190104b629c853b197e26f464041038cba175401b80db038e25e408185f902d604b43e387cb16462c8439687b7129a0a1c18783350386330c0f68cc106da15742c187070b8616a429b853b211d070e3bd85d5038e0dbc127843b092a428c660855d0b061c1c2e185a90a760d5a061c017055a030c759417f845208cc64c40c3818600440658015002e0ab43308ccd046612820bec5bf0b4d030e00b82ad0192004418980cb019e005401b8eb1199a059c11987d71c1208ec330817f1305004600882ad1cd100460be8e65018609cc1898015019e032c657801705be0ca42ea803701b60ab41098e6106e617140e18dbf00220c2c72d8e630522115c36e8e5f1bde11ac0f692aa8187005c1b98e65066e005c16f80cf0baa09cc18980c301f217e43e78777019632bc196832881870cdc1398313032a005406780cb195e005c16f832902d2398c01b82ad0556040c59f83191cca0b7c06685c51f86030c0e18def076236fc0f6846b13450cde3298313002a32bc0b48e6302ca138a196c0cd0b8a10ca195c201159d0ca600b8e668617149401b84bb08be196c1f68681020627245718069049a2222148c313019600dc06780db032a09cc7cb8105057e1bb476986c31b7e42c4214417da3f2032e00b8195187e065461280cf002a065400b831304e60a4406585250cba2f140b3823300760d4422f8c0f187607b40be80b3186900ee01d816712f10a461568195188206541898c371dd62f120f6c49f2145033e14f80171c5a0a7c1568e2f002a06541898e2b182a386c2e280cf1c4e0f940598c9c819f386c18f8de10452157c2c187bb0dca1e5c64e40c3956e2ad404ad193248101e68a5802906f5019e6ef86dd1935005600a801722c1005603380151cca0c4c0b38cc8802b019c067831302ce06545e2829f193a01e40618095002a0ec41be8c80819f019c03c80c3012a0e5c0ca8313067230940678cae80f3005c7338017055601e209bc743050d019e0338313195e399400b8e67032a309419c80c3012a0e5c067c5c5019a44f46df86dd047637ba033c313032a0ce400b82ad0d46030c04a839707c20a7c13980cf193a33245e28ccb1646331c32e90e912f2330c22e8cc507f20ec423585c500ce452c82a913d0046142c8808c80819f0c4c0ca80c3012a005c14f82ad055609cc0678c3f1d5638b41fc80db06721a8c1f083b5076203340f68653026e04145a286eb066e1cb41434137813a127c2358bb10886452c2888029026e0cb20f6d0e91d3a127c2358bb10886452c288802907be04de2028ed8819f0654061829f04e6033c1948c3c816708cc2ae80911e563f0405940cf8466005c15686a307c20c4c0ca8339018619743ee8eeb012a0fe41da83b107fa0e1461b8c0f139e127c235840517623b62061c095072e0f8400b8313053e0ab471780cb006e1a8c7348eb11d6633340b387271c1217140668b510185032e1568195188102560ca82ad012a31040658095055a3ac2065c2ad002e07b404a83a91d66171406582ab032a00bc04a8017055a3acc7348ccd0466033443140cb92c209341af40c38476375204ac27305560c4c0ca81ed067e0a4414f8e1b01860d842e280170129030e290845d026e030a04ad1fb1cc20d8c565406781b6171432e80370a42032c067834501fe04b40348067012a1eac3d992731dd102562ea80db038e1974290872d050e0d54185830d0db602541958580812b13ec2ae80950d790d162ea865d0a421bc43e785f285230d8432e8379067e07b40ca8017055a0aac1d4834512c600bc14843858cba0f8411985c50f7a426a1bcc361067e065400b8313053e309460a865d0b8a0de43d9872d050e0c241859141181d0de61f084f504662f121b0c313053e005c71680db032a30fc01b833f0752399c1b081ed04e60de408286eb0e5a0a1c19b8a1486f3065400b8c3f067e0ea41b08e670ca60c4c22e8379060a47421bcc017032a0aac017830504a23a941b1d2030b6a3b621b0c33f03da065400b82ad055630fc1d4834512c600bc44080cd19950d16388895e867f005c7578195187a07b414f82731cca3324194ce2b0baa1974292823321360ca4371421381b61f4a0f6c2ad068a33341a2829f193a0d1465780170556) (ReplayFast.packedGroup 6 0x17f404f81830cda00740f2cb7d0e5d027e0f282930d623c2c00e86010c063ecc2b6843d053e47dc76183fd0c063ecc358890b0e36027a14fc601003a0a4c3018fb30ada10f435884d90cda066c619809e85271ac4785801d0c02180c34d86a10c2231a47e2861309b205dc0bc90531f66192c11e843d0aea0f646cd80bd12ad054618381f10ecd0376301860103c203743148b1d0c52188400e85fd0c02180c3588b7d0336069c33681831d8643c47d9856d088a091c18380370492092c7ca829081bb1ac4785801d0c02180c1498a43053e19b441a82ab03420c1c0f880dd0c520074300860303c23c340a88c0517de483c2268233045e31c2155c64103760784786900f08790a7e00e85fd0c020a765be8f08852700742fe860116fa18a42fe86b11e1618848bb86030c02007414983070336069c6a083890492092c80f4293a2ee04a42c58b7d2382066c87682e4852321a450b842714650a1e3fb8597203d09de5608ad908462232132cb772509095e1a1911a846b3f8c09242138a5619c42c888ec841f184431286d70905063e2ec91970e5d05f616d82d30249053e24789ac827709248f4800d22a23ae400e81b905ce04ec0a790cb02fa2a7c2b38ec707d245120bec24d031e16820a7c20f154a47a400682e7029e48940298fee829f0b9c107813b038e053c0c78f1d02f9083e09d91e9001a09341738055244a053c48182fb23e905f61268904827704ec8f482e7001a2a943098f4b008205f410781828423245c03f420f84861fe4093417d801a184c7a580411fde44a403983f502f904ee8f482e7001a2a943098f4b00821f3400e83f90c1200343098f4b0086010475c80d303723fc47c98b6b041e090c15e85dd20fa04ec4ac872e8277003409d8f790585083e5968fee841b151492a41b58b423e8c301884a833f099468e4159a4063bea057c7ef017202bc13b8b1b1a1d046e48484b112d501fe4e68a2904260074106800d041e1abc03f890915f60bec7e5857b0e9a1d2c3a786f50e6e1ce439487c102b22b9c2d685c902362bd424883b4823702ec170896b12120bec0da800d06b2046c10886970b7a16e40cf881314ee3fec80b848504023e72108c46115f60d0c00691730176091c1088063046a07446024159801a103c2df83b702b23c4c4b5415992120bec7e587510eda1d1c57d857b02ca127457b881913022b6405483f280ff01fc14386b1042628a4106820f0d5e00341a98291121225ac57a80bb05f63f2c1a0811b0e9a1d243a587370e721ca40cf80491fe229dc80b860b03d2091c108806304ae056456c425784ae2b9c2d687a30c6e2e120cfc90905f60d6452d81d3053a2e042f68485033e04ba12bd003081e25542518383078a018c12b4291803a084c106800d06b2124430881511e4d093e0dc824e850f06e4106824f801a4782023c00d008d083e1268af8841b093457c8213036a0f0410641b5836a2422106c9091582084c8f3874d0e3a1bd4514835900de152c106841b128e083c0f48ae715ea07443d880bb00c60a1c57d824f0342435a143c7b10efe103c7a2857304af19144c3424f8a9615ec62741518bfa18045be86031fb204bc3108f09060e069c32281f102a1085e10b88e105d2234a122cc4b16b9085e17b82f11475084e1248aa683db23cc115823119c907ae69d8c5f046233ba0d8c1b10ff9025e86b80970525071e0e381f7040a376a0d8c1b103ee081464341c79b4e07fc6a741b198ee07fc631414f829e45f2065c1a1049202141d690030342032c0e38245060639c404281a106ca06c20e3c08503420d9c1b280cb0fb6010c0e38003087a000c2e78324838f06841b280cb010a39c411e892d0363124456e40cb810a000c15881a106ce06c453583f90a0215ac2b980cb0b9e070e21e8324809f013c37041b18e56105a0d7c82d035e12342458af4835f17d448641aba1da098a0c2c453122e3fdc1d48948826b07343f78135188505fe5ac800906d1059e1478d3082830cc468e413786d218a43404131937e217421389d6825b09fc1408d34823f3b2483241119d8e10c2082c469049a1fda081c0f71a3903fe86089f3123103be06880db810e3472068c16501a224042f588d081a303dc07c8a54819f11ac3f440cd8576002415b40cb80123c52061c22520d502ce0068002815b0cec4f08a47068224e204ec09d015a36241188e80815b08b41198daa813b31ec84f8ce0812305fc708822719c1022614482750516339a03dc1af02921bec37e86f50dd203440a0407980123e62038c53b01dd01360c28ad88097226407e88aa80771a24886403780aa43e40068f6e802b1adc39540118096004400a401780121f9a00ac3ab1b05004636c832a8013033c06185d500220c4c065803701b6071c00a8017055a09cc35180091996059c757803b00f206c40828e070dd61afc0388e8b06d6013429c908d20da1c1c1ff83b90b0e3a52038c3130022059c065803704e6033c06d81050dda1b54061833d057e005c7698dd3019a012c100807080f3005c00482730626005406780cb0022030c1568eaf04263a946658167006e036c0e382ab1e0e027403d80891d1601e42358e9506da4aac6fa80cd1ba602b402586c4811309cc6658f07013a01ec22b8eaf04262e9c5d28167006e036c0e3836b009a095c36586c10d8e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c86582bd051a00347388655104e487c0d4902114b626644c940538d9248bc102920a80a30034020807d00a6014401b8e710b0a054c02e4173851a0af44c940b39a2e02cc10281ff19c502ce67881f719f900ce2958173031e00cc013c1a10166009a019c173006607cc042806301a60aac12341f3801a0cca0b9c173049a00cc04290cb075a000c04b832d0a56168c2b3831882e7093400e80330a56163c04285cd0b960eb434c8c6902e505ae0f98811084e477207ac7030b4248b483a408fa0e634c2019c0f500aa020c11d8033048600dc0b181cb0cee158c41483f504e6103c19b85c1049a163c04280031e820e5c1d68533066a36540b1803700aa020c019823b0cee072c2b183e107ea20a4139840f04860cdc2e0824d010a000c2c78397075a3d04299833518d6355c6c58d8d011e158420083bf0eca1b0c0b584f2866b0ce419a8fb6866f1764397416b8396158c1fa840f0cee20a4139823b006e058c29580cb0566177c312861f208e17041268f81010a14cc2a3839702d60cec4028d8b066e363219dc3350673048c7498e89066f10045124335840a148c86984c282d735ec54d8e6481eb00dc0c1910b047605ac68e8caf226a03d20b5c80502d624ba07ac0f51cc50cce05a8250865b0074314861f1be639da194c01d20ba27ca193c801137d01de23b8fff00ed0c4634c83ba846308fc10f8641033503464b3808701a103be0778966801f003c6bb40d181a2345a10dc105085e13420a1c21b028608c41168c2e85d3010c09742e1931e4a5216ac4cd248e260212dd02704b5007e300801e806b420c5f5803518d50b4e3588f7503350b2e00e8f5c858310bc093429d9eae242c47a8eed023908861c88491072906462b882e8824710540918221045a325a0b4c169116e01ac25f416980d201b447d40f581ea12ec0b48190851f049c80f427992d203e4348426b819636d2089cd1d238a0a3c13c8d5e80230eac00840838226020a0b1c0431ece015416541478ace103a05ac0590d6a02d42b4856724de254a05ac6b5003a02d42958146816b016435a801d179e1d7c31885990a5a0ca480183ad17c2031202cc24900b2166420b405980b23d4c00e8199103e164435a8147003a2f3a02cc24904d601642c8841680b3105c121823b03961ad42cc80d90a3620d42778fe10042008c05a83650cfa3ddc0b18058816b1ad412180d9016a19f206cc69901b109ae2a085450d9a1ad416091df04ce092482c826b053a3b8c2cd429d80062dda135c2490a8e3bda0b1c4d309b2058a133c66b05c108d6001800d049a092413383f70e0648b4283831107620eec242902b049e077c173807f132a36020dacd851aaa35f46bf809317d103c601489dd04dd02d62cc8591003a19d433b8bce811b19d433b804d1d1a19dc318404d846a007433b804d0b221664935404d849a41647d180630cde29b402682d309ba0034910801d0cea19dc1d88f6d016a274c4d6884b0a5a2f3c0468567072a008c8c040b5809a488433b847124b60b52055c0871a2e029e14e8a50809b007433a8677009a16442cc8bce809b328c33a867724d20c9c7b0832d01e219dc90f89d3014e135c7b0832d1f8e06d4128852d1f46110c00e808d009a2c2436440a789ae0cb433a866f0cee02d452b89eb014e21b40dc88db0b4e02aa05acfa3016a3ee4391826b11890c9e719832d064e255c1998967014e214a199c0a30152221a193c063064e089c6f3432d803a37ca195ce47074a392a194c23b12a90c9e1938677049a3e8c90f86cd0c221ac4337863520b2018c05d824700fe4a148af8023099216ba193c677243e1ac4337863524422a8a18fc0350a3e0ea441e422388aa39220f6c1ed11e633cc1118d0686331cf45db80c48627276426389cc852f0a5414b8d34844b08944374261a0ce3ed4130430f8bb219c434c82128553347490782a8861b2b5448a4101820228a2185c8ff01990bc61e7906a85d30c5c10f42e18ce2066a049d0630802024c3ad42df84e6021c287429d85260a7444f4117822e285a16dcaa51d090b564e989ac85a70b9c04f89d31ec2094409d8e848587007493542bb813e212207fc2bb01fd0afe25489b8846b003409740ff8b661adc8408fd511b2103c1c1856701fe214434d8613075a08d215dc24d0006420215bcc690d9904862bd812085632e4c84b42ad8b32164412242ab8b7216f400e921f189614ac4c5429f8d723a3214ec0f901fa233a149c0f901f624e2008c2010021014e02880530991086e5e68bbb045e2f0a10bc03923dd07ce4298463112d064e0c98a52839f08fc0cd40ed8c0217f45be8fe681bb0a8c2ef86010c421ac40e780ed0592037405d8635048e19148d7856c81db29ec076409f813e007433586770bfa180430186b103ca3c240cd872f0c6a3d847de860f1eea2a0c1dd8fc704d63e0c521821b0526085c7dc8e6303e632546c942938e8225cc7678e3305d229dc2268e5e84373a843a08ecf1cc1085e74384eb13ca085c71941e58bfa180406e414f803a297a06ec01d16f9027e2fe8601003a027c32281e5013e17f4322801d0c020a7404f8fc7003a18045ba821b18d1027e04f80dd0c0217f47b0801d089d027e14980dd0d62180c2fe8f61013e2cb40c1866d106206e4270848f025e408c0a781a921ae0fec19342938c02) (ReplayFast.packedGroup 6 0x173401a827700ea417483484d1020a044403c808101b2021424983a71415036603c803509a20414088807520d2417413b8081003a036409183bb11e1048e03c8035010a0e9c3f68ab281b301e401a84d1020a044403a82770b66021419490910416103c15f915b132902062d98035003a103c5038241077610440308ed304962e3c37c80eb023a0afc0428995126e0b3c0df4075806a134408285b3003a16342c98075090a47c203ac03509a204142d986b30b261634088807900ea020406c8123038a124c4154123881e06ac50440d98b26163400e80d880eb00d426885930b1a007403a80d98c8631a43c140758032041432c840e806b01d401a824d00c609240ff876702a2151492d922c80eb00d410c824d00c600b412481ff0ece01e40d080750d9a16841f087f907ea499c05b91d1142e048c0ea89bf040e06d203ac24d00c609240ff8767140e00d405d81a10d362e3c1688f0900460c1c3068f6d064609c426480cc806b06041398219049a018c016824903fe1d9c0f480790342032417383011da6084401a92631db248b403a80d9128246e206cd1a90f8a096445888b906b500d612681ff0422018c124876703020c04769821900f20684126801d00fe07d42858533245a416433c807f04e6018c06c8f39006a0e8c22989951f6e25ea0fac1f50b0a03342368916842317647844181849a018c12481ff0ece0c1c168818104ce19a20c0c28703020a1c016824900f2093403181ff0ece0c1c16482190eea347428781a1042220dc0b788cf052601fa143c219010d08de48d86451551086612480bb034249120ffc249034247a403c802d0492090c0d081ff241e16fc12691eb13360d0408b41ff805a09242df80790342018c12681ff2212045a0ffc02d137d060630d807e82b301e4001801d0262407c1488251081e031c8018f430b7e0d9c1fa8567078e060405283a702b220440d4c35d033f08ec5f741818b320c3c0d5884924a206a20accfbb0606128a088c327049a0632081c77d016a2ddc5c1406f8696040a00fc6b104a2007c2b486ef0ace184410c8058803f0074128801f053e18c200fc66b003d01b604f86b1003a05647b08365060601b404a85970b961634143806f03023b0c088415984a2067c00e81050b6608dc0ac85930b1a07fc7618b5d0efe124a11bc1050b660074920806f8b26163415b406da03e134426c88e9094501ae47b806b00de01b4421406b90b601ac45a41fb840e07ec5fc4091846e024465e42279bc6089c64f428f847e173a127c34912ed091600e9003080a0c3a11bc0910ed108d61b28030841f027c414419f8b2e21520c7c4f10926083c5bb40b7872e02dc042839c816f09341ce839720060a3a001c02d0005026e2b8809a809b0f443f780b9016e0f6a024c6b924d100e610280391e7900b6026802d001a09340978049031714ac0c74049801a01241d8802d16ee487c0978491009a018c3be824f03160124031824d07ea4aac3b3418b849a3db4191876723723e347a185051cc5013600e86b1009216442cc802d049a3dd493582450bb2062a024c049049a00341da852b0bb24644397404b892218c2024c02d049a168402686b1109218ba016c249049e067c006807900c6093401685990b2208d433a83b11eda06ac7a48767009201fc48d80870552347490780fb009508d60cf82bb1f0e00b42cc800d00c609343b3823521da0ec211ac19f05763e1c016801d05a500b60cf823500c60aec12782371fe20b9c8d49263010e12ec536891b01de34748c288cd06b600b43a886ff15a625ac49e80fb114508de127819f0cde191432182e9123608dc73142e9833e3fc411ac19f00c60c1c024800d049a0ec47698766833f093c174819f049a08d438182bb001a0ed41d8927d04210ba626f819f849a1684916800d00f20b9c03183b1076a12140cf83f50492430c20791b91b02483c16ac0610441067e006824d0b420aec1d8823505aa48b403c80630492067c1ae898485ab00341d88505049a168400682bb00f212ec11a922d00c61524124819fa18646e490780611e8608840cf807e8577003431483b4811b212404689aa854b22fc102820317950a161d7802707610a0616a828480f701a403d40d9849a01243b380d917e20c2c1084247939a0e6c18984bb097a2754321809f24c506267cd81890939056604f815883ff0aec04f8f2683ef153c0c981d3149907ce0db887e838f2f641038cee835308c41234173825a139a0aec9b5052a352a0a9c1531a6a34741408d1082a7054c71082991c5d054e13f86a4821308cc4ed4093983638dc6f28e3b012638d200fc6b1003d036633880d88187149c06140eb9e6a12ba01bc4ff006d01de075807680fb0024174402580460092039d29b054901760e3863c80ab09740ae40518212451201bc50b151d00ce6938a2c804f432c01381a100aa00dc04b805100ba00cc01385cb001a0eb446c85cd0342259439e4055804e00cc86581a102e6432c01381a1012e017401380330b9a172c0d0805504c90176028800d004e0942028c97f004e094403180510f62049a028c051004e09441218037004e06848658033058220dc029807e80a3009c12880630066014401b82430582049c0c688370ff20842028c25103421ec40394027804e01443be808480a300cc5bb803300a2)) (q (ReplayFast.packedGroup 6 0x2de406a80d3049a18c45ba863306361ae409383c305ea03a4195809713ae261445b89d9018e26dc4ea84b30f4e2c940f581331f5d03a6006816905ea2de45ba80f500ae020c0208145137e017486b91bb016604e407440f5801a05a45bc89fb049a009c3188b5516ea49b407a922d02b105b60b48145001a2de412683e102da009c936416d87c20034126917d0cbe451c0b5c205031905a605b82c1001a27ec5aa921f0486124c8859051024e16dc2dd8f4105da435c4df414787f6018c8694125813e021a089c0cd216d0416066917c81cf033476540e1849a03343324015819a0052056c087014e02b468e40cd81c2033414240e182d6033405b81050b2e093401380e701c2257c089824d149a0d342a7887f014623ec0348bc281cf000c06680b7020a039c417812481cf000c4178105049a000c066802707ee172c073854f0b2e16540a381690b3600640f18c2c828f04141fb824d003a04142c7859518d206cc2cb83c302d2446c08980030aee17343c18637077a17b474640e78822068c5bf8f9f01ce063a092c597019a09342bb84bb07ea13545db912f0226446c0b4863903e63ec2082c0cd20060412070d003019b05b40be80cd0006051c070905d075a0b54092417d80060384933817d024905a60b4811281ff00cc04340e1828e009c07f8147049a000c0708003024903fe06680fe82db007400185930d6616340b685b302fa049403090ed1fc105f6013814682db051c001816d004e04920b6c1470b263d548768782828f05b40b580cd000605f482e8147072a015c0974147803a000c0a3850110a1051e0b580cd02fa051c2d1417d803a000c6f9416d800612920b4c257149903362c78595003a05a42c780cd0006049400e8285075a2142066c2850b9a172c2c78595003a000c2a382631da6146c16b85db056a1e94066416b849a000c29a4113964e2b32044c1130112345c14a827f1ab905a60018df310522aaa0acc7f9228504fe6fa8ab31bea04fc05b8903049a48048fa8105017a1c6c2db853f243e3d0421082f71c6504fe0d091fa827b071c69c411b814e3472085c0871a2e040c08d40e38466089a063c9850af62762022c23b17c100ce89991e92266031c1288045024a0184769803303e216d432a848f002a099429582d681c33b4c0f885b5003a124c75d8655002a0c4493440c7808a20bc0718045003a44cc12080c718ca2d6437340458006077c02280e30496031c11e81c2808b0114128405f87fa17dc50f404580060052019c473092644cc8ea825108e6038402f817d024a3e3409e8033008a042c32a8015041e18ba09ed13323aa094407fc01d01fd038e35c91330376035c071817f0ee6000c181805f09da28041fe81590fd604f409f41598946105a0aac597005a000c05a81e682a3029400686e0827b1aec1474123854a04f207dc0fb1fd9047e020858501050476286812d1c5e0a646864111842e076a010c0210032020a081d1a501f203ec49e41018446345a07bced322ca18d206cc25101032be44468a290102109c560408181b2229c4b580f7111a2be40408afb0eba15ec57b8101083e3d0c5734081860a0202080c28109c6168466d40f781b2021c484896b14b603dc68e834714510366080885b02022be4929886b10ce074c35c87730ea6000c081888f069215ec06c8d8700ca0ac2081c87110d6027c8458711110621d456c832f04aa15f47114101a4a6296c48486b915f228a44e6806903a6040404f8f610006422c3888a9115b20cbc2be80d88203494c52d8a2915f224244e681d300d22bec2bd83490ee603660018c2f002e361a040c603020501e62498e4680eb190c797406b800604ba01ac1890936125c7d740038006040403a80d9010201ac01a808502220e9c1e183f50b2a163c2cb85cd006a021403c801d20be20a418082af03062554282819f137d04461e185b3006a02141fa85950b2e01e400e820b0926044408e835d04763d1410e8fce823b05a45154111a00601e400e8389147a061c0ea406b806a0214080807501b20fd404085950b1e01e400e854f022231a431486b70b961e0c08e899500d62b0405b8b7124ce4834116920e823b075c2549106822300d403a80810b2e036404283a7159a04041fa85950b1e007417385770b9a172c82f8f090bda20a431b8a89060a0abc0b6911b03062dbc3e1410180ea03640408035149a26141e183f5006a02142e681110b2e01e44aa8101033d04462ca8035003a163c30b8085078616cc1fa859700f240341258301022208ec0f88f81034a0c442f2885f0e15044630b87b117de194408f84c481b3103c04085cb0b9a01d42ca858f0b2e00d42bb8a4d01b204442a782e7159a446c1a186ad036600746348fe50c6e0ef46fc85ed0c5a1214560845f11f61a3443f41118496020206cc0350a9e293404080d900ea165c03c8b270222064c0fb834922de499c9074111806a01d40408597164e29342e585cd0b2a163c00e8c69060a1e0c88d81b30c6e0d0c6fc84bb07ed036601a8084810300d480f840f006a04c4148901f00ea01e42b383c307ea0564042808109fe140c2cc80d906ce0d94063900322a60474088816b035104462df8fbb02aa40bc16884a281b300d4128408187ea159c01a859d048a079c03c86b524a2061c33e90e521da400a03ac03509a2) (ReplayFast.packedGroup 6 0x3402b400f801a00040238003005a0924031800f00760dcc02a83b50a8e018402d403b808e0924554402d805a011c12485b0805b00340008003184a00b4732803b0b8a01c412490be80e33a046e2852100e1018e554802c80af0ed41d3800e808f0004001806300ee0214023910f0c52015c21e8701010e461448d8d1c808f1ac403b80630002000c2aa8b830c7e011c0ef876b0492006c48d8449102e01fa023c0010006464c0458047085e151c3588386808f09340318077010a0004001843d170618fc35885550116023400e800d1eda475408b88c71a8202c404384431a3a011c07988ad0ee90236000800301ba0b24441408b80c601dc04282490002000c126876701761a1434e85bd130d021600691d5000208f411f80d7037a08ec183928b0d361a4c31f82e501e208c203bc0110001018e00080030c8a2e0c0068f6d000203746224055801a02dc1d8800e8077093480d80da805b00348fd400f849a003c08b803b0492215c00080110071003e000800f00230024008400f801a3c4c12480ac80030924031802d072e003c45b803b123e06b44c2824d13ae0034064916b136e1abc84487510dfe01dc4e280a9048e15f402a8cad19ba00040a4407780c600b48b0800f0076247c4c2824d13ae26dc844874b0f7e1abc00688b723aa04bc24284e9132601dc4ec851313521fcc4904077849a275c4db86af116e13a44c989cd01f23fc42f84063801e00ec48f88b7130a003412689d7031a26fc16c8f19037a45ac4db90891e861d444ea86ff00c6053407c89cc80c70934007818d137e0b647a189d50076247c26089cc809b124c097404580660ec2007c00f007706e400691e0801f003c01d8045118e0bcc4fa40458076003c0068249096e3fc402290d1237100ee007800d007601167328209184900ee01d81cb001e1df416d8613008a2aa411b80ed252901160068ff121a2251201dc00f001a2f846e1804d0efa2aa40e091b905f60bcc16e8a71128627ba007c00d049a003c031803b17c20134296877d232e1d9a01dc00f005a003479480ab001e072c016824d041a1df401d82ab0c060ab43588b7701ee086a01dc00f001a3ca401d802d23a230b201dc02d001a01347cc877d1e52474403b400f801a022c042800f009a1df475f8f29155247448dc83b11da6151c309825d234619342978b76801f021401d800f040e01146f5803b001e081c72b800d0dba048a022c00d00890216045824d010a28ca045c00d0fc9021611d90b68077003401d4079835e01e2009c013094d00060008bcc81070034042405181fa0502025c0cd248100e6043811a806f000c5f080cd006e09440288569047a08fc041871b026203141cb815504d2012c1fa8703057a1dcc6238549010239247318cc712f62524229822d0072373a041c003006e03343734051800603343d886e6806f09340068083002200dc016806317c2275c3d89205137d00de01b8051011608bc1168cca8117365c1198c6a80a30044041800d073100ee61185c5184100de0088083001a00dc0868984806f004404183fb049200348ea8fef05b5004601b8003007610f40068083049a129c190824913ae0e84398823f07f2000c0068143087a47547b68051003a3d1486f840b144619e432782a3061a3b6404e8dc51a3a004458e40378116000c01d843d060200347b6801d017a00dc251840f0f1a2dac7b2408b8006003401d8143094e0c84163403b810600348ea8f6d00a2022c01d8305001a261490785b10c06203201dc003001a00ec602898480770934519800d0b8a171c73288c704920b9c01d8d29130900ee08c81090076283a045c30113e9020e00691d51eda014412680831da6022c164800304760c7421e8a3305fe473c001843d1cca17146178d87040e2612045c00d23aa020c7698f6d0a8e09240308051049a1fcc0978221011600b45d191b91e0630b41ed8e668117473c61690fa810700341d88083001a47547b680512006093408b899b01160d341a08253244247aa045c00d185a05bc4df40838476400c001843d049a00341d8811680ef14b432480630392003412680c9041a01345c685a1153a159c1f08ebb081e2ba404982fb2379016e1108f0301dd015e124830680ab0d040548238809b0134029c6031fb101360469294801b022c0b48057028a020c020816d01ea014c00682bd009a0fec14689e2809b1df4477400d80a605b4006816916f20354026809f1e9a03447a988ee809b05b40298ad901ea05a402b808300820514006824d00aa016c84a872500ee0bd4026405b801a05a402980f502da3ae4067906105de1cfc02d40cf801a2de431986b915b23ae406780770252237c42c40cf801a1c945758b5b02ae12ac7968891027d01560b6805315b205a402b80830082051406a80d3001a0934067849308e61c9484a808f020205ac7b94053801a05a4074927f01d205a400680f507f237640a28b4902da015c041804116f2035406980c900aa3de42a392671da608ec1708473078a0f0c12d807f1e06059427685d11cba1cbc029817518990156074816901ea015c0418041028a01540d8805d21ae02cc09d810904d501560b4814500aa051c4c2405581ea0fe407a8169028a00345bc8985087a3d1412482db00aa42f2074c0f507fa12ec1fc8169028a015c0418041001a))) (q (q (ReplayFast.packedGroup 6 0x1d404780930c06007405a878b0e0240d403e805300b617f430080630c4203cc03c8d63035e45dc1c4807080f3016c30180dc80c701f402580531d6e180c00e80b51692023c049878b0e0240d41ac806b1f7a01e452181af0f1e3dcc057813505f9007604780930bfa180430f81e504ce018c00e8199015207f416540a980fa027c301806b00b618a405b80d10002345c17c80a8811f016c02b404b83ca012c056861f03ca099c3978629012601ac301809f017a01fc4d09023010e04040478f73040a0ff405540bd815a079430f8267012602f41fe8468817b02b40f2872f0c86180430f806304ce024c358827b22a20ff448540ad8c0604ec04991f7013e180c05680871e12020c049806b00fe268427581cd095a3a82056c6010bfa024c301860702763f12049c09300d6180c04f808702063472049c1e50cda01ac301809f0d62066c784872f0c22021c0498e471a2e001407e8106812719b4358819b0c2201ac301809f0126001408383471e19024e05684d30c06027c04980870d6219b412586010e5e18d42fe80d305160a2413a80bc815b19b43588603013e021c300819b0c221cbc31a806b0bfa290c05680c5000a298c0818d3714c10316145828904ea0d1c08380bc815b180c04f80870d6219b40cd86110e5e18d42fe8601015a0a2c14482751e1a02f66878b3719dd02b65218603013e01ac04389e9230a3c3469b89e68127027c301866d0d623c2431a810b0c0626b203ec603024901ae02c80618d62038202dc5fd0c02053c025405984960202026c00d174501262f68172807700343884037801a1ad4785402384560bc200ec6b1026d00464228315053247ea006c00d006e0042006c011004603bc01d839d08d6007408d80d7019a01c41c5800d084e2be43cc8108801b000c0668023003a004402c811b0076013406d80710066003c1a68049001900ee0668acb003a2b34355807100b2035c7a1804d003a15dc5668ac712be05c401d40598046004424880cd01e9004609c801d019a008c02c812903460044001806100b601ac87a859d13e204ba035c07d000614ac1da80410579018600e80590022000c5bd81a3033a033487a904b0b3901660118aeb0046016423a801d0006046431880cd0a5604c202cc13901be008a026c01124a6046201bc4910045004601180d70022031406b8023002216442cc80ad009a0e24030838b006e1ad42df80f0809b400c0564037a49202b2008c0ad24920042011c0d7019a00740118011015a1c0c80180370192103a01bc023003a14ac04940238046033400e8b970a5a465c916859d0ace00dc2078a6e806f0a1401190cb092601aa011c01d019a1c0c00e80590046046c06a40238006013400e805902362ddc011811924a6137c90f80d70b0a42bc01b83ad0edd00de08c86b9250a00da042c0b124a6402a02cc133003a033491680230232035c042925309be0fda026c0230886000c077804d025e007408d404d8926046400e8023019a494c04084df08b1007609f80d70b321644001801d0585008e06b80cd0006015c0118f4300b1008e06b80bd0006008c077804c8047008c06b8f4307ee033491685670b3a4214142852d004e3e3401b40bd9e8602b2011c0bd00363d3c06c80d709a6033438180bd0046311c223800301d2046c09740e980060ae404940d9816202f606b84d3019a48b405e80d901de3d0c84240d980d602f606b84d309aa033438180bd1ea248b41fa80030926046c90f8b77097210fc0af900114de0a1206ac0030579008e06b83f50e1a134c066922d0006006c014802301aa03a4295852d0d36024c12f88f8817b193c0b08f51024e12d2049c011015a03342d0900301260e043818f43081e110c1fa891701b1024e09d80ad01fe400a01ac75f00ad004609d80cd031603bc08c80ad019a000c91686b9243e49a45068a850ace16742968be1019d003606b8577084e0044016800f01263c843a88747006a3d0c00640ad819a01c409f80cd0e0641e40a0922d027602f405680d101f6414c11082848283033405b413f819a035c0aa8070803f0334001801e827702d4099c0030c6102d60018133016a20a209cc003026704bc077c003004e03ba098c6b9208d04ae4aa8070824f035c1fa916281af033406b80cd0b4202d60668003016a015a08dc0cd031500762fe866b003a400a08cc0cd00ad03860708056822f400c0544001800209e2040c0010101036600080d8803f000400f406d800201b205ac0010169007600e8212821b000433241098002061207bc0010ca903d6000829081e7007409540f1803a0e4a077c0010a6903b6000895681d3007495340dd800210e206dc001099d035e00084d08183007406040d5803a056a069c001058903460008690819f000409840c9803a31ca062c00103cd02f600085188177000420b40b780024282058c0011ce102b60008a388157000406240a9800236ba04ec0011081024e0008374811b0004192408b800220fa042c01d077501fe00e8d4080ef000489340718002407a031c01d034d018600e883480b700742d240578002094202ac00110d9011e00088688077000443f403380022252017c00110b900b600088528023000443c400f8002225a006c893000300b40008055006600340178001801e00b43148000801f0004008800e805b) (ReplayFast.packedGroup 6 0xbe75780331991008e0e8802f0046065404b4023801a00bc13980231d5e01246644023805e019410281950045004e0e88012805f0744002802f009e0a5c14d402f809e0014032802f004608140b3402f800a02c40e8802f022a00d414a8282806b25b468e4031862e073a017c1d102b900ae4c28095003a031c015891f00aa015c929800506920102015c02f130a00ac00f802d076900ae02b8017003a028c013802b006200d40d8403180622762015c061069a005c013802b012900d61828035002e009c015405ba4a60012028c051241d00a6036802900b6000c04380670c5618a4829802d00ea017c0ef8003000205e40bb8531076228640648381080e13bc3258f8500ad01b6014800307f2019e02d802d0119018e463804705f201a460e405b80b600a6014808680b7188c3158629010e077c052801f000a015c045875f184a1a0c53d80e4809b1f244574049847600ce3cf8e04805b002402b400f86ce08d2004c485005a003c019809500b2028c004806b09960d3407c807a801f00b4000805b00120d342bd804900c60132004c02d0002003c0518067000a0c14004802717c1019e0008347004e09b2004c027001211ea007c01d001d016e016803100ab00744ec4049801a009c7ee4031805e10943ae841f138a27547a189ca805b00c44518031005a247c00080690092008c6128305003a093c0024049806201b448f82e7003a25dc2bd804c8063494c0068049087a08fc11e801f000a06ec3b98367006218a428790530ea6124476c809b0c95012600281bb001a3f640f08b590a02140c4278831017e13840248090808300347334035868e001200fc01f006a002488781df00ae00143b581e10ebe219408e4035803e015402b8773003a00d400b91fa803f0154006801f02860ea4253401f801a015400f84b31639007e006843d00aa02948a8823f003e01048998eb9018201c200fc037003e06443974055803a2b3404e805b0106019c02a8063801a009c004806280cf00340138c0480c700141a4909680ab005c04e805b009b00340138c0711410126024804d01c6388c1158dde809b012464d829918ad00ee1209296804f00ec006802707f1012e025875e8077009c2078078806f0acc0448004804f009c07b8036804f009c00680170476443c3ce81df00120244002804900760a64113823318ad00ee61280671c4500de0138057006e3f643af8b92806f009c121805704760da40cb803b002e00dc0f89187009a0774927856f2509013681b82648077005c0f780379da60ec404f40298ee6015a013c00d009900960378a34803f0a3415e8004803320ec002400b8002020a002c06300ee103c002807700fa0f0c01387950f120064005807724920202005c00b0e02007a00cca6300ee02042488a6100b210dc00c8024804f01dc03e83c314c60edc0028081004e00742488a6714c201645188934804f01dc03e83c3003a28c403b807d0786298c1db8081003a299c31c8499004e296a002c037000a24f4527807700fa0edc1e18a63031200a201bc40f00ed00a600e8a66800b01dc002840e804f10d421b877914c1009653088d700161192002c05500ee01f41e18a63149e06dc04089eb000a299c5188639024100661bb9002802f020c8858001002e18c2000c019004e032c1d6849100ae03dc8018059004a00a402b8075000202cc11d81ec80530214027400196ae0002012c05700b203dc058910b0fce058c90f92532042047c4cc4019875a0282002c00d00ae06ec35a8037000a00ec4d5919307ae03ac4858025003200a404c8a2f01823ecc1c0893b0c9500d603f834d00690276566857b013900d6007842700c1005600a80348143005408b409f802a04aa04ec0151595000600a8000812b00544eb4093802a28ca047c01501e9023600a80ec8103005406e407f802a036a03ec01501a501e600a80ba80ef005405b4075802a0232038c01500ed01b600a897480d700544884033802a00ca031c01514c9018600a8b0680af005402b405b802a033a028c0511809014e3418629182d014632e897c809b08ec21e404b854e3e12021c065004500f661282071cc9008e60e80430106008c00680a0804700341f08e4d0096025c65180230476379a011cd6d007a392c2e284f90186008c11287b30e42256c1988e328097392c7268d6d072e09846514043983a432c726804b1bce010c0f18e4b0a3a171402681050226328c83587b30e420852026d0cb1c9a392c2e2804b1bce28cc1148e328097432c726823f1c9617140738667146501161038dd080730014318401f94b628fc531837114c1007600e804d00060074358830502190076030824b003a0204002800d17062ddc1b2875f00fe26844d58f270c821a043588555003e00e414e803b010e264c0658b5f0fe100e6002800d00720fe45094039803e0014030824b0076034a00fc01d001a0014030875f110626ac7938681023a021c0878044803b001400f804b0ebe220c036801d010e1d7c06e808305be00445c98039014e04b45e98d111a2633dc18f8c568097015c00ec005003e0252002c05b011e024c301804b003a02d43c58701206a01f4029806b013e1ac433f807f00a200144c940519ac6041c0288488800b2684002813d1056310c04e823b00d2200c45d405b811e00740498603016a)) (q (ReplayFast.packedGroup 5 0x2c000800700120014035812f00560be4021400b80ae00042bd800700120034013812f0056005c02e4007803e000602b800b001a00140038001025e00e4380804313120bac4fc4001811e003400380008017015c0068005000e1dcc497834b001600440078d1c8003000400280630055002e380812f0e6a010a002c0050007000c0034005800a00ac00f802d025e005c013800d00ba36d411981b0800b001402b8985025e231c02182f30e0227d2002c01d0016231c02b8017008e26140348c1d05e600144fa400b918e015c0498a350d56011c4c28069001630745f082f3048627d400a801900b617b439781d9029624bc02c86370fb100461398028800b012c002400f84e64612003c007014a003c01180110c520e9a008c273074e00a4008400f800e007c50b4007804609cc003801700020544007801b06ca02c4010801304e6213c0bd90dd02ae358c5ad845100b10086011800704e6054400d83670162000400b8072801f004c00d8367004609cc00381510002005c0128021016200bc007805924ea02e45ad840b043d00be0588367002e09cc28782e3006208fc34f402584e610f4497801d230a34741a58a3480370684003400f816246d4166803121b9001e017910f0036003c0118273076a00a402b802f06ca20c4427802b000e138428181e08037003c011827300ae00bc3a98b92801f00bc8878023001e015c13983b5005200bc0158007005a09cc0f0876b125e140c00d826f118e2ce4012402f801e004c908802a800f054c017812d1c5e0a64003820117a500be6128201007e371a007c057004609cc00783031725003e0118273076a00a402b800f0c52143a007c2410486003a011c005060a015a009c00d0066008c0e88013025e00dc014827300562f8411d8034802700ac01d82730046420c0e88b490026076c38480450e4200ba01dc02b000a074c02b8033004600f4020827d0c523e1402483b300763b4c0fd4049800a00cc01181d101164684029403b806638aa01ac02303a2048c01d80351839010601989708077008c102820318261e7c62740358046074409182071cae1e7c6f54033806600ac009c00d004e004a019c023006600d4002805706ca0d9c015803d008200ec3b18edf0486222a01dc005052a0a5c01d89b2808300ac01982c9008900f6011803c806b074401980031692008c13982a305420444384872100ae0d6417f802b008200be11d8023006a081c0174033806600aa022c04903f20112024c02313fd010601181d11e2e044438787450f52483c028897d069e0c2481d893709ed00d65e28c3f042a303a019c02303a20132011c0230055) (ReplayFast.packedGroup 1 0x6015c000800700120014097802b00860bac17c80570016000400380090e0200e4472400b80ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28394 : (runProg 6 (evenMask 217) (s28394,get4 s28394 0) p28394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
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
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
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
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h70 h76 h84 h86 h87 h88 h94 h98 h104 h106 h112 h116 h124
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s28394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4266 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,(R (R Z5356 u86 86) u106 106),Z980,Z980⟩,⟨(R u40 Z1978 40),Z6774,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u124 Z3002 124),(R (R Z7448 u34 34) u98 98),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R Z190 u84 84),Z4867,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1295,Z5653,Z1295,Z1295⟩,⟨Z2240,(R (R (R Z6922 u34 34) u70 70) u98 98),Z2240,Z2240⟩,⟨(R Z3228 u94 94),(R Z7732 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z482,(R (R Z5022 u76 76) u106 106),Z482,Z482⟩,⟨(R u124 Z1424 124),(R (R Z5859 u48 48) u112 112),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2526 113),(R Z7071 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3458⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5198 u84 84) u86 86),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1796,(R Z6504 u94 94),Z1796,Z1796⟩,⟨Z2774,(R Z7243 u94 94),Z2774,Z2774⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4606 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1081,(R Z5387 u86 86),Z1081,Z1081⟩,⟨(R u40 Z2042 40),(R Z6826 u116 116),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u124 Z3101 124),(R (R Z7585 u94 94) u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4912 u76 76),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1317,(R (R Z5721 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2327,(R (R Z6971 u70 70) u94 94),Z2327,Z2327⟩,⟨(R u127 Z3257 127),(R (R Z7759 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5072 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R (R Z6061 u34 34) u70 70) u98 98),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2543 49),(R (R Z7125 u94 94) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3517⟩,⟨⟨(R u79 Z750 79),(R Z5246 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1827,(R (R (R Z6559 u34 34) u98 98) u116 116),Z1827,Z1827⟩,⟨(R Z2803 u86 86),(R Z7284 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4737 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1161 87) 88),Z5521,(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨Z2122,(R (R Z6847 u34 34) u98 98),Z2122,Z2122⟩,⟨(R u127 Z3152 127),(R (R Z7643 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4942 u76 76) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1343,Z1343⟩,⟨Z2355,(R (R (R Z6993 u34 34) u70 70) u98 98),Z2355,Z2355⟩,Z3319⟩,⟨⟨Z587,Z5114,Z587,Z587⟩,⟨Z1514,Z6163,Z1514,Z1514⟩,⟨(R u113 Z2633 113),Z7176,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5276 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1896,(R Z6719 u70 70),Z1896,Z1896⟩,⟨Z2859,(R Z7349 u94 94),Z2859,Z2859⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4787 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1265,(R (R Z5573 u48 48) u112 112),Z1265,Z1265⟩,⟨Z2189,(R Z6899 u70 70),Z2189,Z2189⟩,⟨Z3199,(R (R (R Z7692 u34 34) u94 94) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4984 u76 76) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1390 u95 95),(R (R Z5813 u48 48) u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2398 u112 112),(R Z7036 u70 70),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3375⟩,⟨⟨(R u79 Z660 79),Z5154,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),Z6404,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z7217 u34 34) u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5330 u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1924,Z6748,Z1924,Z1924⟩,⟨(R u113 Z2952 113),(R (R Z7413 u34 34) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z990,(R Z5363 u86 86),Z990,Z990⟩,⟨Z2019,Z6778,Z2019,Z2019⟩,⟨Z3018,(R (R Z7452 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z194,Z4875,Z194,Z194⟩,⟨Z1299,Z5662,Z1299,Z1299⟩,⟨Z2246,(R Z6930 u70 70),Z2246,Z2246⟩,⟨(R u63 Z3235 63),(R (R (R Z7738 u34 34) u98 98) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z491,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z491,Z491⟩,⟨Z1447,(R (R Z5914 u34 34) u98 98),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z7095,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3488⟩,⟨⟨(R u15 Z727 15),(R (R Z5207 u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1808,(R Z6528 u94 94),Z1808,Z1808⟩,⟨Z2778,(R Z7247 u94 94),Z2778,Z2778⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1085,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1085,Z1085⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z6834 u94 94),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u124 Z3113 124),(R (R Z7593 u34 34) u98 98),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z267,(R (R (R Z4921 u76 76) u84 84) u86 86),Z267,Z267⟩,⟨Z1324,(R Z5737 u106 106),Z1324,Z1324⟩,⟨Z2338,(R Z6977 u70 70),Z2338,Z2338⟩,⟨Z3264,(R (R (R Z7763 u34 34) u98 98) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),(R Z5078 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,(R Z6083 u70 70),Z1502,Z1502⟩,⟨(R u49 Z2550 49),(R (R Z7129 u34 34) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3528⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R (R Z5254 u48 48) u84 84) u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u40 Z1837 40),(R (R Z6564 u34 34) u98 98),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2808 63),(R Z7291 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3774⟩⟩,⟨⟨⟨Z88,(R Z4751 u84 84),Z88,Z88⟩,⟨(R u88 (R u87 Z1216 87) 88),Z5533,(R u88 (R u87 Z1216 87) 88),(R u88 (R u87 Z1216 87) 88)⟩,⟨(R Z2134 u106 106),(R Z6875 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3163 127),(R (R Z7648 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,(R (R Z4949 u76 76) u86 86),Z353,Z353⟩,⟨Z1369,Z5780,Z1369,Z1369⟩,⟨Z2366,(R (R (R (R Z6998 u34 34) u70 70) u98 98) u116 116),Z2366,Z2366⟩,Z3324⟩,⟨⟨Z591,Z5129,Z591,Z591⟩,⟨Z1518,(R (R Z6195 u34 34) u98 98),Z1518,Z1518⟩,⟨(R Z2645 u116 116),Z7183,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5284 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1905,(R Z6727 u70 70),Z1905,Z1905⟩,⟨(R Z2881 u24 24),(R (R Z7354 u34 34) u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3843⟩⟩,⟨⟨⟨Z158,(R (R (R Z4795 u48 48) u86 86) u112 112),Z158,Z158⟩,⟨Z1282,(R (R Z5594 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2214,(R (R Z6906 u70 70) u94 94),Z2214,Z2214⟩,⟨Z3203,(R (R (R Z7696 u34 34) u94 94) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4995 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5824 u48 48) u112 112),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7041,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3395⟩,⟨⟨Z689,(R (R Z5168 u48 48) u112 112),Z689,Z689⟩,⟨(R (R Z1655 u94 94) u95 95),Z6428,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u113 Z2733 113),Z7226,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3666⟩,⟨⟨Z917,(R Z5335 u86 86),Z917,Z917⟩,⟨Z1933,(R Z6753 u94 94),Z1933,Z1933⟩,⟨(R u113 Z2958 113),Z7429,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4456 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R Z5372 u86 86),Z1023,Z1023⟩,⟨(R Z2028 u104 104),Z6788,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7488,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4890 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1303,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1303,Z1303⟩,⟨(R u124 Z2276 124),(R (R (R Z6936 u34 34) u70 70) u98 98),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u63 Z3247 63),(R (R Z7744 u34 34) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z5051 u48 48) u76 76) u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1470,(R Z5988 u94 94),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z7104 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3495⟩,⟨⟨(R u15 Z735 15),(R (R Z5228 u84 84) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1814,(R (R Z6539 u34 34) u98 98),Z1814,Z1814⟩,⟨Z2787,(R (R Z7252 u34 34) u98 98),Z2787,Z2787⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4694 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1095,Z1095⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z6838 u94 94),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z7631 u116 116),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨Z271,(R (R Z4927 u76 76) u84 84),Z271,Z271⟩,⟨Z1334,(R (R Z5749 u48 48) u112 112),Z1334,Z1334⟩,⟨Z2342,(R (R Z6983 u70 70) u94 94),Z2342,Z2342⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z7767 u34 34) u98 98) u116 116),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z576,(R Z5085 u86 86),Z576,Z576⟩,⟨Z1506,Z6104,Z1506,Z1506⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R (R Z7134 u34 34) u98 98) u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3559⟩,⟨⟨(R u15 Z761 15),(R (R Z5261 u84 84) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z6611,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2837 127),(R Z7321 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4761 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5544 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2140,(R Z6882 u116 116),Z2140,Z2140⟩,⟨Z3175,(R Z7657 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z374 u24 24),(R Z4970 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1376,(R (R Z5792 u48 48) u112 112),Z1376,Z1376⟩,⟨(R Z2370 u48 48),(R Z7007 u70 70),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3328⟩,⟨⟨(R u79 Z645 79),Z5138,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1525,Z6228,Z1525,Z1525⟩,⟨(R Z2671 u60 60),Z7187,(R Z2671 u60 60),(R Z2671 u60 60)⟩,Z3618⟩,⟨⟨Z864,(R (R (R Z5299 u48 48) u84 84) u112 112),Z864,Z864⟩,⟨Z1912,Z6733,Z1912,Z1912⟩,⟨Z2912,(R (R (R Z7359 u34 34) u98 98) u116 116),Z2912,Z2912⟩,Z3854⟩⟩,⟨⟨⟨Z164,(R Z4831 u106 106),Z164,Z164⟩,⟨Z1287,Z5607,Z1287,Z1287⟩,⟨Z2223,(R Z6911 u70 70),Z2223,Z2223⟩,⟨Z3214,(R Z7723 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5005 u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5836,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7050 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3418⟩,⟨⟨Z695,(R (R Z5179 u48 48) u112 112),Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6452 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),Z7232,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3690⟩,⟨⟨(R u87 Z961 87),(R (R Z5345 u86 86) u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u40 Z1940 40),(R Z6761 u116 116),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2986 u60 60),(R Z7439 u94 94),(R Z2986 u60 60),(R Z2986 u60 60)⟩,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4538 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1063 87),(R Z5379 u86 86),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u40 Z2034 40),Z6817,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3061 127),Z7577,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4904 u76 76) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R (R Z5704 u48 48) u112 112),Z1307,Z1307⟩,⟨Z2316,(R Z6945 u70 70),Z2316,Z2316⟩,⟨(R u127 Z3251 127),(R (R Z7755 u34 34) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5061 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1492,(R Z6032 u70 70),Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z7116,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3505⟩,⟨⟨(R u79 Z744 79),(R Z5237 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1823 40),(R (R Z6551 u34 34) u98 98),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2796,(R (R Z7256 u34 34) u98 98),Z2796,Z2796⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4718 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1102 u24 24),Z5511,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2104,(R (R Z6843 u34 34) u98 98),Z2104,Z2104⟩,⟨(R u63 Z3127 63),(R Z7638 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4936 u76 76) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1338,(R (R Z5764 u48 48) u112 112),Z1338,Z1338⟩,⟨Z2347,(R (R (R Z6989 u70 70) u94 94) u116 116),Z2347,Z2347⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z581,Z5105,Z581,Z581⟩,⟨Z1510,(R (R Z6131 u34 34) u98 98),Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R Z7164 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨(R u79 Z786 79),(R Z5267 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1887,(R Z6713 u70 70),Z1887,Z1887⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7338,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4775 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1259,(R (R Z5562 u48 48) u112 112),Z1259,Z1259⟩,⟨Z2148,(R Z6889 u70 70),Z2148,Z2148⟩,⟨Z3189,(R Z7686 u116 116),Z3189,Z3189⟩⟩,⟨⟨Z406,(R Z4976 u76 76),Z406,Z406⟩,⟨Z1383,(R (R (R Z5798 u48 48) u106 106) u112 112),Z1383,Z1383⟩,⟨Z2394,(R Z7029 u70 70),Z2394,Z2394⟩,Z3357⟩,⟨⟨(R u79 Z656 79),Z5147,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,(R Z6308 u94 94),Z1606,Z1606⟩,⟨(R u49 Z2701 49),Z7198,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3644⟩,⟨⟨Z888,(R (R (R Z5309 u48 48) u84 84) u112 112),Z888,Z888⟩,⟨Z1919,Z6743,Z1919,Z1919⟩,⟨(R u113 Z2940 113),(R Z7392 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3873⟩⟩,⟨⟨⟨Z174,(R (R Z4855 u48 48) u112 112),Z174,Z174⟩,⟨Z1291,(R (R Z5639 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2235,(R Z6915 u70 70),Z2235,Z2235⟩,⟨Z3224,(R (R Z7727 u94 94) u116 116),Z3224,Z3224⟩⟩,⟨⟨Z472,(R Z5015 u76 76),Z472,Z472⟩,⟨Z1408,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1408,Z1408⟩,⟨(R u49 Z2514 49),(R Z7057 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨Z710,(R (R Z5194 u84 84) u86 86),Z710,Z710⟩,⟨Z1770,Z6459,Z1770,Z1770⟩,⟨Z2767,Z7237,Z2767,Z2767⟩,Z3696⟩,⟨⟨Z973,(R Z5351 u86 86),Z973,Z973⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),Z6766,(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨Z2990,(R Z7443 u94 94),Z2990,Z2990⟩,(R (R Z4174 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4270 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z984,(R (R (R Z5359 u48 48) u86 86) u112 112),Z984,Z984⟩,⟨(R u40 Z1984 40),Z6775,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u124 Z3004 124),(R (R Z7449 u34 34) u98 98),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4869 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1296,Z5654,Z1296,Z1296⟩,⟨Z2241,(R Z6923 u70 70),Z2241,Z2241⟩,⟨(R Z3229 u94 94),(R (R Z7735 u34 34) u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z483,(R (R (R Z5025 u48 48) u76 76) u112 112),Z483,Z483⟩,⟨(R u124 Z1427 124),(R (R Z5863 u48 48) u112 112),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2527 113),(R (R Z7072 u34 34) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3463⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5199 u84 84) u86 86),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1797,(R Z6512 u94 94),Z1797,Z1797⟩,⟨Z2775,(R Z7244 u94 94),Z2775,Z2775⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4634 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5390 u86 86) u106 106),Z1082,Z1082⟩,⟨(R u40 Z2043 40),Z6827,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u124 Z3107 124),(R Z7586 u94 94),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z261,(R (R (R Z4917 u48 48) u76 76) u112 112),Z261,Z261⟩,⟨Z1318,Z5722,Z1318,Z1318⟩,⟨Z2328,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2328,Z2328⟩,⟨(R u127 Z3258 127),(R (R (R Z7760 u34 34) u98 98) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5074 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R (R Z6063 u34 34) u70 70) u98 98),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2545 49),(R Z7126 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3521⟩,⟨⟨(R u79 Z751 79),(R Z5247 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1828,(R (R (R Z6560 u34 34) u98 98) u116 116),Z1828,Z1828⟩,⟨(R Z2804 u86 86),Z7285,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4744 u76 76) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1162 87) 88),(R Z5525 u106 106),(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R Z2130 u106 106),Z6869,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z7644 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4943 u76 76) u86 86),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1356,(R Z5773 u106 106),Z1356,Z1356⟩,⟨Z2357,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2357,Z2357⟩,Z3320⟩,⟨⟨Z588,Z5116,Z588,Z588⟩,⟨Z1515,Z6184,Z1515,Z1515⟩,⟨(R u113 Z2634 113),(R Z7177 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3598⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5278 u84 84) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1899,(R (R Z6720 u70 70) u94 94),Z1899,Z1899⟩,⟨Z2870,(R (R Z7350 u94 94) u116 116),Z2870,Z2870⟩,Z3830⟩⟩,⟨⟨⟨Z139,(R Z4789 u86 86),Z139,Z139⟩,⟨Z1267,(R (R Z5577 u48 48) u112 112),Z1267,Z1267⟩,⟨Z2191,(R Z6901 u70 70),Z2191,Z2191⟩,⟨Z3200,(R (R (R Z7693 u34 34) u94 94) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1392 u95 95),Z5815,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2400 u106 106) u112 112),Z7037,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3376⟩,⟨⟨Z669,Z5156,Z669,Z669⟩,⟨(R Z1631 u24 24),(R Z6408 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),Z7222,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5331 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u40 Z1926 40),Z6749,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2953 113),Z7421,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4370,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z991 u24 24),(R Z5364 u86 86),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2022,Z6781,Z2022,Z2022⟩,⟨(R u63 Z3037 63),(R Z7480 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4879 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1300,(R (R Z5668 u48 48) u112 112),Z1300,Z1300⟩,⟨Z2251,(R Z6931 u70 70),Z2251,Z2251⟩,⟨(R u63 Z3237 63),(R (R Z7739 u34 34) u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z502,(R (R Z5039 u76 76) u106 106),Z502,Z502⟩,⟨Z1452,(R Z5956 u70 70),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z7096 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3489⟩,⟨⟨(R u15 Z730 15),(R Z5224 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,(R Z6532 u94 94),Z1809,Z1809⟩,⟨Z2779,(R (R Z7248 u34 34) u98 98),Z2779,Z2779⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1086,(R (R Z5400 u86 86) u106 106),Z1086,Z1086⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z6835 u94 94),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u124 Z3116 124),(R (R (R Z7594 u34 34) u98 98) u116 116),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z268,(R (R Z4923 u76 76) u84 84),Z268,Z268⟩,⟨Z1328,(R (R Z5739 u48 48) u112 112),Z1328,Z1328⟩,⟨Z2339,(R (R Z6979 u70 70) u116 116),Z2339,Z2339⟩,⟨(R u63 Z3266 63),(R (R Z7764 u34 34) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5079 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1503,(R Z6084 u70 70),Z1503,Z1503⟩,⟨(R u113 Z2572 113),(R (R Z7131 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3531⟩,⟨⟨Z758,(R Z5257 u84 84),Z758,Z758⟩,⟨Z1838,(R (R Z6567 u34 34) u98 98),Z1838,Z1838⟩,⟨(R u63 Z2811 63),Z7292,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4754,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1217 87) 88),(R Z5535 u106 106),(R u88 (R u87 Z1217 87) 88),(R u88 (R u87 Z1217 87) 88)⟩,⟨Z2135,Z6876,Z2135,Z2135⟩,⟨(R u127 Z3164 127),(R (R (R Z7649 u34 34) u98 98) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4951 u76 76) u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1370,(R (R Z5783 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2367,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2367,Z2367⟩,Z3325⟩,⟨⟨(R u15 Z621 15),(R (R Z5134 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1519,(R (R Z6196 u34 34) u98 98),Z1519,Z1519⟩,⟨Z2666,Z7184,Z2666,Z2666⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1906,(R (R Z6728 u70 70) u116 116),Z1906,Z1906⟩,⟨(R u88 Z2889 88),(R (R Z7356 u34 34) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3845⟩⟩,⟨⟨⟨Z159,(R Z4819 u106 106),Z159,Z159⟩,⟨Z1283,Z5599,Z1283,Z1283⟩,⟨Z2217,(R (R (R Z6907 u34 34) u70 70) u98 98),Z2217,Z2217⟩,⟨Z3208,(R Z7700 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R (R Z5828 u48 48) u112 112),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7042 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3412⟩,⟨⟨Z690,(R (R (R Z5174 u48 48) u106 106) u112 112),Z690,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6431,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2738 113),(R Z7227 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3668⟩,⟨⟨(R Z940 u23 23),(R (R (R Z5336 u48 48) u86 86) u112 112),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1934,(R (R Z6754 u34 34) u98 98),Z1934,Z1934⟩,⟨Z2961,(R Z7431 u116 116),Z2961,Z2961⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1031,(R Z5373 u86 86),Z1031,Z1031⟩,⟨Z2029,(R Z6790 u116 116),Z2029,Z2029⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7567 u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4894 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,(R (R Z5694 u48 48) u112 112),Z1304,Z1304⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6941 u70 70),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R (R (R Z7745 u34 34) u98 98) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5053 u48 48) u76 76) u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1471,(R (R Z5991 u34 34) u98 98),Z1471,Z1471⟩,⟨(R u113 Z2535 113),Z7105,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3496⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1815,(R (R Z6540 u34 34) u98 98),Z1815,Z1815⟩,⟨Z2790,(R (R Z7253 u34 34) u98 98),Z2790,Z2790⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R (R Z4696 u48 48) u112 112),Z35,Z35⟩,⟨Z1096,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1096,Z1096⟩,⟨(R (R u40 Z2056 40) u48 48),(R (R Z6839 u34 34) u98 98),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u124 (R Z3122 u116 116) 124),(R (R (R Z7633 u34 34) u94 94) u98 98),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨Z272,(R (R Z4928 u76 76) u84 84),Z272,Z272⟩,⟨(R Z1335 u94 94),(R (R Z5757 u48 48) u112 112),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2343,(R (R Z6984 u70 70) u94 94),Z2343,Z2343⟩,⟨(R u127 Z3292 127),(R (R Z7768 u34 34) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z577,(R Z5087 u86 86),Z577,Z577⟩,⟨Z1507,Z6123,Z1507,Z1507⟩,⟨Z2594,(R (R Z7135 u34 34) u98 98),Z2594,Z2594⟩,Z3560⟩,⟨⟨(R u15 Z763 15),(R Z5262 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1868 u98 98) u116 116),(R Z6619 u116 116),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u127 Z2840 127),(R (R Z7322 u34 34) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4764 u48 48) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,(R (R Z5547 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2142,(R Z6884 u70 70),Z2142,Z2142⟩,⟨Z3177,(R Z7675 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4972 u76 76) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1377,Z5793,Z1377,Z1377⟩,⟨Z2382,(R Z7011 u70 70),Z2382,Z2382⟩,Z3351⟩,⟨⟨(R u79 Z646 79),Z5139,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6232,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2672 u60 60),Z7190,(R Z2672 u60 60),(R Z2672 u60 60)⟩,Z3619⟩,⟨⟨Z875,(R Z5302 u84 84),Z875,Z875⟩,⟨Z1913,Z6735,Z1913,Z1913⟩,⟨(R u49 Z2920 49),(R (R Z7360 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3861⟩⟩,⟨⟨⟨Z165,Z4839,Z165,Z165⟩,⟨Z1288,(R (R Z5613 u48 48) u112 112),Z1288,Z1288⟩,⟨Z2224,(R Z6912 u70 70),Z2224,Z2224⟩,⟨Z3215,(R (R Z7724 u94 94) u116 116),Z3215,Z3215⟩⟩,⟨⟨Z455,(R (R (R Z5008 u48 48) u76 76) u112 112),Z455,Z455⟩,⟨Z1402,(R Z5838 u106 106),Z1402,Z1402⟩,⟨(R u49 Z2509 49),Z7051,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3432⟩,⟨⟨Z696,(R (R Z5183 u48 48) u112 112),Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6453 u34 34) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z7233,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3691⟩,⟨⟨(R u87 Z962 87),(R Z5346 u86 86),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R Z1949 u34 34),Z6762,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R Z2987 u60 60),(R Z7440 u94 94),(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4540 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1064 87),(R Z5381 u86 86),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u40 Z2036 40),(R Z6818 u94 94),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3062 127),(R (R (R Z7578 u34 34) u94 94) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4905 u76 76) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1308,(R Z5710 u106 106),Z1308,Z1308⟩,⟨Z2318,(R (R Z6960 u70 70) u94 94),Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R (R (R Z7756 u34 34) u98 98) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5062 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1493,(R Z6052 u70 70),Z1493,Z1493⟩,⟨(R u113 Z2540 113),Z7117,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3506⟩,⟨⟨(R u79 Z746 79),(R Z5238 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1824 40),(R (R Z6552 u34 34) u98 98),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2800,Z7257,Z2800,Z2800⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4720 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R Z5514 u106 106),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z2107,(R (R Z6844 u34 34) u98 98),Z2107,Z2107⟩,⟨(R u63 Z3128 63),(R (R Z7640 u94 94) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z4938 u76 76) u86 86),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R Z1339 u94 94),Z5765,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2348,(R (R Z6990 u70 70) u94 94),Z2348,Z2348⟩,(R u127 Z3299 127)⟩,⟨⟨Z583,(R Z5108 u106 106),Z583,Z583⟩,⟨Z1511,(R (R Z6132 u34 34) u98 98),Z1511,Z1511⟩,⟨(R u49 Z2598 49),Z7165,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3579⟩,⟨⟨(R u79 Z787 79),(R (R Z5270 u84 84) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1892,(R Z6714 u70 70),Z1892,Z1892⟩,⟨(R u127 Z2849 127),(R Z7340 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4777 u84 84) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1260,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1260,Z1260⟩,⟨Z2149,(R (R Z6890 u70 70) u94 94),Z2149,Z2149⟩,⟨Z3194,(R (R (R Z7688 u34 34) u94 94) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z414 1),(R Z4980 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R (R Z5803 u48 48) u112 112),Z1387,Z1387⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7032 u70 70),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3366⟩,⟨⟨(R u79 Z657 79),Z5148,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R (R Z6311 u34 34) u98 98),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2705 49),(R Z7199 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3645⟩,⟨⟨Z889,(R Z5311 u84 84),Z889,Z889⟩,⟨Z1920,Z6744,Z1920,Z1920⟩,⟨(R u113 Z2943 113),(R Z7395 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3874⟩⟩,⟨⟨⟨Z180,Z4859,Z180,Z180⟩,⟨Z1292,(R (R Z5643 u48 48) u112 112),Z1292,Z1292⟩,⟨Z2236,(R Z6916 u70 70),Z2236,Z2236⟩,⟨(R Z3225 u94 94),(R Z7729 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z475,(R (R (R Z5017 u48 48) u76 76) u112 112),Z475,Z475⟩,⟨Z1411,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1411,Z1411⟩,⟨(R u49 Z2519 49),(R (R Z7058 u34 34) u98 98),(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3454⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5195 u84 84) u86 86),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1786,(R Z6483 u116 116),Z1786,Z1786⟩,⟨Z2768,(R (R (R Z7238 u34 34) u94 94) u98 98),Z2768,Z2768⟩,Z3697⟩,⟨⟨Z974,(R Z5352 u86 86),Z974,Z974⟩,⟨(R (R Z1974 u70 70) u104 104),Z6767,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R Z2991 u60 60),(R (R Z7444 u34 34) u98 98),(R Z2991 u60 60),(R Z2991 u60 60)⟩,(R (R Z4191 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4288 u86 86) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,(R Z5360 u86 86),Z985,Z985⟩,⟨Z2015,(R Z6776 u116 116),Z2015,Z2015⟩,⟨(R u124 Z3006 124),(R (R (R Z7450 u34 34) u98 98) u116 116),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4870,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1297,(R Z5656 u106 106),Z1297,Z1297⟩,⟨Z2242,(R Z6924 u70 70),Z2242,Z2242⟩,⟨(R u63 Z3232 63),(R (R Z7736 u34 34) u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z484,(R Z5026 u76 76),Z484,Z484⟩,⟨(R u124 Z1433 124),(R (R Z5865 u48 48) u112 112),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2528 113),Z7077,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3464⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1798,(R Z6516 u94 94),Z1798,Z1798⟩,⟨Z2776,(R (R Z7245 u94 94) u116 116),Z2776,Z2776⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4636 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1083,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1083,Z1083⟩,⟨(R u40 Z2046 40),(R (R (R Z6829 u34 34) u94 94) u98 98),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u124 Z3109 124),(R Z7587 u94 94),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z262,(R Z4918 u76 76),Z262,Z262⟩,⟨Z1322,(R (R Z5728 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2329,(R Z6973 u70 70),Z2329,Z2329⟩,⟨(R u127 Z3260 127),(R (R Z7761 u34 34) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5076 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1499 u95 95),(R (R (R Z6064 u34 34) u70 70) u98 98),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2546 49),(R Z7127 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3522⟩,⟨⟨(R u79 Z753 79),(R Z5248 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1835 40),(R (R Z6561 u34 34) u98 98),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2805 u86 86),(R Z7287 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1165 87) 88),(R (R Z5528 u48 48) u112 112),(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,⟨(R Z2131 u106 106),Z6870,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3154 127),(R (R Z7646 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R (R Z5775 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2358,(R (R (R Z6996 u34 34) u70 70) u98 98),Z2358,Z2358⟩,Z3321⟩,⟨⟨Z589,Z5127,Z589,Z589⟩,⟨Z1516,Z6188,Z1516,Z1516⟩,⟨(R u113 Z2635 113),(R (R Z7178 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3602⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5281 u48 48) u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1900,(R (R (R Z6721 u34 34) u70 70) u98 98),Z1900,Z1900⟩,⟨(R u40 Z2871 40),(R Z7351 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3832⟩⟩,⟨⟨⟨Z141,(R Z4790 u86 86),Z141,Z141⟩,⟨Z1268,(R (R Z5581 u48 48) u112 112),Z1268,Z1268⟩,⟨Z2211,(R Z6902 u70 70),Z2211,Z2211⟩,⟨Z3201,(R (R (R (R Z7694 u34 34) u94 94) u98 98) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z440 65),(R Z4990 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1393 u95 95),(R Z5817 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2401,Z7038,Z2401,Z2401⟩,Z3378⟩,⟨⟨Z671,(R Z5158 u106 106),Z671,Z671⟩,⟨(R u88 Z1649 88),(R (R Z6411 u34 34) u98 98),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2731 113),(R Z7224 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3663⟩,⟨⟨(R Z914 u84 84),(R (R Z5333 u86 86) u106 106),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 Z1927 40),Z6751,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2955 113),(R Z7423 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4406 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z995 u24 24),(R (R Z5366 u86 86) u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2024 u104 104),(R Z6782 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7481,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u1 Z199 1),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1301,Z5671,Z1301,Z1301⟩,⟨Z2257,(R Z6934 u70 70),Z2257,Z2257⟩,⟨(R u63 Z3239 63),(R (R Z7740 u34 34) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1453,Z5964,Z1453,Z1453⟩,⟨(R u113 Z2532 113),(R (R Z7097 u34 34) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3491⟩,⟨⟨(R u15 Z731 15),(R Z5225 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,(R (R Z6535 u34 34) u98 98),Z1812,Z1812⟩,⟨Z2781,(R (R Z7249 u34 34) u98 98),Z2781,Z2781⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4678 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,(R (R Z5402 u86 86) u106 106),Z1093,Z1093⟩,⟨(R u40 Z2053 40),(R (R Z6836 u94 94) u116 116),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u124 (R Z3118 u116 116) 124),(R (R Z7595 u34 34) u98 98),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨Z269,(R (R Z4925 u76 76) u84 84),Z269,Z269⟩,⟨Z1329,(R (R Z5743 u48 48) u112 112),Z1329,Z1329⟩,⟨Z2340,(R Z6980 u70 70),Z2340,Z2340⟩,⟨(R u63 Z3268 63),(R (R Z7765 u34 34) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z567,(R (R Z5081 u86 86) u106 106),Z567,Z567⟩,⟨Z1504,(R (R Z6091 u70 70) u116 116),Z1504,Z1504⟩,⟨(R u113 Z2574 113),(R (R Z7132 u34 34) u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3553⟩,⟨⟨(R u15 Z759 15),(R Z5258 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1853,(R (R Z6568 u34 34) u98 98),Z1853,Z1853⟩,⟨(R u63 Z2814 63),Z7295,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u87 Z1218 87) 88),Z5536,(R u88 (R u87 Z1218 87) 88),(R u88 (R u87 Z1218 87) 88)⟩,⟨Z2137,(R Z6878 u116 116),Z2137,Z2137⟩,⟨(R u127 Z3165 127),(R (R Z7650 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4968 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1371,(R (R Z5785 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2368,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2368,Z2368⟩,Z3326⟩,⟨⟨(R u15 Z622 15),Z5135,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1520,Z6212,Z1520,Z1520⟩,⟨(R Z2668 u60 60),(R Z7185 u116 116),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1907,(R Z6729 u70 70),Z1907,Z1907⟩,⟨(R u88 Z2900 88),(R (R Z7357 u34 34) u98 98),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3847⟩⟩,⟨⟨⟨Z160,(R (R Z4822 u48 48) u112 112),Z160,Z160⟩,⟨Z1285,(R Z5601 u106 106),Z1285,Z1285⟩,⟨Z2218,(R Z6908 u70 70),Z2218,Z2218⟩,⟨Z3209,(R (R Z7702 u94 94) u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z449 65),(R Z5002 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,(R (R Z5832 u48 48) u112 112),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7043 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3413⟩,⟨⟨Z691,(R Z5175 u106 106),Z691,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6439 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z7228 u34 34) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3677⟩,⟨⟨Z941,(R Z5339 u86 86),Z941,Z941⟩,⟨(R u40 Z1938 40),Z6759,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2965,Z7432,Z2965,Z2965⟩,(R (R Z4034 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4498 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1046 u23 23),(R (R Z5375 u86 86) u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u40 Z2031 40),(R (R Z6808 u34 34) u98 98),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z3056 127),(R (R Z7568 u34 34) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z218,(R (R Z4898 u48 48) u112 112),Z218,Z218⟩,⟨Z1305,(R (R Z5698 u48 48) u112 112),Z1305,Z1305⟩,⟨Z2295,(R Z6942 u70 70),Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R (R Z7746 u34 34) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5057 u84 84) u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1490,(R (R Z5992 u34 34) u98 98),Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R Z7107 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3498⟩,⟨⟨(R u79 Z742 79),(R Z5234 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R (R Z6547 u34 34) u98 98),Z1817,Z1817⟩,⟨Z2791,(R (R (R Z7254 u34 34) u98 98) u116 116),Z2791,Z2791⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4710 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1098 u24 24),(R (R (R Z5414 u48 48) u86 86) u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2083,(R (R Z6840 u34 34) u98 98),Z2083,Z2083⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z7634 u94 94),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨Z273,(R (R (R Z4930 u76 76) u84 84) u106 106),Z273,Z273⟩,⟨(R Z1336 u94 94),Z5758,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2344,(R (R Z6987 u70 70) u94 94),Z2344,Z2344⟩,⟨(R u127 Z3294 127),(R Z7852 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z579,Z5103,Z579,Z579⟩,⟨Z1508,Z6124,Z1508,Z1508⟩,⟨(R u49 Z2595 49),(R (R Z7136 u34 34) u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3561⟩,⟨⟨(R u15 Z764 15),(R Z5263 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z6655,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z7332 u94 94),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4768 u84 84) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,(R Z5552 u106 106),Z1236,Z1236⟩,⟨Z2143,(R Z6886 u70 70),Z2143,Z2143⟩,⟨Z3183,(R Z7679 u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u88 Z396 88),(R Z4973 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1381,(R Z5796 u106 106),Z1381,Z1381⟩,⟨Z2383,(R (R Z7013 u70 70) u116 116),Z2383,Z2383⟩,Z3352⟩,⟨⟨(R u79 Z647 79),(R Z5141 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6255 u34 34) u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2673 u60 60),(R Z7191 u94 94),(R Z2673 u60 60),(R Z2673 u60 60)⟩,Z3620⟩,⟨⟨Z877,(R (R (R Z5303 u48 48) u84 84) u112 112),Z877,Z877⟩,⟨Z1917,(R Z6737 u94 94),Z1917,Z1917⟩,⟨(R u49 Z2921 49),(R (R Z7361 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩⟩,⟨⟨⟨Z166,(R Z4842 u106 106),Z166,Z166⟩,⟨Z1289,(R (R Z5628 u48 48) u112 112),Z1289,Z1289⟩,⟨Z2229,(R Z6913 u70 70),Z2229,Z2229⟩,⟨Z3217,(R Z7725 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z459,(R Z5011 u76 76),Z459,Z459⟩,⟨Z1405,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1405,Z1405⟩,⟨(R u49 Z2510 49),Z7052,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3434⟩,⟨⟨Z697,(R (R Z5187 u48 48) u112 112),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6455 u34 34) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R Z7235 u116 116),Z2750,Z2750⟩,Z3692⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5348 u48 48) u86 86) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1958,Z6763,Z1958,Z1958⟩,⟨(R Z2988 u60 60),(R (R Z7441 u94 94) u116 116),(R Z2988 u60 60),(R Z2988 u60 60)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4574 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1065 87),(R Z5384 u86 86),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u40 Z2037 40),(R (R Z6819 u34 34) u98 98),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3063 127),(R Z7582 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4910 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1314,(R (R Z5713 u48 48) u112 112),Z1314,Z1314⟩,⟨Z2319,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R (R Z7757 u34 34) u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5063 u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6056 u70 70),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2541,(R (R (R Z7118 u34 34) u94 94) u98 98),Z2541,Z2541⟩,Z3510⟩,⟨⟨(R u79 Z747 79),(R (R Z5240 u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1825 40),(R (R Z6555 u34 34) u98 98),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2801 u86 86),(R Z7262 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4733 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1158 87) 88),Z5515,(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨Z2108,(R (R (R Z6845 u34 34) u98 98) u116 116),Z2108,Z2108⟩,⟨(R u63 Z3140 63),(R Z7641 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4939 u76 76) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1340 u94 94),(R Z5768 u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2353,(R (R Z6991 u70 70) u94 94),Z2353,Z2353⟩,Z3317⟩,⟨⟨Z585,(R (R Z5111 u48 48) u112 112),Z585,Z585⟩,⟨Z1512,Z6151,Z1512,Z1512⟩,⟨(R u49 Z2610 49),Z7173,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3582⟩,⟨⟨(R u79 Z792 79),(R Z5272 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1893,(R Z6715 u70 70),Z1893,Z1893⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7341,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1262,(R Z5569 u106 106),Z1262,Z1262⟩,⟨Z2152,(R (R (R Z6891 u34 34) u70 70) u98 98),Z2152,Z2152⟩,⟨Z3195,(R (R (R Z7689 u34 34) u94 94) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z415 1),(R Z4981 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1388 u95 95),(R (R Z5807 u48 48) u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z7034 u70 70) u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3372⟩,⟨⟨(R u79 Z658 79),(R Z5150 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),(R (R Z6312 u34 34) u98 98),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),Z7215,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩,⟨⟨Z910,(R Z5328 u86 86),Z910,Z910⟩,⟨Z1922,(R Z6745 u116 116),Z1922,Z1922⟩,⟨(R u113 Z2946 113),(R Z7396 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4861 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1293,(R (R Z5647 u48 48) u112 112),Z1293,Z1293⟩,⟨Z2237,(R Z6920 u70 70),Z2237,Z2237⟩,⟨(R Z3226 u94 94),(R (R Z7730 u94 94) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z478,(R Z5018 u76 76),Z478,Z478⟩,⟨(R Z1420 u60 60),(R (R Z5853 u48 48) u112 112),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u49 Z2524 49),(R Z7065 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3455⟩,⟨⟨(R Z719 u70 70),(R (R Z5196 u84 84) u86 86),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1788,(R (R (R Z6495 u34 34) u94 94) u98 98),Z1788,Z1788⟩,⟨Z2769,(R Z7239 u94 94),Z2769,Z2769⟩,Z3699⟩,⟨⟨Z978,(R Z5353 u86 86),Z978,Z978⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),(R Z6768 u94 94),(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨(R u124 Z2992 124),(R (R Z7445 u34 34) u98 98),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R (R (R Z4238 u48 48) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z986,(R Z5362 u86 86),Z986,Z986⟩,⟨Z2016,Z6777,Z2016,Z2016⟩,⟨(R Z3016 u106 106),(R (R Z7451 u34 34) u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4872 u48 48) u112 112),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1298,(R (R Z5659 u48 48) u112 112),Z1298,Z1298⟩,⟨Z2244,(R (R Z6929 u70 70) u116 116),Z2244,Z2244⟩,⟨(R u63 Z3233 63),(R (R Z7737 u34 34) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z485,(R (R (R Z5032 u48 48) u76 76) u112 112),Z485,Z485⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5870 u48 48) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2529 113),Z7080,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3465⟩,⟨⟨(R u15 Z726 15),(R (R Z5205 u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1799,(R Z6527 u94 94),Z1799,Z1799⟩,⟨Z2777,(R Z7246 u94 94),Z2777,Z2777⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1084,(R (R Z5397 u86 86) u106 106),Z1084,Z1084⟩,⟨(R u40 Z2049 40),(R Z6830 u94 94),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u124 Z3110 124),(R (R Z7589 u34 34) u98 98),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z263,(R Z4920 u76 76),Z263,Z263⟩,⟨Z1323,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1323,Z1323⟩,⟨Z2330,(R Z6974 u70 70),Z2330,Z2330⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7762 u34 34) u98 98),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5077 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R Z6080 u70 70),Z1501,Z1501⟩,⟨(R u49 Z2548 49),(R (R Z7128 u34 34) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3524⟩,⟨⟨(R u79 Z755 79),(R (R Z5251 u84 84) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1836 40),(R (R Z6563 u34 34) u98 98),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2806,(R Z7290 u116 116),Z2806,Z2806⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),(R Z4750 u76 76),(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5532,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R Z2133 u106 106),Z6874,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z7647 u34 34) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1366,(R (R Z5779 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2365,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2365,Z2365⟩,Z3323⟩,⟨⟨Z590,Z5128,Z590,Z590⟩,⟨Z1517,(R Z6192 u94 94),Z1517,Z1517⟩,⟨(R u113 Z2636 113),Z7179,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5282 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1901,(R Z6726 u70 70),Z1901,Z1901⟩,⟨(R u40 Z2873 40),(R Z7352 u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3842⟩⟩,⟨⟨⟨Z146,(R (R Z4792 u86 86) u106 106),Z146,Z146⟩,⟨Z1274,(R (R Z5583 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2212,(R Z6905 u70 70),Z2212,Z2212⟩,⟨Z3202,(R (R (R Z7695 u34 34) u94 94) u98 98),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z441 65),(R Z4992 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7040,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3380⟩,⟨⟨Z688,(R (R Z5161 u48 48) u112 112),Z688,Z688⟩,⟨(R u88 Z1650 88),(R (R Z6412 u34 34) u98 98),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2732 113),Z7225,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3665⟩,⟨⟨(R Z915 u86 86),(R Z5334 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u40 Z1928 40),Z6752,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2956 113),(R (R Z7424 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4408 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z996 u24 24),(R (R (R Z5369 u48 48) u86 86) u112 112),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2027 u104 104),(R (R Z6783 u34 34) u98 98),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7486 u116 116),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4888 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1302,(R (R Z5683 u48 48) u112 112),Z1302,Z1302⟩,⟨(R (R Z2263 u48 48) u60 60),(R (R Z6935 u70 70) u94 94),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R u63 Z3241 63),(R (R Z7743 u34 34) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5047 u48 48) u76 76) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1454,Z5968,Z1454,Z1454⟩,⟨(R u113 Z2533 113),Z7102,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3493⟩,⟨⟨(R u15 Z734 15),(R Z5226 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1813,(R (R Z6536 u34 34) u98 98),Z1813,Z1813⟩,⟨Z2782,(R (R Z7251 u34 34) u98 98),Z2782,Z2782⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4680 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1094,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1094,Z1094⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6837 u94 94),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u124 (R Z3119 u116 116) 124),(R (R Z7596 u34 34) u98 98),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨Z270,(R (R Z4926 u76 76) u84 84),Z270,Z270⟩,⟨Z1330,(R (R Z5747 u48 48) u112 112),Z1330,Z1330⟩,⟨Z2341,(R (R (R (R Z6982 u34 34) u70 70) u94 94) u98 98),Z2341,Z2341⟩,⟨(R u63 Z3273 63),(R (R (R Z7766 u34 34) u98 98) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z574,(R (R (R Z5084 u48 48) u86 86) u112 112),Z574,Z574⟩,⟨Z1505,(R Z6100 u70 70),Z1505,Z1505⟩,⟨(R u113 Z2576 113),(R (R Z7133 u34 34) u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3557⟩,⟨⟨(R u15 Z760 15),(R Z5259 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z6584,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u127 Z2834 127),(R Z7304 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4760,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1228 88),(R (R Z5538 u48 48) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2139,(R Z6881 u116 116),Z2139,Z2139⟩,⟨(R u127 Z3166 127),(R (R Z7651 u34 34) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4969 u76 76),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1375,Z5787,Z1375,Z1375⟩,⟨(R Z2369 u48 48),(R (R Z7006 u70 70) u116 116),(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3327⟩,⟨⟨(R u15 Z634 15),Z5137,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1522,Z6216,Z1522,Z1522⟩,⟨Z2670,Z7186,Z2670,Z2670⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5297 u84 84) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z6731,Z1911,Z1911⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7358 u34 34) u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3848⟩⟩,⟨⟨⟨Z161,Z4828,Z161,Z161⟩,⟨Z1286,(R (R Z5604 u48 48) u112 112),Z1286,Z1286⟩,⟨Z2219,(R Z6909 u70 70),Z2219,Z2219⟩,⟨Z3211,(R Z7703 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z450 65),(R Z5003 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,(R (R Z5834 u48 48) u112 112),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7048,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3417⟩,⟨⟨Z694,(R Z5177 u106 106),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6444,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2743 113),Z7229,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3689⟩,⟨⟨(R u87 Z960 87),(R Z5341 u86 86),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u40 Z1939 40),Z6760,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2984,(R (R (R Z7434 u34 34) u94 94) u98 98),Z2984,Z2984⟩,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4528 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1048,Z1048⟩,⟨(R u40 Z2033 40),Z6813,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3057 127),Z7573,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4900 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1306,(R (R Z5702 u48 48) u112 112),Z1306,Z1306⟩,⟨Z2300,(R (R Z6943 u70 70) u116 116),Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R (R Z7754 u34 34) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z512,(R Z5059 u84 84),Z512,Z512⟩,⟨Z1491,Z6012,Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R (R Z7108 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3500⟩,⟨⟨(R u79 Z743 79),(R Z5236 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,(R (R Z6548 u34 34) u98 98),Z1818,Z1818⟩,⟨Z2793,(R (R Z7255 u34 34) u98 98),Z2793,Z2793⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4712 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1100 u24 24),(R Z5416 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2084,(R (R Z6842 u34 34) u98 98),Z2084,Z2084⟩,⟨Z3124,(R Z7635 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1337 u94 94),Z5760,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2345,(R (R Z6988 u70 70) u94 94),Z2345,Z2345⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z580,Z5104,Z580,Z580⟩,⟨Z1509,(R Z6128 u94 94),Z1509,Z1509⟩,⟨(R u49 Z2596 49),Z7158,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3566⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z6663 u116 116),Z1871,Z1871⟩,⟨(R u127 Z2846 127),(R (R Z7333 u34 34) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4772 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1238,(R (R Z5555 u48 48) u112 112),Z1238,Z1238⟩,⟨Z2146,(R Z6888 u70 70),Z2146,Z2146⟩,⟨Z3188,(R Z7685 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R (R Z4975 u48 48) u76 76) u112 112),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1382,(R Z5797 u106 106),Z1382,Z1382⟩,⟨Z2384,(R (R Z7028 u70 70) u116 116),Z2384,Z2384⟩,Z3355⟩,⟨⟨(R u79 Z648 79),(R (R Z5144 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6256 u34 34) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,(R (R Z7192 u34 34) u98 98),Z2700,Z2700⟩,Z3642⟩,⟨⟨Z887,(R (R (R Z5307 u48 48) u84 84) u112 112),Z887,Z887⟩,⟨Z1918,(R (R Z6738 u34 34) u98 98),Z1918,Z1918⟩,⟨(R u49 Z2932 49),(R Z7389 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3868⟩⟩,⟨⟨⟨Z167,Z4849,Z167,Z167⟩,⟨Z1290,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1290,Z1290⟩,⟨Z2230,(R (R Z6914 u70 70) u116 116),Z2230,Z2230⟩,⟨Z3220,(R Z7726 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z471,(R (R Z5014 u76 76) u106 106),Z471,Z471⟩,⟨Z1406,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1406,Z1406⟩,⟨(R u49 Z2511 49),Z7055,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3437⟩,⟨⟨Z704,(R (R Z5189 u48 48) u112 112),Z704,Z704⟩,⟨Z1765,(R (R Z6456 u34 34) u98 98),Z1765,Z1765⟩,⟨Z2753,Z7236,Z2753,Z2753⟩,Z3694⟩,⟨⟨Z972,(R Z5349 u86 86),Z972,Z972⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z6764,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R Z2989 u60 60),(R Z7442 u94 94),(R Z2989 u60 60),(R Z2989 u60 60)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4576 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5386 u48 48) u86 86) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2040 40),Z6824,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u124 Z3100 124),(R Z7583 u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4911 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1316,Z5716,Z1316,Z1316⟩,⟨Z2326,(R Z6969 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3255 127),(R (R Z7758 u34 34) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z6060 u70 70) u94 94),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2542 49),(R Z7123 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3514⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1826,(R (R Z6556 u34 34) u98 98),Z1826,Z1826⟩,⟨(R Z2802 u86 86),Z7263,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4735 u76 76) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R (R Z5517 u48 48) u112 112),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨Z2109,(R (R Z6846 u34 34) u98 98),Z2109,Z2109⟩,⟨(R u127 Z3151 127),(R Z7642 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z4941 u76 76) u86 86),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1341,(R Z5769 u106 106),Z1341,Z1341⟩,⟨Z2354,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2354,Z2354⟩,Z3318⟩,⟨⟨Z586,Z5112,Z586,Z586⟩,⟨Z1513,(R Z6159 u116 116),Z1513,Z1513⟩,⟨(R u113 Z2632 113),Z7175,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3589⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5273 u48 48) u84 84) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1894,(R Z6716 u70 70),Z1894,Z1894⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R (R Z7343 u34 34) u94 94) u98 98),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4783 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1264,(R Z5571 u106 106),Z1264,Z1264⟩,⟨Z2155,(R Z6896 u70 70),Z2155,Z2155⟩,⟨Z3196,(R (R (R Z7691 u34 34) u94 94) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z426 1),(R Z4982 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1389 u95 95),(R (R Z5811 u48 48) u112 112),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7035 u70 70) u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3373⟩,⟨⟨(R u79 Z659 79),(R (R Z5153 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1629,Z6344,Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z7216 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5329 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1923,Z6746,Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R Z7412 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3878⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4864 u48 48) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1294,(R (R Z5649 u48 48) u112 112),Z1294,Z1294⟩,⟨Z2238,(R (R Z6921 u70 70) u94 94),Z2238,Z2238⟩,⟨(R Z3227 u94 94),(R (R Z7731 u94 94) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z480,(R Z5020 u76 76),Z480,Z480⟩,⟨Z1421,(R (R Z5857 u48 48) u112 112),Z1421,Z1421⟩,⟨(R u113 Z2525 113),Z7070,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456⟩,⟨⟨(R Z720 u94 94),(R (R Z5197 u84 84) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1789,(R (R (R Z6496 u34 34) u94 94) u98 98),Z1789,Z1789⟩,⟨Z2773,(R Z7240 u94 94),Z2773,Z2773⟩,Z3701⟩,⟨⟨Z979,(R Z5354 u86 86),Z979,Z979⟩,⟨Z1977,(R (R Z6769 u34 34) u98 98),Z1977,Z1977⟩,⟨(R u124 Z2995 124),(R (R Z7447 u34 34) u98 98),(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R (R (R Z4240 u48 48) u84 84) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28394 ok28394)
