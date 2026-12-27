import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s31003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 3959808043) (lf 810727106085814288) (lf 3959808043) (lf 3959808043)) (node (lf 1062962225558880396) (lf 900825486912454720) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211023) (lf 134154915053656) (lf 7584211023) (lf 7584211023))) (node (node (lf 13490004103) (lf 105564055535640) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412501) (lf 918836583665713176) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104419557713690646) (lf 1008919572671791182) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16443539636) (lf 8117540277710028996676) (lf 16443539636) (lf 16443539636))) (node (node (lf 3422724115) (lf 1080963977066709046) (lf 3422724115) (lf 3422724115)) (node (lf 8389140541) (lf 8264961095818015064110) (lf 8389140541) (lf 8389140541)) (node (lf 53332555817037) (lf 7748299120674179547148) (lf 53332555817037) (lf 53332555817037)) (lf 17248821441)) (node (node (lf 12684894357) (lf 113260637421646) (lf 12684894357) (lf 12684894357)) (node (lf 57729259970569) (lf 8855364995867386429492) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 9002956945263654748180) (lf 7449944167) (lf 7449944167)) (lf 3350935))) (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 1351139265865924620) (lf 1008885487811330064) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1071970524325265550) (lf 8265123235300205346880) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1657386792662171752) (lf 8117414162626811232298) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13624369291) (lf 819750800632234030) (lf 13624369291) (lf 13624369291)) (node (lf 3691405351) (lf 105561438289944) (lf 3691405351) (lf 3691405351)) (node (lf 48934106603593) (lf 131949449314388) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121131097) (lf 120959835799626) (lf 8121131097) (lf 8121131097))) (node (node (lf 46732801155093) (lf 1080971125435793466) (lf 46732801155093) (lf 46732801155093)) (node (lf 680003) (lf 900815591307804718) (lf 680003) (lf 680003)) (node (lf 1585337444088905816) (lf 9002812825677532119052) (lf 1585337444088905816) (lf 1585337444088905816)) (lf 3178765)) (node (node (lf 270359) (lf 1008926176385433690) (lf 270359) (lf 270359)) (node (lf 1044953874296258696) (lf 1008905280899776564) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66528037642313) (lf 118758665027626) (lf 66528037642313) (lf 66528037642313)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 1433745) (lf 900815587817930776) (lf 1433745) (lf 1433745)) (node (lf 1089990970752647314) (lf 927851482454802504) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 111830139851395719213236274) (lf 7748515319844572790844) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 8120705079) (lf 112158508154904) (lf 8120705079) (lf 8120705079)) (node (lf 53332287234073) (lf 81372987424776) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727329366077) (lf 134154915053656) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 1008913531800387648) (lf 14429642899) (lf 14429642899)) (node (lf 1026932878649893058) (lf 8264961099116549947444) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942183) (lf 127552744914956) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 4362346513) (lf 13087244408) (lf 4362346513) (lf 4362346513)) (node (lf 120410416439435) (lf 900819989085880374) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 120958896275516) (lf 16040960235) (lf 16040960235)) (lf 3162451))) (node (node (node (lf 13355835527) (lf 927831143100301328) (lf 13355835527) (lf 13355835527)) (node (lf 100617462112403) (lf 1008905279020367896) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972254741) (lf 963882476215369804) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 9003002003250161090620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600842263877932630150) (lf 98964368424995) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916399583387) (lf 1080987063388209176) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388745191374874) (lf 8707628889501600137224) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056439) (lf 9003074076237361938520) (lf 2056439) (lf 2056439))) (node (node (lf 1269907) (lf 981896882039767116) (lf 1269907) (lf 1269907)) (node (lf 118211393151111) (lf 8855301945472603127860) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 8707628896098669903892) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 10846928735012479320070) (lf 6641611572038928285712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 59928551661581) (lf 900822188377571386) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1654858) (lf 68727060930637) (lf 68727060930637)) (lf 3244381)))) (node (node (node (node (lf 548869) (lf 3342697) (lf 548869) (lf 548869)) (node (lf 837765199679471754) (lf 819734305072136208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 8265060184905422045248) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 134155988795496) (lf 7449731119) (lf 7449731119))) (node (node (lf 900799099506311300) (lf 113262784528408) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524299797) (lf 1080966172666970136) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415303) (lf 113258020143182) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 9003002007648207601732) (lf 8121147479) (lf 8121147479))) (node (node (lf 82814444134824463330082835) (lf 100066497888310) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685107381) (lf 837765193840148526) (lf 12685107381) (lf 12685107381)) (node (lf 68725718605901) (lf 97865930522636) (lf 68725718605901) (lf 68725718605901)) (lf 3195139)) (node (node (lf 14832607393) (lf 123158389325908) (lf 14832607393) (lf 14832607393)) (node (lf 110514274869385) (lf 981883680853753908) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 9003056024455457079316) (lf 6912794663) (lf 6912794663)) (lf 3473729))) (node (node (node (lf 1204363) (lf 3309941) (lf 1204363) (lf 1204363)) (node (lf 1360147563759878158) (lf 963849493148254224) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 63228026200147) (lf 1080969471739166784) (lf 63228026200147) (lf 63228026200147)) (node (lf 132507192107241) (lf 8707809052178392956970) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1140957195) (lf 864786796906020910) (lf 1140957195) (lf 1140957195)) (node (lf 135801968418983) (lf 963880277192015896) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769431) (lf 1008923972329013334) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 9002983996548232970314) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840614172431630340) (lf 107214866972730) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1728707) (lf 1080959575597416494) (lf 1728707) (lf 1728707)) (node (lf 1585337444088872992) (lf 107761535320076) (lf 1585337444088872992) (lf 1585337444088872992)) (lf 3375377)) (node (node (lf 188431) (lf 119857707188314) (lf 188431) (lf 188431)) (node (lf 58829174317131) (lf 7084387493895012302902) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605860044872) (lf 103366038880306) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 16174669969) (lf 981880382318559256) (lf 16174669969) (lf 16174669969)) (node (lf 64327403610195) (lf 109959216529480) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 8117477222917199183932) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 95665565057059) (lf 5301739535) (lf 5301739535)) (node (lf 8120606745) (lf 117653516222488) (lf 8120606745) (lf 8120606745)) (node (lf 123709622509769) (lf 107761266884616) (lf 123709622509769) (lf 123709622509769)) (node (lf 114852675792889672658419772) (lf 129757942218856) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 963870385950048390) (lf 107215269593152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026932878448541828) (lf 837768492375031860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 9002983962463372509196) (lf 1925349) (lf 1925349)) (lf 3473695)) (node (node (lf 1581217) (lf 837748699420622864) (lf 1581217) (lf 1581217)) (node (lf 8634004080183119200394) (lf 1008906378532257846) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 111063828348996) (lf 16040943819) (lf 16040943819)) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 981891930814890000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 837769590141796376) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 112158239785036) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 111063828348996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035172900632860393480) (lf 878304194132918326) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 846779546229620890) (lf 131949717749784) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733439131) (lf 108860778528776) (lf 121510733439131) (lf 121510733439131)) (lf 8658067577)) (node (node (lf 12550627475) (lf 112161125793868) (lf 12550627475) (lf 12550627475)) (node (lf 8486430125394151096454) (lf 900818887158333492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 7748515297854340235284) (lf 7852597349) (lf 7852597349)) (lf 3522863)) (node (node (lf 11745419399) (lf 783705508053106704) (lf 11745419399) (lf 11745419399)) (node (lf 121509793849541) (lf 102262635135034) (lf 121509793849541) (lf 121509793849541)) (node (lf 110016824881924623630630988) (lf 1769560) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408225)))) (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 8633913991695749628042) (lf 864770301345923088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1504262753983479822) (lf 927847084408291392) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16040943823) (lf 7305757421183091310630) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 119859854393368) (lf 5033517067) (lf 5033517067)) (node (lf 134702859460757) (lf 918839882200645656) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 117656066375764) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 118760544075846) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 918836589504331834) (lf 14161191059) (lf 14161191059)) (node (lf 1441222253865304096) (lf 837765196524503086) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 68725718556749) (lf 1146892) (lf 68725718556749) (lf 68725718556749)) (lf 3318163)) (node (node (lf 14832607373) (lf 13087244372) (lf 14832607373) (lf 14832607373)) (node (lf 128107668906181) (lf 98964368687156) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 118758396592166) (lf 15638257831) (lf 15638257831)) (lf 3178821))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 16040452267) (lf 1008885489422041104) (lf 16040452267) (lf 16040452267)) (node (lf 102157552558725185994768402) (lf 918844280784126024) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952557) (lf 111062620389426) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940491) (lf 927837191689322542) (lf 9731940491) (lf 9731940491)) (node (lf 135252212596902) (lf 109959216431128) (lf 135252212596902) (lf 135252212596902)) (node (lf 66526426882073) (lf 1008926171620704346) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 118761349382226) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147925125) (lf 927848738507571264) (lf 12147925125) (lf 12147925125)) (node (lf 46734412128261) (lf 963865985822670894) (lf 46734412128261) (lf 46734412128261)) (node (lf 140752589652184) (lf 9002893890470824935436) (lf 140752589652184) (lf 140752589652184)) (lf 3522833)) (node (node (lf 1319055) (lf 123158389522528) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 7600923349557583544374) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175145189) (lf 118759201898546) (lf 16175145189) (lf 16175145189)) (lf 3342667))) (node (node (node (lf 2617319431) (lf 107215269134371) (lf 2617319431) (lf 2617319431)) (node (lf 16174817425) (lf 95665833492504) (lf 16174817425) (lf 16174817425)) (node (lf 51132995624981) (lf 981894678251782216) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 127555966140476) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 95668451377198) (lf 9731956871) (lf 9731956871)) (node (lf 1405189058732654616) (lf 8053751832) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 123159866687688) (lf 115457848393736) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056879) (lf 8707836095766389784658) (lf 1056879) (lf 1056879))) (node (node (lf 5972893717) (lf 1008916278633300040) (lf 5972893717) (lf 5972893717)) (node (lf 98531217785703672605851654) (lf 837768495059386420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 1212436) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 1335331) (lf 927820693310210064) (lf 1335331) (lf 1335331)) (node (lf 51132458688581) (lf 1080963974181027894) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 120959433146436) (lf 15772246187) (lf 15772246187)) (lf 3473751))) (node (node (node (lf 40133315338245) (lf 107212048367632) (lf 40133315338245) (lf 40133315338245)) (node (lf 8929043885775664726162) (lf 927841584031383576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 981896877006602316) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434528969722038816768052) (lf 120959433146436) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224996691971768328) (lf 927848737836482614) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1126002723126591642) (lf 7379508373079091216430) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138003407855771) (lf 120955406614536) (lf 138003407855771) (lf 138003407855771)) (lf 8658034801)) (node (node (lf 14698373275) (lf 963883583041880142) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964805) (lf 900818889842688052) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 111060607123476) (lf 7852564549) (lf 7852564549)) (lf 3326259)) (node (node (lf 15503515783) (lf 7379508356586416799760) (lf 15503515783) (lf 15503515783)) (node (lf 121509793849485) (lf 7527172407557188288576) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957302051044) (lf 1998964) (lf 131957302051044) (lf 131957302051044)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 7315365901) (lf 900799098633388048) (lf 7315365901) (lf 7315365901)) (node (lf 130855776895174) (lf 1080969471202066496) (lf 130855776895174) (lf 130855776895174)) (node (lf 16040714415) (lf 134151559610406) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 13087211544) (lf 13624254603) (lf 13624254603)) (node (lf 134152566751380) (lf 981890277923356696) (lf 134152566751380) (lf 134152566751380)) (node (lf 1108004270018969750) (lf 119855089664084) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1112522164304265398) (lf 9002956972751445442630) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161240211) (lf 107214866645050) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 8265006131814288850990) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 129751768203276) (lf 14832853197) (lf 14832853197)) (lf 3211529)) (node (node (lf 990895282853200012) (lf 1080981571400237142) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1044953874296258756) (lf 981883682867068980) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577781927) (lf 107763548586026) (lf 16577781927) (lf 16577781927)) (lf 3293509))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 810743593928343576) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 8855355999663247949896) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 134152364916786) (lf 7852679251) (lf 7852679251))) (node (node (lf 112709673787525) (lf 963865988708352046) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362526773) (lf 981896874993221656) (lf 4362526773) (lf 4362526773)) (node (lf 66526426865737) (lf 123153624793184) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846250171) (lf 134154512400466) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 963877535526600768) (lf 5838675991) (lf 5838675991)) (node (lf 97926681115941660810297348) (lf 1080959576134516782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140752589619360) (lf 8707773006888699510796) (lf 140752589619360) (lf 140752589619360)) (lf 3227925)) (node (node (lf 87971266216078) (lf 131954482544752) (lf 87971266216078) (lf 87971266216078)) (node (lf 113813212455051) (lf 864791192066850870) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925227) (lf 134152364916786) (lf 1925227) (lf 1925227)) (lf 3408207))) (node (node (node (lf 10134560903) (lf 837759150552727568) (lf 10134560903) (lf 10134560903)) (node (lf 92487031319406406334308386) (lf 918833285130780696) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133264076869) (lf 1080973869785677896) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867123) (lf 8560262131081817030716) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 107214463991860) (lf 13892706443) (lf 13892706443)) (node (lf 11585104750433446215706) (lf 117655797940248) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 67626206978123) (lf 129751499767816) (lf 67626206978123) (lf 67626206978123)) (node (lf 1720445434587955310) (lf 9003056058540317540434) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 1269787) (lf 109964250021960) (lf 1269787) (lf 1269787)) (node (lf 113812943986823) (lf 864790090139303988) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 129752305074196) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 1368227) (lf 1008885487810838544) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 864793391090106426) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722712141) (lf 1622086) (lf 62129722712141) (lf 62129722712141)) (lf 3391835))) (node (node (node (lf 9740205143286557491204) (lf 100066497314840) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094074931) (lf 100063611633688) (lf 4094074931) (lf 4094074931)) (node (lf 48934106488855) (lf 1008918475039309900) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416615604) (lf 7969939303522319876164) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10805715085) (lf 963877534855512118) (lf 10805715085) (lf 10805715085)) (node (lf 4094124085) (lf 810743598491795502) (lf 4094124085) (lf 4094124085)) (node (lf 1126020867820175514) (lf 9002956938666584981512) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 8657969217)) (node (node (lf 12684845197) (lf 1008919579315667022) (lf 12684845197) (lf 12684845197)) (node (lf 48933166964745) (lf 918833288083767348) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 129752305074196) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 1908903) (lf 7896017190651223769104) (lf 1908903) (lf 1908903)) (node (lf 130305886822541) (lf 8043681241621995257920) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957302001868) (lf 134154512400466) (lf 131957302001868) (lf 131957302001868)) (lf 3228003))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 90068884532267569981440010) (lf 7084369458605781860368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472097464460) (lf 7600977398250670227520) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584210991) (lf 129757136912476) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731907717) (lf 107215269134360) (lf 9731907717) (lf 9731907717)) (node (lf 4094074901) (lf 102260219002904) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748167) (lf 1080977167783460942) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 8707836088069808390212) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 1080971125167358006) (lf 5570207763) (lf 5570207763)) (node (lf 8389107765) (lf 8855256906177794457646) (lf 8389107765) (lf 8389107765)) (node (lf 68725987057755) (lf 9002677717688710758412) (lf 68725987057755) (lf 68725987057755)) (lf 141303352131776)) (node (node (lf 14832378005) (lf 113262784905294) (lf 14832378005) (lf 14832378005)) (node (lf 57730333745161) (lf 927840487338524724) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 8117540251321749930004) (lf 7986815079) (lf 7986815079)) (lf 3375425))) (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 164933992415244) (lf 1080943082922999824) (lf 164933992415244) (lf 164933992415244)) (node (lf 1728595) (lf 981890280205271104) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723052) (lf 111062083518506) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624500363) (lf 878301994572759086) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258007) (lf 918844280247222296) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426882133) (lf 131949717749844) (lf 66526426882133) (lf 66526426882133)) (node (lf 8658034793) (lf 129755928952906) (lf 8658034793) (lf 8658034793))) (node (node (lf 10182836929063844724740) (lf 102265521111098) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1614019) (lf 918829987132964910) (lf 1614019) (lf 1614019)) (node (lf 1585320401323098144) (lf 103363488743436) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3195149)) (node (node (lf 270351) (lf 1080983770423492698) (lf 270351) (lf 270351)) (node (lf 1044953874296242312) (lf 1080962874669400116) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13282196226605860044900) (lf 120957688315946) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 3506557) (lf 9463472261) (lf 9463472261)) (node (lf 1974447) (lf 918829986595848216) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 963880277192114248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 8117450201319434911804) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973579) (lf 1008913530592428078) (lf 1140973579) (lf 1140973579)) (node (lf 8120623129) (lf 1080977167783411736) (lf 8120623129) (lf 8120623129)) (node (lf 66526963769369) (lf 6272559592575707807752) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329235005) (lf 127558113624156) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 1080969474624847936) (lf 12282159239) (lf 12282159239)) (node (lf 918844288368394372) (lf 8855256909476329340980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942187) (lf 129751768203276) (lf 942187) (lf 942187)) (lf 3473689)) (node (node (lf 6509830161) (lf 783705503086870544) (lf 6509830161) (lf 6509830161)) (node (lf 129206509461643) (lf 918834385179476022) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 127555966140476) (lf 16846266603) (lf 16846266603)) (lf 3227987))) (node (node (node (lf 11208417415) (lf 89619862028304) (lf 11208417415) (lf 11208417415)) (node (lf 133602945179827) (lf 1080962874132037656) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610133) (lf 981896874993287244) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867061) (lf 9003056046445689634876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 98966986260532) (lf 1187857) (lf 1187857)) (node (lf 138001394393259) (lf 123153356161048) (lf 138001394393259) (lf 138001394393259)) (node (lf 12765696388745191309338) (lf 7305793433487435923464) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056431) (lf 9003074078436385194076) (lf 2056431) (lf 2056431))) (node (node (lf 1269899) (lf 1008918479804039244) (lf 1269899) (lf 1269899)) (node (lf 127007486173319) (lf 864790092555223092) (lf 127007486173319) (lf 127007486173319)) (node (lf 8929278100447367282850) (lf 103364025614356) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 10847144907794593103878) (lf 6862972500923845558288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59929625468941) (lf 918836584202731578) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389533805) (lf 120959835799626) (lf 8389533805) (lf 8389533805)) (lf 3277149)))) (node (node (node (node (lf 90119) (lf 3178861) (lf 90119) (lf 90119)) (node (lf 1053944579064422562) (lf 7379562399781945344016) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028197556295) (lf 8855355995265201438784) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 134156257230956) (lf 16175194347) (lf 16175194347))) (node (node (lf 1138699) (lf 13086916632) (lf 1138699) (lf 1138699)) (node (lf 103915996995733) (lf 102262634922008) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 1008923970718318676) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 9003056050843736145988) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 107214598537270) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 8264979110216524578862) (lf 12953559221) (lf 12953559221)) (node (lf 53332555767885) (lf 103363488743436) (lf 53332555767885) (lf 53332555767885)) (lf 3219847)) (node (node (lf 12684796045) (lf 131952334995540) (lf 12684796045) (lf 12684796045)) (node (lf 128107668906183) (lf 1008905279020630068) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040927463) (lf 93469628776486) (lf 16040927463) (lf 16040927463)) (lf 3506497))) (node (node (node (lf 1335435) (lf 3342709) (lf 1335435) (lf 1335435)) (node (lf 1360147563759845390) (lf 8265123208911926280208) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 50033483997203) (lf 1080969472007602240) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194349) (lf 8707836073776157229098) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957189) (lf 878307492130979886) (lf 1140957189) (lf 1140957189)) (node (lf 135801968418967) (lf 981894675969933336) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348761) (lf 1080981566367072342) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 8707854105766852788298) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981059645083369476) (lf 900827140743299136) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1613893) (lf 95665565368366) (lf 1613893) (lf 1613893)) (node (lf 141302345474265) (lf 7748515293456293724172) (lf 141302345474265) (lf 141302345474265)) (lf 3408145)) (node (node (lf 1288047087359016974) (lf 119859854671962) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 58829979639883) (lf 837769594302578742) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860028488) (lf 108863597101106) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3244363))) (node (node (node (lf 13221601413) (lf 3408255) (lf 13221601413) (lf 13221601413)) (node (lf 1581201) (lf 1008901980485435416) (lf 1581201) (lf 1581201)) (node (lf 48933972369429) (lf 109959484964936) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 9002920938456868274236) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 95668451344430) (lf 3154239495) (lf 3154239495)) (node (lf 8120705049) (lf 119852807913496) (lf 8120705049) (lf 8120705049)) (node (lf 123159866687688) (lf 108860778528776) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658288700) (lf 134155988795496) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1677910025) (lf 105564056027200) (lf 1677910025) (lf 1677910025)) (node (lf 1630279) (lf 8264979113515059462196) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 8707854071681992327180) (lf 1990885) (lf 1990885)) (lf 3490079)) (node (node (lf 1843361) (lf 864770297587499024) (lf 1843361) (lf 1843361)) (node (lf 8634058123378647646346) (lf 1080963973643927606) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 1605700) (lf 16040943787) (lf 16040943787)) (lf 3359063))) (node (node (node (lf 1122313) (lf 1008895936393117712) (lf 1122313) (lf 1122313)) (node (lf 133602945163411) (lf 864791188308672536) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 112158508220492) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 8117477227315245695044) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224988445433233416) (lf 864791194952532022) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1126003273486450858) (lf 8322482200) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138003542139083) (lf 9002902895471056437256) (lf 138003542139083) (lf 138003542139083)) (lf 8658067569)) (node (node (lf 14698111123) (lf 112163273277516) (lf 14698111123) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 8043681235024925491252) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 7969876226739257507860) (lf 7047258181) (lf 7047258181)) (lf 3162419)) (node (node (lf 15503581351) (lf 6715425569931664982032) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871749) (lf 981886981401952314) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1802332) (lf 132507057873101) (lf 132507057873101)) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 4093992973) (lf 7527172381168909221904) (lf 4093992973) (lf 4093992973)) (node (lf 1504262753983447054) (lf 963875879145603136) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16040943791) (lf 107763280150566) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 123158389325848) (lf 9597722763) (lf 9597722763)) (node (lf 103366241173652) (lf 927847081589604376) (lf 103366241173652) (lf 103366241173652)) (node (lf 1108004270019068102) (lf 1008926169741606996) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16577781975) (lf 127556637229126) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 918841538850160698) (lf 12013723795) (lf 12013723795)) (node (lf 12953559201) (lf 7379562416274619760686) (lf 12953559201) (lf 12953559201)) (node (lf 12839492372788973043788) (lf 115458116829196) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3326211)) (node (node (lf 846764701211852940) (lf 981902379597906006) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 119310502109321) (lf 963869284625989684) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 129753513033766) (lf 16040911047) (lf 16040911047)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745419407) (lf 1008885489690476560) (lf 11745419407) (lf 11745419407)) (node (lf 102158438002440724053245970) (lf 7896125307828606435400) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952553) (lf 115460666966066) (lf 17248952553) (lf 17248952553))) (node (node (lf 112709673787531) (lf 927848737299611694) (lf 112709673787531) (lf 112709673787531)) (node (lf 135252212596886) (lf 109959484866584) (lf 135252212596886) (lf 135252212596886)) (node (lf 53332287332425) (lf 119855089909850) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846315739) (lf 120960372670546) (lf 16846315739) (lf 16846315739))) (node (node (lf 98966046916740) (lf 105564055699520) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926681115943860034904130) (lf 8855446057362144362542) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709823844512) (lf 108861046964236) (lf 123709823844512) (lf 123709823844512)) (lf 3522835)) (node (node (lf 1269911) (lf 123156242071648) (lf 1269911) (lf 1269911)) (node (lf 99740291233317385788735498) (lf 864791189650931766) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638241481) (lf 120958225186866) (lf 15638241481) (lf 15638241481)) (lf 3391821))) (node (node (node (lf 4764803079) (lf 13086916643) (lf 4764803079) (lf 4764803079)) (node (lf 131954281660560) (lf 819754091852234776) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135158341) (lf 8855446071655795523656) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 129754989428796) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 107214061666350) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 8322187288) (lf 1531963) (lf 1531963)) (node (lf 15034163400) (lf 118756383326216) (lf 15034163400) (lf 15034163400)) (node (lf 1007735) (lf 9002984000946279481426) (lf 1007735) (lf 1007735))) (node (node (lf 2214797321) (lf 109959216431139) (lf 2214797321) (lf 2214797321)) (node (lf 98531217821732469624815622) (lf 7379562419573154644020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 115458653700116) (lf 1990887) (lf 1990887)) (lf 3260711)) (node (node (lf 319523) (lf 79170474541072) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 100063880609846) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 127556503011396) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 89619862355984) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061900174174208146) (lf 100061195714584) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761367) (lf 981896877275037772) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 127556503011396) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956877) (lf 100066497560630) (lf 9731956877) (lf 9731956877)) (node (lf 1548349) (lf 810743596075876398) (lf 1548349) (lf 1548349)) (node (lf 1126020867820241098) (lf 127552476479496) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8658034785)) (node (node (lf 10403094669) (lf 981897979403911246) (lf 10403094669) (lf 10403094669)) (node (lf 57729259987013) (lf 918833285667848244) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 115458653700116) (lf 15906709733) (lf 15906709733)) (lf 3178809)) (node (node (lf 127005875364007) (lf 7527082309176361648144) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871693) (lf 7600959383852160712768) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 118761349382226) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 164930771042316) (lf 7600977371862391160848) (lf 164930771042316) (lf 164930771042316)) (node (lf 113813011087502) (lf 105561170018368) (lf 113813011087502) (lf 113813011087502)) (node (lf 8855513644349823500462) (lf 9002956955159259398182) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 10939760664) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574676) (lf 1008911876090232856) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108003719927611542) (lf 1080987063388209236) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528440295513) (lf 9003002008747719229510) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161436819) (lf 1008908582051905594) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 864786794020339758) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 134149814779916) (lf 15101305037) (lf 15101305037)) (lf 3260681)) (node (node (lf 990895282450497676) (lf 117660831383638) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 972888033719779464) (lf 981883683135504436) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15503777959) (lf 108863060230186) (lf 15503777959) (lf 15503777959)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 819750793317302296) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089990970954113218) (lf 918844283200045128) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 9003001997752602951730) (lf 7852679219) (lf 7852679219))) (node (node (lf 13758505101) (lf 963877534318641198) (lf 13758505101) (lf 13758505101)) (node (lf 3691421721) (lf 1008918473160097816) (lf 3691421721) (lf 3691421721)) (node (lf 48933972287513) (lf 131949717815408) (lf 48933972287513) (lf 48933972287513)) (node (lf 16846119099) (lf 120960775323736) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659603) (lf 981890282822516800) (lf 5838659603) (lf 5838659603)) (node (lf 97926681115943859833552900) (lf 95665834098734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 115458116829196) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 2214797329) (lf 131952335093872) (lf 2214797329) (lf 2214797329)) (node (lf 129207314784459) (lf 864791192335286326) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742795) (lf 107764756545596) (lf 7315742795) (lf 7315742795)) (lf 3457359))) (node (node (node (lf 11208302727) (lf 864780748316999696) (lf 11208302727) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 927840484519739416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672078421) (lf 1080973870054113352) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528306159701) (lf 8707836083671761879100) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745222791) (lf 981883685752750132) (lf 11745222791) (lf 11745222791)) (node (lf 103916399648939) (lf 117656066375704) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 134149546344456) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 9003074072938827055186) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 927853686511222860) (lf 3959644179) (lf 3959644179)) (node (lf 127008023060679) (lf 7896071253637961613364) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 134150351650836) (lf 1925315) (lf 1925315)) (lf 3326251)) (node (node (lf 1400995) (lf 1080943082922508304) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 864793391358541882) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194667) (lf 118760544075846) (lf 7584194667) (lf 7584194667)) (lf 3440987))) (node (node (node (lf 9740205143287027277830) (lf 107214597963800) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3557187605) (lf 100063880069144) (lf 3557187605) (lf 3557187605)) (node (lf 12618104419557713788998) (lf 1080976068808933452) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16443654324) (lf 8117513256112264724548) (lf 16443654324) (lf 16443654324))) (node (node (lf 10805715081) (lf 981891933365026870) (lf 10805715081) (lf 10805715081)) (node (lf 68723570860085) (lf 810743598760230958) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126020317460381850) (lf 9003056017858387312648) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 8657838145)) (node (node (lf 14832328845) (lf 1080977171206242382) (lf 14832328845) (lf 14832328845)) (node (lf 57729259986953) (lf 918833288352202804) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 134150351650836) (lf 15906676933) (lf 15906676933)) (lf 3391803)) (node (node (lf 1908873) (lf 8264952072126085890064) (lf 1908873) (lf 1908873)) (node (lf 130306960629901) (lf 8265042170506912530496) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 120960775323736) (lf 1957999) (lf 1957999)) (lf 3260771))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 155653) (lf 155653)) (node (lf 102816082649227) (lf 819734302656217104) (lf 102816082649227) (lf 102816082649227)) (node (lf 8707854107422429315212) (lf 918839882737614912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960527) (lf 134155183489116) (lf 7449960527) (lf 7449960527))) (node (node (lf 13490004101) (lf 112161125400600) (lf 13490004101) (lf 13490004101)) (node (lf 7852236853) (lf 981886979388424216) (lf 7852236853) (lf 7852236853)) (node (lf 135804250415315) (lf 113258019848270) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147507) (lf 9002983993249698086980) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570256915) (lf 100066497855542) (lf 5570256915) (lf 5570256915)) (node (lf 106115557187765) (lf 819750797746552878) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133398294605) (lf 91268860657676) (lf 51133398294605) (lf 51133398294605)) (lf 3162371)) (node (node (lf 12684894349) (lf 117660831105108) (lf 12684894349) (lf 12684894349)) (node (lf 119310502125765) (lf 927840487606960180) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274567) (lf 9002983966861419020308) (lf 7047274567) (lf 7047274567)) (lf 3408193))) (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 79173159387152) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 1008911877701107776) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723048) (lf 120957688315946) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7453250302387237781643) (lf 837765199141748782) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 927851479636181016) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 8322482260) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121032793) (lf 134153975529546) (lf 8121032793) (lf 8121032793))) (node (node (lf 10182981044251920580612) (lf 107214866939962) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1630403) (lf 918829989548884014) (lf 1630403) (lf 1630403)) (node (lf 12987084341976316444704) (lf 9002857861673805905932) (lf 12987084341976316444704) (lf 12987084341976316444704)) (lf 3244301)) (node (node (lf 221207) (lf 119857707155546) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 1080962874937835572) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 127554758180906) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 3539325) (lf 10000343173) (lf 10000343173)) (node (lf 12953444497) (lf 95663149137944) (lf 12953444497) (lf 12953444497)) (node (lf 51133264076883) (lf 1008916274136907848) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332147) (lf 9002893916859104002108) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973575) (lf 1080959579020197934) (lf 1140973575) (lf 1140973575)) (node (lf 4362510361) (lf 113257751363608) (lf 4362510361) (lf 4362510361)) (node (lf 66526426767385) (lf 93467615510536) (lf 66526426767385) (lf 66526426767385)) (node (lf 68726792364093) (lf 129757136912476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 1080971125838446656) (lf 14429642887) (lf 14429642887)) (node (lf 8412634141899923931268) (lf 819754096281436212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 134149814779916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 6510092321) (lf 810727101253746704) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478226456770) (lf 918834387595395126) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726091) (lf 129754989428796) (lf 15906726091) (lf 15906726091)) (lf 3277139))) (node (node (node (lf 13355901063) (lf 107212048072720) (lf 13355901063) (lf 13355901063)) (node (lf 133603213615283) (lf 98964099989528) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045637) (lf 1008918473160163404) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306045013) (lf 108864805060676) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9346855575561) (lf 98964368547892) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816351084699) (lf 123153624596504) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 107761266884616) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 9003074085033454960744) (lf 2023663) (lf 2023663))) (node (node (lf 1532059) (lf 1080976073842098252) (lf 1532059) (lf 1532059)) (node (lf 8486466157489772093634) (lf 864790092823658548) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876069) (lf 9002857866071852417044) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 10847144912192639614982) (lf 783705505637187600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285601153036) (lf 1008908577555513402) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194637) (lf 129755928952906) (lf 7584194637) (lf 7584194637)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 1053937981793255562) (lf 864770298930003984) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028197556239) (lf 918839885153534016) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194343) (lf 8707628905994274553894) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 117658683621400) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460787) (lf 102262903357464) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116164807) (lf 1080981565829988436) (lf 135804116164807) (lf 135804116164807)) (node (lf 113038991888536552793096246) (lf 9003074065242245660740) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10403094675) (lf 864793393975787578) (lf 10403094675) (lf 10403094675)) (node (lf 105565801365684) (lf 8855274920576303972398) (lf 105565801365684) (lf 105565801365684)) (node (lf 68725987057749) (lf 107761535320076) (lf 68725987057749) (lf 68725987057749)) (lf 3285391)) (node (node (lf 14832279693) (lf 131954482479188) (lf 14832279693) (lf 14832279693)) (node (lf 119310502125705) (lf 1080962874132299828) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 103365233573926) (lf 16577798375) (lf 16577798375)) (lf 3522881))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 11745452199) (lf 981863891926204432) (lf 11745452199) (lf 11745452199)) (node (lf 63227623530515) (lf 105561438748736) (lf 63227623530515) (lf 63227623530515)) (node (lf 16175194345) (lf 9003001993354556440618) (lf 16175194345) (lf 16175194345))) (node (node (lf 5167521805) (lf 918829992434565166) (lf 5167521805) (lf 5167521805)) (node (lf 135801968320663) (lf 1008916274136809496) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 117656066654294) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615675) (lf 9003002010946742485066) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981059645284720644) (lf 918841539252813888) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 46734412161093) (lf 95665833803822) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709890961569) (lf 8117450174931155845132) (lf 123709890961569) (lf 123709890961569)) (lf 3457297)) (node (node (lf 1319067) (lf 1080987066810892384) (lf 1319067) (lf 1319067)) (node (lf 50033081278475) (lf 7379562420672666271798) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789404873) (lf 111062620389426) (lf 132506789404873) (lf 132506789404873)) (lf 3260747))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 1974465) (lf 1080959575597105176) (lf 1974465) (lf 1974465)) (node (lf 51132995625029) (lf 8265105225299742343240) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 115461338054716) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 95665565229102) (lf 5301985295) (lf 5301985295)) (node (lf 1405189058732671028) (lf 123151745450008) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 15034163414) (lf 111059801817096) (lf 15034163414) (lf 15034163414)) (node (lf 114852675792889672121417788) (lf 134156257230956) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677893641) (lf 107215269625920) (lf 1677893641) (lf 1677893641)) (node (lf 47834058006599) (lf 8855274923874838855732) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 93468420816916) (lf 1876163) (lf 1876163)) (lf 3522847)) (node (node (lf 15100813457) (lf 900799095143333904) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 100063611879478) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 115461874925636) (lf 16846250187) (lf 16846250187)) (lf 3408215))) (node (node (node (lf 13745036271623) (lf 1080953530431176720) (lf 13745036271623) (lf 13745036271623)) (node (lf 6863008549520194945170) (lf 900819985864507416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400632900) (lf 963882478497087564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676557187077582389300) (lf 8707773037675025088580) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971784716) (lf 878307492667850806) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1126003273486450842) (lf 6715425586424339398702) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138003407855819) (lf 115457848393736) (lf 138003407855819) (lf 138003407855819)) (lf 8658067553)) (node (node (lf 12550627467) (lf 113260637093966) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 8265042163909842763828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852630117) (lf 8117450179329202356244) (lf 7852630117) (lf 7852630117)) (lf 3195187)) (node (node (lf 12282290311) (lf 6862999522521609830416) (lf 12282290311) (lf 12282290311)) (node (lf 112713566560397) (lf 1080966173204283450) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 1900648) (lf 132507057823949) (lf 132507057823949)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315365931) (lf 900799095949033488) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717255) (lf 981890277923520576) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 108862791794726) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 131954482479128) (lf 10403029131) (lf 10403029131)) (node (lf 134153036538034) (lf 105558753935384) (lf 134153036538034) (lf 134153036538034)) (node (lf 972895731106496662) (lf 1080983764853276756) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577781943) (lf 129755660517446) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 927843788759089210) (lf 14161207443) (lf 14161207443)) (node (lf 17248559293) (lf 7527136368864564609070) (lf 17248559293) (lf 17248559293)) (node (lf 123709890977997) (lf 118756651761676) (lf 123709890977997) (lf 123709890977997)) (lf 3350935)) (node (node (lf 990879889287708812) (lf 1008923975214694486) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 128106595131529) (lf 8265123228703135580212) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 97867943788586) (lf 16040911015) (lf 16040911015)) (lf 3227973))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 16040452263) (lf 1080943083460100112) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020455122562727954) (lf 8043699260418551283784) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 120958225186866) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13758472331) (lf 95668451049518) (lf 13758472331) (lf 13758472331)) (node (lf 135252212498582) (lf 112155823800344) (lf 135252212498582) (lf 135252212498582)) (node (lf 66526963769429) (lf 1080987063925211232) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315707) (lf 127557442535506) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 107215269298240) (lf 1237015) (lf 1237015)) (node (lf 97926090784102505085681668) (lf 1008901982096457774) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214430691488) (lf 111060070252556) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3178773)) (node (node (lf 1269903) (lf 123158389555296) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 8265006136212335362102) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175145161) (lf 127555295051826) (lf 16175145161) (lf 16175145161)) (lf 3490125))) (node (node (node (lf 4765048839) (lf 89619861536784) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 864790088797028376) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 1008916275747618888) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 134153036005436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 837768497676632116) (lf 13892722831) (lf 13892722831)) (node (lf 33539064487979) (lf 1008923970718318616) (lf 33539064487979) (lf 33539064487979)) (node (lf 1794139) (lf 120955406614536) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 8707854110164899299410) (lf 1007727) (lf 1007727))) (node (node (lf 5972893705) (lf 109959216431171) (lf 5972893705) (lf 5972893705)) (node (lf 118211393167559) (lf 7527136372163099492404) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 118757188632596) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 352291) (lf 963849490866044944) (lf 352291) (lf 352291)) (node (lf 42336231399437) (lf 7379562422871689527354) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 129755526299716) (lf 1941613) (lf 1941613)) (lf 3277145))) (node (node (node (lf 9739988966106397196292) (lf 107212048400400) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929061901273685835922) (lf 1008906378532012056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106587207) (lf 8855446073854818779212) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187076642734132) (lf 129755526299716) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956873) (lf 107214598209590) (lf 9731956873) (lf 9731956873)) (node (lf 4362575931) (lf 8264952088618760306734) (lf 4362575931) (lf 4362575931)) (node (lf 990912328639266970) (lf 129751499767816) (lf 990912328639266970) (lf 990912328639266970)) (lf 8658034753)) (node (node (lf 12684845205) (lf 981897981551394894) (lf 12684845205) (lf 12684845205)) (node (lf 40136939708425) (lf 8265060178308352278580) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443580645) (lf 118757188632596) (lf 16443580645) (lf 16443580645)) (lf 3309881)) (node (node (lf 8486322024707295297670) (lf 7600869285471334072336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306960629957) (lf 900825484228100160) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957302051020) (lf 127557442535506) (lf 131957302051020) (lf 131957302051020)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 164933992415274) (lf 927820696129224720) (lf 164933992415274) (lf 164933992415274)) (node (lf 130855776895118) (lf 105561438453824) (lf 130855776895118) (lf 130855776895118)) (node (lf 1974385) (lf 9003001991155533185062) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 13087244312) (lf 13624270987) (lf 13624270987)) (node (lf 134153036538004) (lf 1080969471201902616) (lf 134153036538004) (lf 134153036538004)) (node (lf 1777753) (lf 123153356161108) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 9003056051943247773766) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7748434236364146507923) (lf 1008913531397734458) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 864786794288775214) (lf 581699) (lf 581699)) (node (lf 123160135155916) (lf 91268860657676) (lf 123160135155916) (lf 123160135155916)) (lf 3293449)) (node (node (lf 990895282853150860) (lf 117660831416406) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1044945627757707400) (lf 8855446060660679245876) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266164902) (lf 1392682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 1071952929991475342) (lf 837765192095219736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 981902380672499858) (lf 918844283468480584) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 7453367414664683094076) (lf 7986896947) (lf 7986896947))) (node (node (lf 13758472325) (lf 981880387217866798) (lf 13758472325) (lf 13758472325)) (node (lf 8120623157) (lf 1080976068271767576) (lf 8120623157) (lf 8120623157)) (node (lf 66526426865689) (lf 76974940848136) (lf 66526426865689) (lf 66526426865689)) (node (lf 1130536563082215610) (lf 127557845188696) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 5838921751) (lf 981891934036115520) (lf 5838921751) (lf 5838921751)) (node (lf 125907840344261) (lf 7084369478396991160372) (lf 125907840344261) (lf 125907840344261)) (node (lf 942181) (lf 118756651761676) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 4362346521) (lf 131954482577520) (lf 4362346521) (lf 4362346521)) (node (lf 120410282221707) (lf 900819986669961270) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742763) (lf 1540156) (lf 7315742763) (lf 7315742763)) (lf 3490127))) (node (node (node (lf 13355786375) (lf 878307490117713936) (lf 13355786375) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 98961684070424) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076821) (lf 109959485259848) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329415253) (lf 9002983988851651575868) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13892706439) (lf 1008905283517022260) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648923) (lf 1008926169741606936) (lf 103916399648923) (lf 103916399648923)) (node (lf 50033349713947) (lf 7748398197666958622728) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105591) (lf 9003002018643323879512) (lf 2105591) (lf 2105591))) (node (node (lf 6107127827) (lf 112163272949836) (lf 6107127827) (lf 6107127827)) (node (lf 118210990497927) (lf 8043645206227906461748) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 6567806583544469602324) (lf 1925283) (lf 1925283)) (lf 3391789)) (node (node (lf 1466531) (lf 79172890460176) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 8855337977568157040698) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792478797) (lf 129755660517446) (lf 68726792478797) (lf 68726792478797)) (lf 3490139))) (node (node (node (lf 9740205143287027277828) (lf 102265520603160) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7852171315) (lf 864793387331960856) (lf 7852171315) (lf 7852171315)) (node (lf 12617969311018801217558) (lf 112158508515404) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 134706416615604) (lf 8707809066472044118084) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 720655664502898824) (lf 1008906383028650038) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8389107771) (lf 7084369475098456277038) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 81373255860236) (lf 1810525) (lf 1810525)) (lf 17248952545)) (node (node (lf 14832607387) (lf 1080977173353726030) (lf 14832607387) (lf 14832607387)) (node (lf 57730333745221) (lf 927840484922605620) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 7969939277134040809492) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 15570616456) (lf 8855247882485865283600) (lf 15570616456) (lf 15570616456)) (node (lf 1062970472097464516) (lf 8855337980866691924032) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211051) (lf 127557845188696) (lf 7584211051) (lf 7584211051)) (lf 3309923))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 129204361715851) (lf 8264961079325340647440) (lf 129204361715851) (lf 129204361715851)) (node (lf 1062970472097415308) (lf 7896125303430559924288) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927759) (lf 129757942218856) (lf 7449927759) (lf 7449927759))) (node (node (lf 13490069641) (lf 112163272884248) (lf 13490069641) (lf 13490069641)) (node (lf 7852171285) (lf 1008908577555300376) (lf 7852171285) (lf 7852171285)) (node (lf 119311441748119) (lf 1080977168320561230) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147495) (lf 8707854102468317904964) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570453523) (lf 107214598504502) (lf 5570453523) (lf 5570453523)) (node (lf 12953559227) (lf 819750798014988334) (lf 12953559227) (lf 12953559227)) (node (lf 68725718605909) (lf 93467883945996) (lf 68725718605909) (lf 68725718605909)) (lf 3187075)) (node (node (lf 14832377997) (lf 119859854393428) (lf 14832377997) (lf 14832377997)) (node (lf 128106595147973) (lf 963869282075836468) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 9003001981259928535060) (lf 7047274535) (lf 7047274535)) (lf 3440961))) (node (node (node (lf 1597575) (lf 3277173) (lf 1597575) (lf 1597575)) (node (lf 1360147563759878182) (lf 8265105194513416765456) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 47834460741651) (lf 1008911877969543232) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657395039200706664) (lf 129753781469226) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1155085) (lf 878304193596047406) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 109956800512024) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 8855446079352376918102) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943320) (lf 9002956974950468698186) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182981059645284720658) (lf 102265521143866) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 1663171) (lf 1008901980485746734) (lf 1663171) (lf 1663171)) (node (lf 1585337444088905760) (lf 7453367388276404027404) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3326221)) (node (node (lf 221199) (lf 119859854639194) (lf 221199) (lf 221199)) (node (lf 50033081294923) (lf 98964368982068) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004680) (lf 134151828045866) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 16174817455) (lf 963865983540641816) (lf 16174817455) (lf 16174817455)) (node (lf 48933972369477) (lf 1080973869248577608) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 111063291478076) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 1080971124630487086) (lf 3154255887) (lf 3154255887)) (node (lf 8120705077) (lf 113258019799064) (lf 8120705077) (lf 8120705077)) (node (lf 103972048137830297449857048) (lf 103363220307976) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 114852675792889672658419804) (lf 134155183489116) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 105564055994432) (lf 14429905047) (lf 14429905047)) (node (lf 1026930679425286276) (lf 7084387492795500675124) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 9002956940865608237068) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 1319057) (lf 819734300642705424) (lf 1319057) (lf 1319057)) (node (lf 8043708269824413548682) (lf 927841586850152502) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726059) (lf 134153036005436) (lf 15906726059) (lf 15906726059)) (lf 3293523))) (node (node (node (lf 13356032135) (lf 981874338628845584) (lf 13356032135) (lf 13356032135)) (node (lf 102816619585683) (lf 98964368424984) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 1080976068271833164) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305913909) (lf 9002902928456405270596) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 18143082815497) (lf 107214464319540) (lf 18143082815497) (lf 18143082815497)) (node (lf 138001260109995) (lf 131949449314328) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139091) (lf 9002893888271801679880) (lf 138003542139091) (lf 138003542139091)) (lf 140754267586798)) (node (node (lf 1794203) (lf 112163273244748) (lf 1794203) (lf 1794203)) (node (lf 7896134315035445444742) (lf 7600959377255090946100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315726437) (lf 107762072190996) (lf 7315726437) (lf 7315726437)) (lf 3506479)) (node (node (lf 12282355879) (lf 8855220860888101011472) (lf 12282355879) (lf 12282355879)) (node (lf 12249124504285601103884) (lf 1080966172667183162) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8389501005) (lf 1720402) (lf 8389501005) (lf 8389501005)) (lf 3375457)))) (node (node (node (node (lf 286727) (lf 3244397) (lf 286727) (lf 286727)) (node (lf 1053944578863022218) (lf 8265006115321614434320) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1504245711217672206) (lf 918839885421969472) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16175194319) (lf 97867675353126) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 117660831105048) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 900825483422728216) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 117655797940308) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 115462009143366) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 878307492936286266) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 837765196256067630) (lf 1581121) (lf 1581121)) (node (lf 68725987057741) (lf 108861046964236) (lf 68725987057741) (lf 68725987057741)) (lf 3293443)) (node (node (lf 14832607381) (lf 13087211604) (lf 14832607381) (lf 14832607381)) (node (lf 128106595147913) (lf 98964100251700) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1359910) (lf 15638257863) (lf 15638257863)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3277175) (lf 1335443) (lf 1335443)) (node (lf 11745452175) (lf 8855446040869469945872) (lf 11745452175) (lf 11745452175)) (node (lf 63228026183699) (lf 7600977402648716738632) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175177961) (lf 107764085456946) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887797105876965343236) (lf 918841538044854318) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 100617260679318) (lf 1080973869248479256) (lf 100617260679318) (lf 100617260679318)) (node (lf 48934106505241) (lf 1008926171352268890) (lf 48934106505241) (lf 48934106505241)) (node (lf 8255332411) (lf 9003074068540780544074) (lf 8255332411) (lf 8255332411))) (node (node (lf 12147925139) (lf 927847087293972544) (lf 12147925139) (lf 12147925139)) (node (lf 55531042086981) (lf 8265105211006091182126) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345441441) (lf 8707745985290935238668) (lf 141302345441441) (lf 141302345441441)) (lf 3490065)) (node (node (lf 1319063) (lf 1080987068958376032) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 7527136373262611120182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257865) (lf 1458226) (lf 15638257865) (lf 15638257865)) (lf 3293515))) (node (node (node (lf 882786900221427845) (lf 3539327) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1974417) (lf 95665565057048) (lf 1974417) (lf 1974417)) (node (lf 64327672045651) (lf 963880279473832008) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 120958896275516) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 107214061633582) (lf 9731956875) (lf 9731956875)) (node (lf 1405189058061565976) (lf 131948912214040) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 14564376776) (lf 1114120) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792886373586534460) (lf 8117540285406610391122) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 48929945329673) (lf 918844286085726280) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687948871) (lf 837768494790950964) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876131) (lf 107762072190996) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 15101075617) (lf 918813493921251344) (lf 15101075617) (lf 15101075617)) (node (lf 1679437) (lf 1008906380142968886) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 118760409858116) (lf 16846250155) (lf 16846250155)) (lf 3424599))) (node (node (node (lf 13745036271621) (lf 89619862323216) (lf 13745036271621) (lf 13745036271621)) (node (lf 8929061901273753084066) (lf 918834384642424856) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762089264516544363790356) (lf 8265123241897275113548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187077582258228) (lf 118760409858116) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1224996691971784712) (lf 918841538581725238) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1126003273486385306) (lf 7084360467899201519662) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 120410684874907) (lf 118756383326216) (lf 120410684874907) (lf 120410684874907)) (lf 8658067521)) (node (node (lf 14698111115) (lf 113262784577614) (lf 14698111115) (lf 14698111115)) (node (lf 1646665) (lf 8855337974269622157364) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 9002893894868871446548) (lf 7315693637) (lf 7315693637)) (lf 3277107)) (node (node (lf 15503646887) (lf 7084360451406527102992) (lf 15503646887) (lf 15503646887)) (node (lf 130306960629963) (lf 102262903865402) (lf 130306960629963) (lf 130306960629963)) (node (lf 1080994218402152652) (lf 1933420) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3441009) (lf 1106053) (lf 1106053)) (node (lf 7315218445) (lf 900799098364952592) (lf 7315218445) (lf 7315218445)) (node (lf 113813078204559) (lf 1008911876090396736) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 129753513033766) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 10939727896) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319574676) (lf 963875879145439256) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108004270019068054) (lf 119854821228628) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577650871) (lf 134153707094086) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 927848738104918074) (lf 12013756563) (lf 12013756563)) (node (lf 140750441906336) (lf 864786791604420654) (lf 140750441906336) (lf 140750441906336)) (node (lf 15101305051) (lf 127552744914956) (lf 15101305051) (lf 15101305051)) (lf 3178761)) (node (node (lf 990895282853200020) (lf 1008923977362178134) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 128107668906121) (lf 8855419039062914973748) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 103365502009386) (lf 16577781959) (lf 16577781959)) (lf 3260741))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 16040452239) (lf 79173159682064) (lf 16040452239) (lf 16040452239)) (node (lf 133605361377491) (lf 8265060189303468556360) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 129754318340146) (lf 1990771) (lf 1990771))) (node (node (lf 9731940485) (lf 107214061338670) (lf 9731940485) (lf 9731940485)) (node (lf 1107986125593821334) (lf 963882476215304216) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287332377) (lf 1080987064193646688) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846250203) (lf 129756465823826) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 963875884313002048) (lf 3691192343) (lf 3691192343)) (node (lf 97926681079912863791333380) (lf 1008901982364893230) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589652128) (lf 8117477196528920117260) (lf 140752589652128) (lf 140752589652128)) (lf 3195157)) (node (node (lf 1237135) (lf 131952335061104) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 8855301946572114755638) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080992019110461640) (lf 129754318340146) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359055))) (node (node (node (lf 9597689991) (lf 810737552788455440) (lf 9597689991) (lf 9597689991)) (node (lf 63225878437907) (lf 900818886352863256) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158293) (lf 1008916276016054344) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 9002956967253887303740) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 864790095440904244) (lf 11745222795) (lf 11745222795)) (node (lf 11585104750433446281242) (lf 1080981565829988376) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 51133398278219) (lf 127552476479496) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 9003002015344788996178) (lf 974959) (lf 974959))) (node (node (lf 84628054144109948558278664) (lf 109964249989192) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 127007486189767) (lf 7600923348458071916596) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 127553281785876) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 417827) (lf 981863889643962384) (lf 417827) (lf 417827)) (node (lf 59929625469003) (lf 8043645209526441345082) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930667) (lf 134153572876356) (lf 68727060930667) (lf 68727060930667)) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 95668450738200) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1482805) (lf 1080963973643681816) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 1008918474770874444) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443654372) (lf 134153572876356) (lf 16443654372) (lf 16443654372))) (node (node (lf 9731940489) (lf 963870386754863158) (lf 9731940489) (lf 9731940489)) (node (lf 68723839311931) (lf 8855247898978539700270) (lf 68723839311931) (lf 68723839311931)) (node (lf 1126020867820241050) (lf 134149546344456) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8657969249)) (node (node (lf 14832328853) (lf 1008919577168183374) (lf 14832328853) (lf 14832328853)) (node (lf 57730333745223) (lf 8855355988668131672116) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241477) (lf 120956211920916) (lf 15638241477) (lf 15638241477)) (lf 3326265)) (node (node (lf 1368201) (lf 810727103401459728) (lf 1368201) (lf 1368201)) (node (lf 121509793800333) (lf 7896107289032050409536) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307833233612) (lf 129756465823826) (lf 130307833233612) (lf 130307833233612)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 164933992267788) (lf 981863889644453904) (lf 164933992267788) (lf 164933992267788)) (node (lf 130855776862350) (lf 963875881427320896) (lf 130855776862350) (lf 130855776862350)) (node (lf 13577380161132323242088) (lf 97867943788586) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 810743601377476654) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 105561169854488) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 123153624596564) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131113) (lf 115462277578826) (lf 8121131113) (lf 8121131113))) (node (node (lf 1220629) (lf 1080966176089964602) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 900815591039369262) (lf 614467) (lf 614467)) (node (lf 1843297) (lf 93467883945996) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 270363) (lf 1008926174237950042) (lf 270363) (lf 270363)) (node (lf 8560262138234951729288) (lf 1008905280631341108) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 115460130095146) (lf 1908841) (lf 1908841)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 1581231) (lf 864786790262095896) (lf 1581231) (lf 1581231)) (node (lf 1089988771729391762) (lf 927851480038883400) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 107764756545596) (lf 7718199347) (lf 7718199347))) (node (node (lf 918813498284261508) (lf 981891932828155950) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362526745) (lf 112158239719448) (lf 4362526745) (lf 4362526745)) (node (lf 66526963769417) (lf 76974940848136) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329366109) (lf 129756868477016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 1008911880586788928) (lf 12282159251) (lf 12282159251)) (node (lf 112713432342661) (lf 819754093865517108) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 120955675049996) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 6509830169) (lf 10939760760) (lf 6509830169) (lf 6509830169)) (node (lf 129206375243915) (lf 8855337975369133785142) (lf 129206375243915) (lf 129206375243915)) (node (lf 7181262891) (lf 118759872987196) (lf 7181262891) (lf 7181262891)) (lf 3539279))) (node (node (node (lf 11208351879) (lf 918823943845543952) (lf 11208351879) (lf 11208351879)) (node (lf 102816619602099) (lf 981883680853491736) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610181) (lf 927853681478058060) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867109) (lf 8707854098070271393852) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892968591) (lf 1080962877555081268) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393267) (lf 1080983764853276696) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765696388745191374922) (lf 7969759126551875895304) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2105583) (lf 8707908156658962727000) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 963882483530252364) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 8265006135112823734324) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 7969759133148945661972) (lf 1990851) (lf 1990851)) (lf 3457325)) (node (node (lf 1368103) (lf 79173158895632) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 900822188109135930) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 134153707094086) (lf 7584194661) (lf 7584194661)) (lf 3178845))) (node (node (node (lf 9731907719) (lf 107214866432024) (lf 9731907719) (lf 9731907719)) (node (lf 33538661834773) (lf 900822184887795736) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419557713788950) (lf 981897974504915022) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 134706416615604) (lf 9002956971651933814852) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1204243) (lf 1008913531129298998) (lf 1204243) (lf 1204243)) (node (lf 4362575925) (lf 819750795330633774) (lf 4362575925) (lf 4362575925)) (node (lf 53332555817045) (lf 7231790286609372577804) (lf 53332555817045) (lf 53332555817045)) (lf 17248952513)) (node (node (lf 10805747853) (lf 113262784872526) (lf 10805747853) (lf 10805747853)) (node (lf 48933166948361) (lf 8043708256622689763380) (lf 48933166948361) (lf 48933166948361)) (node (lf 1099008067021611204) (lf 8117513229723985657876) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3522875)) (node (node (lf 1400875) (lf 810727105817378832) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 900825486644019264) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211047) (lf 129756868477016) (lf 7584211047) (lf 7584211047)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p31003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c790479f86461e7a3abc5770ead08260ed8208841b076c106420b83b6082a773c3271dcd0d16191834486830c8c1a043cd864e0f321e3c327078d0f1619383c488770ca421d41f583b207d2107c1db041d3bee04d8efa84db0774136427183ba09c2221c329088510f6194843c86d70c941b5427583ba09d2137c1dd04dd09ce0ee82728423076c108436d864a0db21b4c32506d10d96192836486cf0c941b343c9864e0f221e5c3270795110619484409de70c9c7794fc1864a3f0269bc1db1a6d06760ee819c9fa301347864fcf8aea19e27bac10104b63dd409547418fd620cc3a047478e8e06aa7e6c04106713f2e0958f9306713f262838b8e8fa71fc43e94fc78ce20ce43cc88289f8b08bc04d820c9f871cf44144f1f8af63c7a7e0c0670b360db27dfc0db01ae00ca19cc31b06713ef637d85249f773eec224846308be35a27ddcfbb08ae114c6b54fbb9afa11ac73c443f865210fa7dcc4571cf506863798fb7084a1f5c3ec8849107e1f9c3e68f8b034211fa7d5c1c51f553ede0af86b1084a13821a3c047068d3ed625e84b509462b52306c60d0c16158a418c83310613ece116820a9f6335bc742844b1cfd3ebe6c38e8908aa3b5a7d6c31b008204a47c98338887f194c21f4e578d260d6c24c4d659aca395c22a8e44887f046c21f4fab8df614947a083109f530c9c2e885628693012c1a4475b8f021d6a7d3c11108813e962cc85950dcd096e0eb825a9f470ca4088843e9f430ca421f4f9f80f23e76403871d8fca1c72794c6250ec33ca43b04d4b818e08aa69cc165033134de2e880a3041d34be37486630d9534b62b585a69a4f185c3098562989b1bf429c4bb9898a31325a2c4b1095612bc62a4b3d967a2d1469683d31a952d1659e8b4507a234ba5a2c3d7167b34e469b83dd1a4d294e5dc8a531f3a2cf41658b449f3b0afc1618b6294a72ee45328a53058229527cdc3d907aa3a1a7ccc03f1f2f15bc19d47998fca1e6239ec7e50e793e562bc86789f271e6c39fc7810e7d3e462a885530d793e3e2a4854b0d793e36371835508313e2e25a85249f13035420e4f878e02073c18b4f858e0214da7c1c603018e08a27c0c6eb0d56178428486cd0c463dfe41e883f10293df637681c51ef70c041884f798c06178c3114f778dee149a7bac76b0e693dc63808f708ed720dc3b54f738bc6179463c4f71839e14e27b7c0d501f93db67b68e750ae23b327b6c56d0ade39da7b5c11b08853da638c87929ecf00ec7b2c0371a513d8e01d83369ec30c9403080df06d9387e0ea81d71c3d3d7e73783dd1d7509ae0198f0304d60aca7aec16702c60f1a7adc5f9006605840dc4f598f063d5e42487609eab1bdc30084131ea718947a8cf290f6d3d3e2e4861a9e9b02641e44f4b9e9a39d47a58e689e9b3d341ea83d31a853d3675183e11a693d2e1ed83d31a513cce06f8f329e9302641e54cbf99ca33d41f08cbe9e8f3d1c73a83df1a853d1e1ee83e31a513d1669f8ec507c239c27a1c5c50be53d063c587ef8fe21fba79fc04900e200ca79ec6b102be0b5a79dc6b90c161b9a79cc6bb0dcd0676329811b04e1066e0cd81ad033920e62c4805506a51c6641c87189e6f010c07b80be9e6b05cc0bf81b89e631e54407c82d101d1c3638688270ce53cbe34b814705653c9e2b8804108d60cea790c55f0a960d261fb83489e2b115c081812a9e1f1a5c0a384968e77204439d479f80960d12388c3270ba2028c1e4470b8ad21c6438e870b0e22209440386710a82169a3abc32307220d1a3a8c5630c3619143734007800e0014797410d812e08b41064071821a042c0dc400380063c2c78a8f25064600d41a4857b1bdd002624886988007031c03880c901c6030401c8f0b1aa23c3c78a8323006a00240018f31079e0fb46f085bb075e1ea438587510f3e3c9c7908d8f1bb20764033817302fe02d43ab4f338c321072798c035017e062c04b8f2d9b3a08546de4f1b8c3210826d1c2151b450d0e19183429e1f3c546f68f1b0aee0c8c01a8f2d1e1d3bde0ee828f1ded3cbe31d825a8eaf06e408580328e2b1c543ab4f2d8012001c000858903c60d44795c7550f471f943d14f299092204a3d3c8370f4d1e7619183488e0f1c1c3ce4f27800e00042c381e29e4b0fe46f74f0d86463c323acc8370eb13c8e78c87a88eef1c543bb47c58e1a1f12790c009000216141a84f1f87ea0d2278ec5a710071c2c4014f1b83f2363a3b7c70d0edd3c66385879e9e2f0c8c1a34f158076372a789c6eb0c493c4641c87509e1f37641c383469e1b15f41a44f0b806e34423d7c7110f5d1d3e41b874e9e13161c2d34f0781e23c163f6872d90361cb22fcc141028a00ca2fac5f90a9217d2781c143027e00ca780c0c701dd3bfe2f380ad07c93bf60d386ad05b21b343bc884910751a0603f8083006519ee340854b0cf52ee677e8bb905920af45354bb99dfa2ee415d8a9e9dfb0b1c15c82c514f13bee0ec823904113be625b84b5093e2b6277bc10f0c9209c277ac1af03660662779c16302ce0f2a6dcc1b1036a06626d4cdb91b5109e66de82791b5d36a66d48dc69b730a1413c8db89de32584212895e9ddf1b6c776c16505d936a613e8da89dd7017c03181b89dcf012c77343358636118419a4ee99dd23bac01b8cfc9dd73304774c039007a32f2773c3ed0691) (ReplayFast.packedGroup 6 0x66469c8167169e2e6417b8fc91c9d421606480eca10718040648f46a1031784827507f8f961f9c294507d8fde149a83dc16102c61a0283cc0b71eb541de3b08622a0eb05840b18032a0e7104c1bb8624a0e3059c0cc506f89c21124363506d8c8e3e8a3a2c72d0e891ee63ec87b8a0d7204c31150558386031c076872d0fda149c3768ba68e63180c06387bf0f6e1cc43b4881320a941a637b81c320ce212c7bb50678c06031c3f387ed1eae1cb440c90559f06415407650658dde0c047f650638dde0bdc81250618d1e1b9a82fc3a720bb1824208505b8c9a1b9a82cc6090451415e0e48d38a0ab085c311500586024012829c78b0fde14a235cc6b905dd41463708496a09f031c3018f46a09b031c076504b83fe3e0a824c6fd0a6d411e2e3820aa08b0cb4734481f8afa3c5a122c245049e207a532c6ef2085207e4ff824505e6299437e81cb103e2d8c0e0853709fa146c28b8ba716f22e6437786ab0bce410e18886cd10221e127f6c1c1015a4092532c9ff173e29945d34fe784020b62532c81f16c6070c1799004903f0934122ca6516c609144ff881f174d09161228b7917460bcc5d386eb0bc229945b181c11fcd29965d19045174d0916122851b03962e9c7f689ff1f0a2d8c40fc24115f22e8c179882d103e1e347fe81bd14c93fb65d38ba305e63fb40e0904316c53fb65d18ba70dd6091428d82f30bc6411c5b1830d1ffa05943c28789102220643118fed0daa2e647e486cca08f41145d1501b80e603ba804c167201109165d38b9f17460bcc8238b790a1e09145b18fb3838a3fd2122c5e10a1e1bdc1798307169e1ab480d8fb30d9a067c4ff883b0ef2091416c5047974e2e7c5d182f3208e092c5b181c5209213f42818b9902ce3ff47f58feca0932d8c0e282f31fe93fa67f48622a08f2e9c5d18b9f05e627fc0e19045200a2d8a822c2f320870c1c5a78fe5208308fc57c4fb38dee3ecc7bb503f874a104281ec04b068540ee03984c101e240e67828528a06f031c10080ed1f0640d67ab8728a0671ac41d384e2a0633c0c15a502f819a104a816c5e31e8d40ae35d84fa9fe718047f950298192104c1bd8624a04f031c812c3110ebe03b2811c15f0d620b62810c15f09c5407e13382aea03b0ed45cc501b8dda143c2f390199f66149a80bc57b068140560e5851b0a6d404e0b384f8a0231804208500f8b360daa806c1b501f9402e35584e29fcf0c443c287891022206431186d51fce1b32804c3b509f1401e0e68536a00b212c7fa4fed974e1bac18685e30d76188c27c86011fd9400e1da8f329ff71bac7fd8f769fcb1ab441686030402204c7ab87791fca08a277ec6ad0d9a3bf441d8f57045140060b886bb09f13ffe1aa841a8c4f1b9424c424584020912310c6270da21882122c24515f13fee3f487ed102220647fd4ffd8df20c427fdc6cd0daa188a3afc72f0f15088e18882230ebe1e227fcc6fb06213fde3f787669feb1bec1888f410a4d3fce06484109fe31cb40774fef8dee18047f486249fdb0ed45c14feb8f1a207a7f4cfe10a513f9e2888b8e9fcb069c16c4fe38a4e3f863f7881c9e8b3d140774fdf8f6e1ca27eec60904553f6e35584e09fb30f546e54fd79efe1b327e3c5251f671b347d8c8110fd13e6e78280ee9f3302ec0ca4f978ff21f9a7c5c09b01461072783c1c3015a3c1c2934f7980ae01640dc470f8e1e1d227b1c1ab0ff53d1e07686231e8b1cc440f484f8c1e107a426c5711f8d212e2868b8e9093183c31a484786aa126241fc0c901dd20f60ff82d8906f046c3298272843b1d7410e41a18d120682419cfbb1f6120be3798f8a905b1bac7bc48279e8e3d12410c3db1f35206e1f08f988fe307647d947e586363e5a3eec31b1ec504360ed810c8407075410143b3863e0eca3c7c1c11e010d4e18e835283cb074c0f241e383a6078a0f0c1d303c10ebe18f83ae84bb075c12e425983ae096219bc31b066d0cd6020833486670c6c199433b86360cea219c32108650d4618e835088630c8421847338f1e1cca084c78f02111e363c7878c8eff1e3c3bf47698f1e1da2398c78f0e6106ae3f881aa8f6b1fc43da47bd8fe21ef23c0c7f10fb91cbe3f8872e802b1e0400a47278f021c9a38fc7810e3d1dc63c087708e1f1f9438747c78fca1f1a40cc81b10311eee40d87ba8ebf206c3af4641906619023e4c8330f911f3e41987ce902320fc41e47d9907e1f623d9c83f0f651dee41f877a8ebb20fc3ae47f990921fe2389c8490e251f5e42487d68f9721243e547b790921eda3bcc8490ef11a36408868c8fff204441347e390221f8a3eac8110fa91f8641687e08f5720b43d54725905a1c923a6c8370e991c1641b87048f8320dc3e046d9909e1b623fec84b0db11fee42686d88ff3211c36c468d905e1a32320c8210c8115163fd85448fef1fe42a247f58fee15123a6c7f50a891d2e3ff85448e931ff42a241ab8e9606aa3a2c74903551cce3a681aa8e271d140d541098e66042200ac71300291c3e38780148e131c2400a47058e0a00527eac40707953f4e026879c87630c7c1d84435864210d27e2c1db1f893c7e1918f1e9f7b07147de434786460d1a1a4c32306913ea60ed8fa89f4f0ca47d34f7783863dda7aec3271eb93dae3298f6a9e930c9c7a44f2786363c9a7a6c3271e9920e618e88389e43)) (q (ReplayFast.packedGroup 6 0x159604785bb233904a601a8df1199e0a1c081856510521cf409445658aca45da094c14d0251467e7888708a33b0f6c1d7519b8e7e04a28ccc0a101460bba870c69721c1465e1b2836d00ba0e8a8cac28f2161464e2ba912ca323041c31f8434829f053c03c518f8b8a17da89bc38100f11dc61f8913684bb09743a5c7710e9546362a4918b8ab219da8c4c4d70869418e0e09062a30f1c543cd51858a82096a39ac7050e6919b6411866ca307006c01480bea303010c044917f804202fa8bec2c305962eca8bdc051029a01d28bcc2c1059628ea8acc54b22b145de31c869f0ce144ee1f9913aa2eb1a942d351738b0a16928b8c6471f4145be0818128975b2eb41618bfea2db1564108516b9ed20ce28b4c5510bed44f6105913d0411459e30e91658af219dc2ac85eea2bf151c8af5163821e09d28b0d0ff0ec2352a8afc5510bdd45762e28f4ca2b715e433b91598ab217da8abc5790ced45560298078a2a71a7c1225151802e008c099514f80a6053403c514d8ba2028c1085041a082169a8a5c5bf075d452655f9147978a0afc1618c0ca26315a41409130a28b07e41d04a278962130c5134a29945227742558a30a28703340d55141938e0b044e551318c7644c289fc59b00ce07d289ec551004207d289dc5c51e9144e60aa8078a26f13947a4513580ba0daa899c0910b7e0ec2898c69d08c619c257ec57d069128fe57e82c3147d44be1fc879ca25b191c33b512b872244a62bb8340a24f046c3298274a24b011c1a251238aee0e443cf51218aee447e025879c8eaf01343ab511d85862a8288dc3f90689446661482c3176d1da63b486d89f8704a47e18670a22f025c10451158af60fd41a0511386f616140298352a22315f41a3510f86e61614696510d89060e2c885c58f06d54426088813294bf297c2818a66a20f15f4881c393068d0e561ca9102a20b18ec33851038aee0d1a880c6471f4d43fe3018622a1bb12c486e50fd8d5a1fe287dc6f9204b0704812505b8ca2416a366c6ad0d9943e637e9006a1ef1a2425686a6a1eb0734626508d8b3e42341cf505d819a41723ddc1c301921eec29450f38176071c0cc50f182e21aec27b50938dda424a877c0cf01a200ca7c2c1cf1f0943b637685030a4d43ae28090e9874e3a82873c1cd0a7143960e19084a1c7070c29450dd82721a2423f50d7898612ac6564f739e0600cc13082b29e7f18043114ee5812e076c79f4c759ee632dc2f38c7499171a943508ee4977312c425e8c8a968b2d145718aad095a2b525a2cb45177232a2259d0d715a212cc55844a7a1ba130425350e1828e126a86fc6ab2031437686e8c4f09862aa286ec4a909562ac2253c4bf094e2b62735cb3d104239ac1f08eaa822b046408a81b8a1b7179457450d9898212dc62450d7897e12d455350d582ca0c240c950d382ca06e2868c5170a6d2be606e860f15f1433e0b282ee8d03008c01280270042071c05d868101a203f21ddc167077613e2866c50d096e3eaa865c6f70bc61aac28186cca193079c11e50c7857e2b8a862c61901be107a861c0b507720ffa860c5b703f942fe0c08070a17b013409950bb85b242ec1884ff9838a080417a86b102be3fe416c90bb8ef61e1285cc097216d3bfe77f8336a16f171c10650b5838a3fe2859c77905b142c6324867ca0d31ac4834506b8ff241aa857cf0501d9420e37b81c321051d163a280eca14b42940b5826ca15b01440f250a5833a429413750ab8b9e083a854c6ab0d99429e37086910d2e3e8c27b50a58ca213da851c0450111428609f82aea13f031c7a2882c8f7710443dd87eca12b14340df9094a13b043c136509b828e126284cc8110ec5425e2868ffaa12b12dc849c5251f621b2a77ec2011df940663769018a1230ca419384f4a0d308047c1906905b1423e1008f82a0e71804394872f0f6e20748395089876a42223dfc7330f7d423603580eea1131b6c36f84f9036a10725f5c6ad0d562faa834c77b0ec53fee2f18ffaa0ab06d427c504190061fd2802c15b05ad3c7e393879a9dff169c6bcc8030f252e9e0e590489747012c78f4b79808a3de40194b63808e0d0a5a7c59706d5212e1ac841a848b212c5a780bb16f23bfc5b18245174e0c046bc4b9f808a04ca5a7c84b169e093c5d14b4f974e40145cf8eff16c60c04122861d0bc6394c5a785f4a00b3bfc5b181c5200940760b3851703313fd62a485590cf93bfe125884a9af3179c7298b8f849e17d25c1c7cf0fd52be61ac841e93ff07fc177484b93fe09145d3884b16c607043778301171e029c813902515f203245c18f331af22e7c0e58eff0a6e1bf45d185e31ca60fcc2fa4eff974e212c5b189ff03820c043778b8f014e40940648b83204e2be47998d79173e0e94188878b0f6a13f428d8eff16f135e67fa850f0a0640745bc4b8f974e212c5b1830113fe070412290051a462e7c0568b4f16f1212e5d381c920d2212c5cf87011ee214dc28d818d0a2e2de45c7867b0bce42246bc8ecd08d6115c73a8eb700963c841a184c90875212e83480a7174e27fc8208ba3048e2be44259054a08341045d3506983922e9c4ff9069173e1c0429b851b16f202b42f38d43211309342fa5069a11241064ff90692081422e0d68316a11309345d150879e0a41327e4c7d90fd12e660e5851b20912d3e0e582450a36) (ReplayFast.packedGroup 6 0x1ff22c5c58b0b6d485e30a9216a5d7333c974c14d1aa11d063a08156a00f146c80352e783ce098c15852e586520c9424952e383ba0ca43298562a5c3098c1594281850236c296fc5f909314b5e37692d6a5bb0bdc35692db8cc21b2a96cc0e103714b5e2878520a56312649588492a5ab026c10652d398fa199c5bd52d19d7a39bc1b98e90a59f30dc2628c768f7340cc3dc905ea59b19843318a5ca5974b1c59592c98cd20912963c6630cc22bca3a3c77b0e8d1b3e37486610d9d4b1619683e6a587059c28c84f8a5830b6c10552bf8de614a295ec0290046038295dc4c918994ae612f8f2ea56f051c15b413d827a11fa6a2cdf11aa20a046d74d419a821a7c6a252b58dda14342924bd185960afc5e852b3a55e37b2446c1c711194ac60a08440a55f48646e552ad874e0f92384c0770e321c22955c4f909e605ac7d052a98d121202953c6f70a514a9637b8520a5473f041ce52a18352104a94fcccf1b964a761c08dec9f3b014c7ce9172a5370b940dc46cf8a221b3a94cc11703714a5e2208496a52b051c15a529380460222948ccf51d920dec74a528f8982438a782c1c3097e14a4074cf0501d146e62c491b8a51b06bc24c528b835e14e2944c3791d25499608b9264a50f0b6c14c4cab996a2b9c2558caaa50b2a8c5f882cb18754a0e9419285138a0af44e3528585860b244f552839412091415d89dca50349fc1228b430586298a93fd27f05920af453b527f97a20aec573527d953a0b246145177851a45da93dce0719b20e046ea5279895a12e4564527787ee0d0a93ac19107f949ce0238088a4e3016424d526f98ce178c635526d8bc6303a935c5e30bca30f283fc42520fd49a66f48dcb06fe333a675cceb15ce328425b8cb49bcb05c41784dc99b9237946ea83d11c053da67b4807ca4b7130c4ed523fa47e07d267dcccf24b6372a675cceb15c212d45674ceb898612f464d4ce799d633ec1b98ce6a4cf0194245836aa4cb0b7413944b3a1b212ca7b1c68b026e3d8a931c6f3037e130c29452619be209f46d75207a30e481a92fc7550f4620e2666c3d3199949761b88dd8a48f00649234ddf99b60dd46ef525b86ea376292cc0391991495e170820ea4ab0d342405253821e09c27cecf9d00ed378e34f8ee09ba3079c15a4dc99bc637441eb8dc89bc70f4c1ee8de2a49f00ec9275251871e01748db524f80ee49367b487dca4970fc47a65249812e02fa39ac7350255491e0108088a48b010c05f5243838e064a920c05d06d140368068336a47f0084106523d813e083281dc1bb207509ae2af826aa3d715b48f550df8a06437a8b0c60322c1425637690949fcb0bf47f250278382409a0d0c4a9034148ce22f923299533ed465452158386485283fc4a920fd48ee2bc85f0a3af00fc8eb518988a24622903c56b240d436626190d8a0bf033482f503382be40ca91cc1c120993be60a18ef8a1a3072c86843bb8a320eea80ec1cb2039402628c900890370c6c40d484f81aa213a91bc30d246b059417852338ae20dfc19c523189ca0f2a917c3b901b2106a84dc697213548b62c5858d0dcd48ae28b8ba6a453059c27b5227839614ca21bc6b3086d48960328366a44706cc0d78194886f059c21b851909ed488628c8440a43f164c1b4521d8dca051424c921b80c206e277cc1ed056939260e380d10371338e6718e491df20dec7394e499c923392671d21b1c92338a90dcef91cc948661b98dd89df30e041ba8e929c9333cc1b98ce8911f416c139488d81aa06e23f0c88d111e158a3e1c5130fc21f0a721c1c5037a2b8a71ece3d07ba0f4c7244e3d9c860f5c71e4ca99df22b8c77c84a5195140a630080c90f161e2439787bd103240a407752178c22158a844c515076a422429b81ad036213e4371841ca42b031c8578f76a427178c3758622a423032430084128a6b073c3808534a41f192433b520d812e083a905c1c9062d431e16090c6a41318ec12d507f8de606fc83f90dca40f0dcc7e652058afa447a8c4c1032311480e2bc91dea40315e47ca85590be147fe04b822d0411453e01c914ea3fb0dbc78b480f88ae19c239bc7190e6d1e563ca880f0bd147ee3a78716a3f3012409951f7812e08328fac71f0f49446e2bd804b223547ce0258f16a3db47b419951f184e20bc28f7c45b194947b66bc8d2ca3d71afc33550b18af242c28f4c5870b49479e2e3820e885f1c14217874c8f7f1efc20851e58192070c81c80ee9e3b3c7441251e389ae325a8f0c10f04e5477e2e385f0a3bb3f84311519189ae46421a8c0550b120d42897c04b0af644ba5dcc4c317711c363868796a2d3151c8b451db87ea47662bd8fd2a3af0f5419d51d58aa609c28cdd19b0f35474e05185d1079947463248272a39f0b6c18651cd821e04ca8e5c2b3056a098c8e4c1ef0ac541660669058a38f3e4c09251c59fc218928e1c11108854706088843c9ed70ca47b551bf8b8a0f128dec05d06cd46ee35d817105dd410e37786ab2085403e033900ea01b35e42d24a29835a4032513ca27145146e602a81e2a36f163c1b451b585b634da8d9c6e50c6946c616d820ea35f171c2fb51ad845a42da8d5c5c5079146a655a84c318c9469e2e883ca8253011c026857d0aee04a46a891a588ae37c28d1c1670a39468628e919d82ce13ea094cded025235428bbc2db04e5))) (q (q (ReplayFast.packedGroup 6 0x4a829dfc1d904794ef679993bb9a6e08f29dcc1c11fd54ede2a38f169cfb178c73e53b580c20d9a9d9c51b17323e1412953b183820c42814c1c10df240a418853af8c06188c3b0822a989f1bc462741278c124174093822aa75b141c2128ed6a75718243b4822aa543180437885a10c4a205c40e87cf254143060ec85570a9e4302950c7bd2541462e2bc918b0be14ea619383230ab615342f883fca74f154c2db53a58a36489a97fc55725fd4e8e9d18b5306022dc29d1c2ff060630029d0c6011fd54e7e34484ad24a94e7606490faa7371ab409653998a8e15442f8538d842a370a9b9c36506d6018420e531f809a0d0a863c5cd078942ee906931f041d1dee2e185f085b31bc4863412d85ea080437c8603025a08a40d181a7217504b63b18f570ef61e0c16c819f1ff9049e3de8766800b04b40028126a63f027c0cc4411834e10428bdc03922f5068627f81a0a5331bcc94c52e78c524c7a970c69125c14a5634892e6a05f18248175233807648ca132c6b504c949c634b929487771adc1dd442f864210ba12ec1d704b93cc602e927099534dcc9534c8f8de614925dcc5e91e620cca3a0c1bf0e812b266548ac9191e3272564cbb91591365e9c68dee9a17343410b8d98933326644d184251319341e6858219042a341a685cd971a153a4e7498e6506ee39ca749c37d06e23a4a69ece6f07be34f290fc05d243d4e5e1aa909aa72b20cc7dd8461088e36029c2cd3707fd34d61e88d349db34e1c9c282131a27344c2298d1a9a57115c6954d899db211546c45393a7264d3e9a78d5aa727114c2358d52a72301046a8538ba71637fa9c7c1cd1edd477637b91dd25493f8e37b8fe30c454e367708d109b2f085c10c8d96a69b4d3465e538b9b42085c68a534d842e33128a5c0d301f93fae7f58ffc9d3b0e041ba8e9c9fd73fac9a640918122452a9c4c44b08ba3b5a6bfc46308b611246bf53879b32084c68653859b4e36642298d9ea70701543875381888e37e29bfc10308aa3eb29bec56f0ad6381a9bdcdef07a63782426c63910994de602a81d301221c3a9a7c4551bf119ce31c86729ed337346a784571bad3d3e9a78c3a94e30b045384ee1842e367276dc4151e9d3a0e3ee803b1ed139f676d8e831d1a112473e4edb9dc2111c22f8eda9dc33b842298ed0a623194c9884e1580a6014470a537798622a8c25e8c3a95532b64554537585962aea9b9c6f723894dc610087e71eae41625d8c2c317614db69b68c76a6df17949a6536d957612f46324e279a86394c1098e26a6d7109475b536985820b2c53b533984024162863d2a70b424712627c5a10c49310e0e680fc95532aa46218c49094a313a5e7d0c7179e0b2c53a4907a60e241a622cd7f08a635b2259c4b3188a2ab456684b915c529be16082cb14dd4c1e99c82cb260d4d9e95293659fc218829b1c201044d4d860ec81fca6bf31142598a9aa6bb06fc7f4c6f71fd14d6e16582c110f14d660e28f418df614a47a090b4a6af0fec07e4c8f991e12ac56853559fd63ff27dacbb91f6a2b265648acca6a702cc05c8f02a3974bbc8e551c9a5de051c94a92e123914d460d781b701f94d3e2618aa2a69b1be4311534b864a0c8c1cd41698dc605a465582f0979f431c5e74bab95160afc5d54907920e2262849caeb057e2f4a736c50f0a4d39ae27e8d38967b198425a850d2125208659e8e6b10420f8c1ef8e6ca69320dc870534780aa079272bce570ac54d161aa849aa687145c809435d86ba126a94cc6f525314d06760869f1d792f5e3558bd6a67f0714294533d90221b1a994d329151d4c4608d8440a51b4a349888a110592272a988c2c5058e2772946c24513de0b2c4e24ddf9bbe39da8a0c25f26220bb2504d28d0a71280e021808886c30d848a082cb0586280a1b0ca1113ba0afc504406986c201a286cc1cb0a71311625990d9098a12f46224b3189562cc2597c4c309622cba994c2c916a533be9948ceea6770dcc8b94a6994fa0b045345339a60e0b0443d52998dd2309a483c949057e241a655c1132531329e6558ca726722b82653c4c30962329a99cc4a915ad4cde241839ca66b164c1b6533386aa1332998c0d50835446653b82c115392f465e891189d2333bc748837b1d794cbe5fe8c5905962aba93ccef91ee52dae5b88b6d0a062daa621c4bd0962310a554caa71552128c5584ad995b212bc26284bb191d2b6693c8ad109422b62996ccef1cde0dd4748532b99de39bc1c08ebca65305346ba527da4fa2d82993c59306c94c960128021002e07b47818068a6472ab41658c54a59f0b2c6204b45a59e2aea253c4a7168909ae77c826aa5bf4b9496f532185960b1c52b531f8ae6162a98ec5c90791025604a809303714c6e00b801901c14c660308368a5431a241a692a109014c5e2e5820ca62b027c0dc4ac989522b22989c56108814c460d982b2a1b3436464e84bb18a937960ed81dd1276379448650958d5a0bf484a530f826a0ada576c2c315d94c362e5820a9d470e9c751530b8bc617945bd53098cf63b82132c30904ca3bb2983c883260b0b0c4765303a32e0e62980c7bd0f154bfe0128368a5fb154c2ac861aa5db40cc35892eca5f70b14122523d85d648f417652f9856e4bde0d982f0a5eb0d5424952f38b8217c2978c1650612097c17652ef83b2077415852ed8fb2) (ReplayFast.packedGroup 6 0x45d62c39174a90b05548aa513980a244e2a41c59b1e5e07d2a40c0a30ba20832a3fc64b088151f62a9854b0b6d51ee27590c6a8f315f433f54778c8e13942204f299e523e0a9a4d3491e5d4fde10480d927ed51d65a882f516c951ce3c587bd0c02032481f80c90f161e24397881901da3cfc05385d5080551c682d82749f8718e40818fc2a8df01c409942dd85ba09d2a03cbd115cd03c6022940681d703ac0d180f09f9306cc17644e38a4e3f24271536589fa3e12966c3031ff52a0e5418ad0a133029c8414a8395060c2c56986e903924f547c386ff159a2b3c11f946f148939ae9b28f7695072b4c52e8303259a1ba40e4824b049a08fc4e98acf148a426454183071f0e39ac56650998bc61ab410086c921323e0aa37d46f1cd7180c2f180c703863f947a390670a4e2a0c0538e6aa8df092c4e9546d84124c5604d9314a8d7130429451c58c061bdc8e293d2a8d31bdc83393d2a8cf139c21d53e58c2a44d2969d3e525924b4aa32d31121c14ffe1c98b62910f221c4428032a70f07dc938531385163cbc267526ba4d64bec55f526b858e0b2c52c5251884a43728d3c697099d38f671e8e52a3330f3c1918c331e95440608393fe9fb33f646f050f58b8a0f2a78fca91175e0aec5aa4e7d8aba153c2fb4c358dc2126a250cf1f015d05be1ff93c7080d04660e592270a7205bc36e8083094204640bb9465028e05bc9138119039643d47b884fd0a3614e404186dd094249ac0c7818d02ee51940db945b26263e9c0a08f790bea4b9436d8e7d220219dc14a81dd04ea00cc8cc8f4b186a29bc1808c7ca203072c29c90f51ee2489c28d80830dba1284972816f24d604640c7818d02ee3de4a328141036e516c9898fa71cfa4ac42fa86df0db615242a7910100660bb48cc828f1f1249442bf4e7d8bea1b6c73e8ef70cee3bbc2a491a69cfb17d414a81dd04ea00cc8cc8f4b180a303c73e8c0aa62717d42ac82652202469e043824103f6082c6838dbd270e4e2c703837d0d4a2ffa880c5f5010e09040fd820b1a0e36f49c3938b1c0e0c041be86a518b931c69889101052904660b792270a36072c29c86dd0106128493584fd1ee243d408c814701ee06cc2fa819305e630d47a591a71b2d30d62fa8c3524de301455a8c6318d606f48214c35986a30346078c0b1522178c25e8ebe986b29bc63d8c71157e31f40de85e32085046697284970932017461a8119262641d2a32c49728ca15847d35465a5ca125c0dc811121dd49ae5b1879d0712152c9584ed187c237ba250c0870941324664884a3097a2b6a648cc9109622b4a630c5e50bce328a61dc5e50bce32ea61ccec108a63ac261ac0f50371128607b84a09867156c2a685ee894305bc913851b0942469c87a85f515524e2a256c5510a9216da250d0f5244e146c2fa8b63039614e436f816f1f123d2c0fd91bd16c6128421e80f5022912862fa84a1186630ec6188c39186a128c93584251da1128625692d1094212e463644ad98c231a425692d0a77f076c9df546384c20abaa30d0750325467e6858dd483c7467c0f1545f8dde1ba4166545d81ee280aa2dc071173d51660de81c113b1096e2c382a10b4e20043a7876b03ca003412d538383a64e0aa2bc5730c5e17c221ac639086951562bd8f42a8a71b2436a861ea8a3059c0e58517032d1f662838fb68f9b1f643e646178c2e1b9aa27c30b1f0d05be28b922682d705bc0b5540f8086503aa26c1f70739512e24184cca85b134c2668355285951267979447a6223c3a299c1cd0a6550b6a16841ea86f0d54a1b54458c8a191c91454438f3a3d2aa20c1710d760bb2422c8450f1a0c42a1fc57d1dcd50f62a785610ced50ee2be8340a87315d433b5421864e15e4a1048478dbe1b74423416b82d600ca825cf57209550de24a8493036e1b9420f5435838e3dbaa19c3570c2a107aa18c08726a150be20c841b0dca50b60db849aa0ab106420d86e320a950ae05d83fea05705c4815458b8c5a162aa14c6b30d6e158aa13c60f083950960268f16a84716343478562a463120c27292310ab210eaa10c5c50ac5507e31586e6a83b1f1c414541b81323cdaa0cc4172631505e1c690a2a82b012405f5413813202faa08c4c91ee1503e04c8032a81b025c019540b80463e82a04c093013210728fec04d23f9501e08880329caf0c8c19e8e56a80b1bf429854038dfa2122a00c04d0af60fac3ce53ff8c7e096a9fec6a5070616aa9fdc5bb07614fe63a790ac97074a9c5c184809f17183c7c590b6824f033409353f7a61a453420e51a78146469a9f7c06727dd4fd637e860f0a6e06c420f53f3803a00ac05f53f19dd607d29f7c59b06d14fb63498498a1570b8c85553eba0b609ba9f4d3e91322270433388e6a7d34b244c7866311b14b2633092c88c97193c32586e6a7cf1a3c373864f09354f966358b730cc631a29f1c6450c861b9a9f0c6ab0a0e1b1a9efc1c11ef54f7609781311f7d4f6e0e082f506213f760668fdca7b315cc2db53d78b8e4832423c355108e06dc20f52a9827212c495453bd84a6037c30c93bca7ab0c2c90553d38dee438a9e8c355218901f637890e30fd61fb441888190d4e1b5c312407b80fa000403d53cf8612433a9e6c04b279715dc78b53c9826202f40cd53c78b8a0f329e2c5970dcd4f0e20183ff278315ec78b52a1895a)) (q (ReplayFast.packedGroup 6 0x220c4a086ed1c7a210c41d87ef0ff21484341849d093e4b9449c490f910625044968ea3128a243c647893d064e52d48758930921f220c48784d50a3942be0e19081a15e149a487c90f127941be2fb8f4a921f01b44558327065246743718325083224c4304902b121e01b44418941125a143c37688ab1dfb0bf477e4ea39106250403688ab064a0c9c194861d24a213f48409331126241bc4968c331d4624f48158fe5121d41be441894124a213f403688ab0c061bb471e8519127a24d43118fe323ba207440a819f0f02204483752518c3a220c4a08c8f127a140c8408323064e3b14a158c32a10301b4455860311222172441c8831257146ca5848839106078c49e892d1256251461985e124a22514375806d11560c8c19283271e964cc4053908110b94946619892d064e3a8c498492b926a24b40f1893d0396157c2a68327065252d449883a712564aec49c89490cee10943308ea69107078c49e81cb033e52fc4968509126a4daca5a8931074e402c49587db25761f3c441893924a225229b5d4bf126a24b40f1893d064a0c9c1948945186617847518931285e4dac49c54bf86460c9c28d8883037650ac42e4e3d864e0ca43568e3ca97701b44558325064e17ec3048419126152d61928327297124ae4968323064e4114495406d848201b2448c1c31fc521fe448902b10fd529647f90e1132d4d2e87088eea60b4c144d886f713714c1637886f3135d3d8e4de8929130626ac4e0889d12161804378815f01921ac40dd8f6280db08fc03650918c023fa2476c32506521a2c34488ed21c224e2846c7ed0e5a43927fccc8f1279214612f8294884f146449e89350cc24f8216cc21921c901b6121806c83c7145c647406f897e0b62036c9451c4224c442e909100da52944a489410dee070c30080c906460c94194888324c61fb439688190c4a423426690e1260901b60358e211262251430080c910a2089418c8323064a3fe4a52934b073a1274264859f1106252449a893900da01bc37881390d12189440b881d0f9e20c439787bd0902437435380ed20220d3c213890708a6023c0f181e71c2552964958073110542467108931128a180442e80c9129a3fe4077872f103a484a7fcc1bb11053aae28c8c8e9cbf17843114e218c32388271ec90f0d5640ac49e4e21864a0c9c06f84209c0706cc0d781969b833b3c74084531db9368e6e08da31c05323e0b390909043144428289aa848f323c4c48ba7048e2084191832707fe30ca647c247191e059c4c38e2110ca0c8c19383ff12ba14040568d3e90430c8c193840510422572710c247191e059c4c381651232388412589349c430c8c1938ff9116e09241ff854d0ab60c8c19394a512b9091e6478167130e059448c81b51c7a262412389351c42219405d895d0a020bd47274e218df6029c71082f52049091e71e8989014e323c0b28919064a0c9c72f88651d56091c45b8201296a25bca5cc60f083152d687290bba06a4162755cc8f036a397c4328e211c7a26240e180a702ce261c1918325064e263437b841b12de43ac300895d07fa17547a34e5f9c7a26246478167130e15342ad8251017626344ae85f30bca14047624e3d991e059448c854d0ab6397c87c80bb12ba17cc71e8f85126938f6191832705ea38f272fcc8f014e059448c81b510ca3e1449a8e21174e26444c682f721f538861928327018e0324a5a4c8f991e26247108f871269388664789891c4252c44ae4e21a122261ca5c8c8f131252ec4c886ef111606f485d80a7064e0ca42848e5f10ca2e9c4c685e1209e3b5475588b709ba0e9c3a2896f0c323882a5dd4b1174e30caa58cb992751432e261898ea1770c941948137027252da710c325064e0304210896f01920e9c43280bb12b9323e4c79091130e2644281888b037e130c6478e21059624d2710c7e91022388278dc0df1e3538860e494b1123242444c389910a06156c85d82fd219638844c68201048e22daa58d4b111b252ec49a94bd005a156c11f820ca97b0bbc36d93d4a97742444c389910a06397c84889870a061aaca5c81c5005a0c8c00f8327017e0c0453285d507f9397e4c894b90a9a156c05d895d0bee0c042f38e5ea97306640e4888b126a0b2c4c754b791ea43844c254b592de3c6c45b54b193220c0c13b8031003e52c44c481cb0266065aa58c991212252c44c354b384860832a58c5031b8152be0b0812f032d52b60e4830b032d4a1e943829ca9570bdc59e54a98dce13b4a3f4a5794ae131425f8a6094af2db42618a56a94f165c34b9134a94b17cc41054a39cde3b042358d74a69f4d3c73b46cd85ee1b32a50c511065a39c2a4fc4e70d79487e307921ea93b17042e186e6a5b3025496c529b854e4a6a691ce4f1c7e0f7c691549b831a489aa4cc11b1e1d2d0e5a19499057e0aec5b0537d9b9e37cc22a8d549dbf191c22043c381b20f0a6e9d37d1baa159c6e94de39bc63b7aa4cca6305722a725dbc2bb16092d0e5a18a77058a2eda6b6cd6f08b635b2a4bc20d0412173c176540d83b601741928043281945761f9915ca92b483c149549380820cda92dd25b145d524606a80cf0791523e2b5858720192a565418a9487870f0c20e548d87de3d0aa45c60f266904a61a1812906814afe0e192be9eff3dfc30f54898c7609f412d52b78d2e4adaa43c4e52621) (ReplayFast.packedGroup 6 0x1ab44458939918e262447a882112de22743fd8609137222da3dcc5230efe1ba4356888b0f72231c4c4882112de22743fd8609116e01b417b8faa913b1fbc29048219116388444194b5116e21944c693d30c063e5a3dcc32506524384291877f0dd21ab42af854d0cee0c9c33087b9132e46644d087d9084a1e047538e990ff6102c7548979296a26ba3dcc77f0a461984192832921c20a7c37486ad0342264c0af82fd167a1b2c0e2883b00da1de47f390ea83431dfc29182fd03421a2433086e90d5a2cf436581c3038a20ec434806d21fa220c45f860912e91dfe2918325065226443bf90e1133a1ee44b5892b136a068475589aa8f730c94194877f21c2267429189910fa61ee44d58fb7084a1f6c3e790dd11391ee64c887d31336148c476888b03c61ee44da89830de614843f387f90c12234c03682cb11391f4e27e8c8f10411dfe4c8877f136a078c4c7896b10421dfc4da81e31356148c4c8899b12161f4c4c1898f12d60e9c0e588ed11160c8c19390330fb61f3c09e899d127226f495d904512b124e63788938931f148c4c8899b12161dfc4da81e313561f4c169851b173243e47b188748fa723b44458325064e0ca471094b511a626f44c786f10ff61f4c09e942f13391dfe3bf899b0a4623b44c88325064e1bcc4e089ab09fe269c3f387f90bf626c420c89829383148c379877f133623b44458c8f0f7213f44c185210fce1fe44d8c60911a60bd4036477f9216266c29188ed11161dfc0f18c8f136a13f437987b9130614843f387f90c1226e446947b9864e0ca48ce86e3064a10623bfc90b1322148c4d589b1136a1dfc27e8505296225aa3bfc9ab0efe1bc437a89bd00da2e64a5a88d312d61ee44c1477f9372234c4c7815f133623b436c877f1fcd26c64d5890b1336148c47689910de613fc4d387e70ff226c44dcc2c100d926c64c788d2934f20bc0df889c93370c9c19486a90d6246744d5498f8c12180c4c194b5137925fe870890b05862272463c523064a0ca446349679a2634a249ec6f1064a0ca449e87fb0d121a2c4abd34b12bd24e630092ec924b070c95f80ad210d233e27f850112b904f6212813c918f1a2434594b690e3180430488c6909f0c9419486890d163612291c9c11116255c4d8899b12ce148c4dc898f0a164a943f6881912724c1472f45238a46255c4d8898f1336259c285888b064e0ca442789a7205624944e086ed25ae1fa440888710d9a4942438c9c11336179c4b3484f92ae26c44cd8967064a148c427897f131e142c4458251033e3ef43f387b720be4daa291c87112ae26c44cd8967131e142c44581c30a461fb439680ad209a233c71090e512fd3b56193832909f6468c279499b92ae3b544cd9305137224e43f688190c46266c4dc85e313813b564ab89b1131e3aac4d384ff13364c1444585209337266c28c8c8f133538f60b294bc9337255c4c789a711160ca471e899b084a13347584ea38dda0c047de8fb1215138f6192832921c2093448349579c7a255c5cc89669ceb359c2298d7a92af38f4a5a897f064e0ca475189571cea3a7a751ce3d296a25fc19183271cd239d61d381e3134d255e71e898f065a255c75184c91336109491589a69c7b270471e89671372263c2af854d06460ca42f0867718663b3473a84531d6d38f676a83cf1c793b569d4855f0a9a19dc4b389b9131e0c8c19489c1186614442f08e879daa3a1c2298ee2a6d70924467440f8fce1edc3f587cf273e0d340d4840e91db0c94194868911d94d1e183895aa67b09344de830f00da234c4458f87049626d443a92e5838651a27fcc32706521fe487e86ab1ff14a2e2af854d0ab6155419283290d121a2c3f090e110f5414e0e286ed20a63df2928c251033d493637f93d4a3330c9419486890d165292208c7bd0f020e9c208900aa1f343e49d4487f864e0ca443f48f1864a0ca447890e112e123b634588eca1d70c9419488a321c222ea6c2c99321c223ea4c2d33d0fd1222e6c2888b1309432e1cc81fb073526162ad85550a9a157c3f0899b097a2612846c34d205d3fe64d0902b12393f2637c86249d53180430189791c42230a44cc3272331222e44588989d470c8c19285b50731222e25184b11115392e1ea8e4a9c7b146c4b34899913212944c74d859b0a12741928329092a4b9444c81af0dba38f429c89b09c7b12dc8654d859b0a130c25a888a9b0b361444984bd1311361624e92e50dba0c94194928b092925f6301897c9a931aac37786ca8edb0a84880876d1e2224c24adc16505d1253684693d28bdf52d42f74949802a1ec41d940e9838603a4291494186460c9c4a08e84928b097c15882af0dc23f224a0cd4907aa3aa249ec6030c0222bc710895a9273180c300897f1c42233a49ad24d00f124c62c49346925b0c8c1948fbb1d0a243e6c284551da523b648590e1133922ae126819e91070c941939330833f067c4a6485d893a4e52213c1c301d9067e0cf8883128213f42818ff8833f220c4a086ed00da22ac213885d018e070c29387ed0e5a067c05380ec884f23b40cfc19f0baa0c8c1938401084d23b60cf80bb084f179c496419f926a220c4a08427191e24f428194bb0dda38f447687fb0ff21fbc3c0883b0a4e1484363819f08921382476c8ed1291109e487888312821bb44988427129124c649a84fd2976)))) (q (q (q (ReplayFast.packedGroup 6 0x24a44c1902b285e26ac212899c881b0cc40828523111619844c189b51c42220ca5a88d310ea4b944de43a7820a157c2a68677003e00c429183270652244c4b5896320561984286851d1d8d0cc629183310493041400f852304921984199c92b12d50926082855f0a9a19dc00f8323065239dc75c844d1d8e092428d8ef0820b007c0188523064e0ca44ae88c71232264481586e9130e1aac082896f104224ac4c44105803e2574495832706460e9c73483a71116148c4c88329064e00c448c902b130e262428181a10fce1f5c80586ab09be041437488c70ff2181c3028853003e0c64206865f0cb21d343a487910f8e0ccc2078432881b157c2a6867703c50e9e4c4888b0a46264419483270062246481589870a06068437487e70d56231c3fc8609116e181c302855f0a9a19dc192840b081a0e9c74b85230dd2007c42983190cbe19643a6879106660cec8eb803b1e0a090443243a786460c947324249803e00c4193832904910cc61928327065211cca1788f105862222128c325065225fa124c5192056244a0d0c6f30a41007e00f81a10abe153419382470cee3a92123c323064e0ca473484531d3d078e1938ea4803f09440f18251003e52d40d085230abe153433b83310cc2091c5d38323065206349a7424786460924123433193560e9c4c142518a4600c4194832704a240ac48e86f3111606841e7855f0a9a0c8c33b8ed512521aa433083311ced0bde2128eb884a3007c01894b504a222241d3887e84a3148c00f94b50ab6068417b8251074e41fc47842518a46007c44582cb00da067c45f8251124a21a22adc9a1074e25e217bc2c30a45007e0188523064e0ca400f892120560bdc4cc83250652438448182c311290bde29181a1003e156c2af854d0cee0bda2adc66113790bde1948eb884930f5473b424786460ca44b3401f83420f3c291855f0a9a19dc619801f0cc200b62f08ecc803f157c2a68677048e06841e78031005a007c1928327065224a481589ab113206341248983266202fa124c32706520e9c7528d7108ae3a7a123c1a1079e157c2a6867718661f4c2f2832306523a1a0d0c99106520c9c01889192056261c46383cf0a4600b4191801f0dd2179c0d082470492067c12882f7017e3d2a124c329064e00c448c902b130e231c29186e90bce068412394b512de0924432832f81924192124d4b512de0ca4193902b130e14243558249116e18243fc883b060242a2123c3cf186622640c882470602394a123c98d0d5601b42f788b68343157c2a6867706520c9c01889192056261c2848247065e0c249f440318efe06842f381a10efe00c42ad88c70a461ba40f189870a121ab43ed90210fae20ec17e90a88fb7078c4c386ad074e25bc71094b5116e26342f7c60320d5156e01881a1079e148c3bf86e90abe153433b888b1312143c2ad93e90bce17bc0cf830b048e147476a87b98db6482a2f7c6cd1f623ef22adc989079e0c8c2ad85e705ee3a322adc3cf0d5a222c19885e7064e0bdc75743318a1e0f4c4c292d6865f0f3c2a6855b06460c9c3dc42f78a9a156c2fb40318a461dfc0d082f705a600c42af82750a2219842a68677004e00b42ad8319064615541928327065217bc036821103ea1f6c7568ed71d123a6c71d8e2d1c3a18fc083832f066216242df93788fb70f3c2a6855b06460c9c8378323065206440c682fd1ac917be187930685ef0bdc64782f703c60c9419490e103421dfc29186610abe153433b84cd111625040c6892c85ef0a7c0d0877f0a4619842af854d0cee0c8c17b8689109e39dc1938ea5079e15342ad83a707a623c42f78ecc85ef06843bf85110a4619841e7855f0a9a19dc2ad8323064e0bdc3dccead1d120f4c2fb8ee285ef0c9419490e10efe148c33081a1079e157c2a6867711160c8c28e87b9113206440c6892d1aca14ac17b920b033d1ee628886e90d5a52d43dc89750fb61fe430488bf00da092417b886901923fb23edc6610dd21ab441d92dd0d96067c3ecc2f31f0d1ee628886610dd21ee44b8903325da18243eb88bb10764b7403647b98a221ab41918327065210943ec8e7f1d4e1f5c1e9883b0d8d0686291877f0dd21ab42af854d0cee222c19283290342078c3dc895d12c2198428387e121c2257c34493ad084a1f6476987db0fae1e042958831107624f43fd86a70d8e25942fd859f0baa18d23f0c7b90a4600c4013802d003e23bc16188868f7324ac0d0c77f0342323c3dc89891342141c3f047b98342323c3bf8523113a22bc12389870a061ee447a82bd05822364185819e915f323c291877f0abe153433b82d3006200b42ad8323064e0ca4330850d11fe3ebc3dc806d04ea084471d8e2d05aa3984455c18b07fd2276647877f0abe153433b82d30a4600b42ad895d12c2233c33088ff00da084445782011c5906860d0877f0a46257433089630062009c016801f212a221a0d0c4fd0a461dfc37486ad111614643dc893909fa14640d085230efe19843f0889d212a4a2a44ec4fd11561ba4356888b113a1fea455c8ff00da0c941938329115650bc438897d116522ae45588ff8d5a0714a5547e18a461ee43e6c8ff0586224a0d0c7b90efe148c44589590342265c8cc89a111fe04f43e687d883431dfc29187b912b219842af854d0ab615540d090950fc12566291877f0dd2) (ReplayFast.packedGroup 6 0x1ccc17985290486247a399c19f07561a1434380c90df6409405382430d9b153c2ae81db02751a1e199824312f51a1637d81c306661a147d990b51e8212741f1891502e225cc281898087c71e2440c878b0f7a1cbc27e8601273a40a49d09473107e484431283e300d60d2c2cf83a1129d1a1619982f30a5224540ed8685210608546ce468583b6084c6ce43ab8756067c1998977048626b411f8241127e21ac34282f305ea14a448d4685838218040ed939d1dc23faa33fc5f30a4d19962868862881b1b34821840c8cbf218c32dc4b52569196637793de8c0f36bc13d8d508c0b029c81245f38a1a24ca2aacfb30a1a262a2a6c1dd03b648d21d5c55503ba15340ed81d9033e1b7c11e81b503620eac017801d287a146c0cb8295026517be4a582fd1219157e4a182f5123d15560ee854d0db6076c0ec819f0dbe08f40da82f10e020eac121854f0aba007428d92270be215542038f170ab70e442914555861a50f40ee818b0531153680a83aa8a5307740ed82e905d606d437193be8a470e4c0fe44df8a2a0f3226ec0c920c511fe0db823c8817157401583c90a9e102a209c1c127411036433817110b1102e00e94428757067c120819f27e6090c2a7855d03b617cc6cb433381be18649df419f833e0ccc45688c50bca15742a785f31bdd0cce199819f03b60d3e73e8d968667067c12793f2833f2344199819f11520d3c46088b5219a21da1a7c8d1069e103445e434f91a20d3c28388b4869f23440cf88a90dde0ccc20583110f0a20443c587810756410c6a485e3118a2e644608fab08262294184834f113d104e468815f1fb6112445a440d88160ccc0cf88a91732422446288b10bc64e82205c19f115206f443b43ad849e17ca1d5cdbd0667067c454830111a10bee2b0854f0cfd067e465819f11420b0c43b419f83ba076495b88b905620abc34186e5036e234446582fb0666067c45286ad0dd2093446283a910ee210441d87cf0ff24aa4300834b083e22c21d4c6eb0bc61b2217dc2f303ba0bec44f8371a87a0a5217dc19f114a0bec46843338666227c468834f8cc6232a199c65703ba0c2c14a419f83ba076c9a3417182e2067a198c61304790c6e0df84b70a510bb637086dd060a422c1764259869a1edc3e584130dae49520adc3072375054e00f8a29016e41d20a5c63b06ea16242b8803b063601440e9827d054224c43aa87531e221e8c38e87990ede1fd41a8915500ee0cdc90482590c0a0ea406481530296056c3df43298906403a193c2ed05d2173c8fb432582ca1ee417743238a7e1e5217bc04105ed0c66020810305ef471c19c42499f7620cc42e890e848f4cb4124824706e233a212eceb90c7e38e2128c58927050926672824786f20dfc73241e388be112473d41a188b611642228e7e833f07740ed86bb05e104f62b88338827717c46cb4105a69a3362036c309038e02ec69c4031860e482a013c03b1269007e0138031136a007c199403180da1034495803080db01b408285230cc21ba4198855f0a9a19dc00f832506521aac9f081e3027a20ec20587f90d121a2c4ab85230abe153433b81050cc2141c763851b006301b408285230cc21ba401383310abe153433b8031064a0c9c194891d233240ac4d093e11d2e20ec7fc840b1d4901b6193832300da13f42ea81050a0e0ff4206406d820a148c330813b00da0684355840d0abe153433b819e8343157c2a68677020a148c330806d03c60cc409e840b0dd2007c19283290d9620ec3fc868b04924384477819f8a363b1a09ec3251d2d01b608285230cc21ba4013833100620c9c194891d233240ac4d086ab0d9620ec7fc8609118601b416588928277148c013813b0f9a0bcc09e8f87033d04f609d830f120d04ee09d832506524384124413b864a0ca487081050a461984013855f0a9a19dc0188327123a265c81582f71341009e1928329004e4384445813b0a3e157c2a68677099a3802013c88b0a46041409e850d03421fb440c8031004e23a4160806d033e229c126882d1241009e4458523020a04f428681a10fda20643f786f306620c9c194902b004e1a2c160806d033e091c3fd86ab049a484c4d14247849a21c2013c329064e40ac4458523020a04f428681a10fd2204409d86f311f61aac3658027060201b2013c55f0a9a19dc09d85230de604f4082888b0a1a06843f4881127c21aac3f387b70fd61f243f787f30662009c18c8555064a0ca40fa88a30c12033482e902f0ff60eb41d586830d121a1434388f9093621ec09a81bf0e6613740ae846d08e2386c2b78041270504f60188523125204f447382c7033e0c1c99e413d8276148c0828329064e00c4494902b1356157c2a68677064a04f448590e105ee267209ec2c1033e0c1499e413b8a460cc4082803111160c9c19486610cce199432d93e9125223b481589ab09fe06843f587cf048e0eac09d890b027a2674128852282770ca41938929205626ac4458319064a438412f899d084a3a3c23f8e33069e04ec12e440f8b424712206c01f00620c9c1948913205625821d3c42508fe06947ed4331866204142af854d0cee00c4291888b06460c9c19483a7081a39dc75c8ec1089a11547638e75081e1ba426f891712f240ac0d089750fd2063440884010baa4f8226fc325064e0ca4219d42f0999103e19283270652)) (q (ReplayFast.packedGroup 6 0xaf41648878881707740ec81db05620abc37092f710f90eae0e8827b1ab60bec68d434d83b6369a17dc18b05d50ade0188926854b21bc164885483a309dc17d415d827605740e883ab054a070c37b8730854b05741a683ab13023fcc908840b09aa07441d581c302ba1bdc09d8561005e076c97290670a4e136426d84d708f20a9410b877e854b12741a5813b0c0607740ec91610c4641ac40e868308ee450c09a82a5056e126447b4479838604ec06386f70c0643943a2872920e611e47ab87f904560a942d4440b875605741a6898124223fcc0e881c30276031c37b860308161d9c40e8f83045643fc31285870ace127c89987ad0f524b9483387e310060ddc2938513096a169a24fc3d707b64852205c13b1302070c063872f01da03bc37b87ef0a4e4f4c7f99211011e0f641bc840b093e144c3ef87a727f644cc2f7440b818e180c20588131eae3e0c11591331e4620e2205c60321fe18949fd8f2322250eae439834d82ba074417582f307560d343328fb2869b0d3442d43ab83a2070c0ae86f70276178c82780a70c3a1b320e8c1d102ba0eac175813b13660c1c46943ab82ba1874175854f0aba0c1c2f888d127e6102c09d89691fca24420e8c13b03a205721a6c2eb02760c1c42c41d18c3a1a1a0aec15d049a15520aec55511b20bac179815d10d6216c7d9866510e505761a6894b1366260409d82eb05e61bec81390b50f161cbc3c780370f063d5c3de8fb326b2182482e902f20b23f741ec808f02ba1364473415d86f2014c18f82eb05e642d43c686fb038604ec06381d10db211dc41c87a50f4200543d5913302ba13fc1d5855f11e50d3609d854d069a1bb438a892f0d0a23ac30488628e2b0bac17990b51f661e2c3c1850f0a1a140c3de8f5712da04ec82e902f20b23f7489987b10e2a24c21a6c2eb05e604ec49f89770dde4ec43c5872f0f7a1e3c81781d903ba23f495b8995069a2544035867f8b6a07f22a6c2eb05e604ec33f893f12ee1bbc304902727621e2c3c187850f7a3d5c408905d20b223a448d854d02e21aa44cf82170ff242a426d855e91d3080409d467f82760bac17986ed0cfe4d6485a8fb3204e1e2c3c1850f0a1a140c39787bd1eae1e3c01b896d11cf417481790591fba0de489987b10f521c7c78c9155095620e233fc1c305d60bcc09d892f0cfe24340b8893b21da437c3f387ed1eae1cb482c821721c919fe37681c30cfe4dc409d486383ba076495b8937128e12a43448f97257d155646c813b12f626b417582f313761bb42aa8943060e0c2c48f88df0d5a080482c87631022218c4c54555935a26ec17582f30aa923660ed88d9069f4fcc1a748d9827608949d948599fca2162469cfe5123523463809014917f14640b388be919f15cc2f848cb8a3202d41de83fe918f019490d48c5a71e3e2446293310dbe0e3487348c581aa4e3c7c493e50835230e43681949183227c0ca48bf838e3e6245ec0dd006522ee0e18b3c917302dc921468f8926426c3478270875b026402583ed017e15ec2e283ac916f43c4925902a916b4d249f79270916702cc07e48b1837601cc7a28c4e8b57013488445a9a4be24c229dc5ab0a7616a20a7c039029d22be2c993c4915b07e411e40f1860634ba00fc01f01e122a600f940e914f007ca1448a5803e508a0b5c01f02d5228e00f94609143007c83c489f803e41d244ec01f27b9226600f9030912b007c9a94893803e472a445c01f2391222600f907a910f007c9924883803e49e243fc01f242d21ee00f90ee90ef007c7b94875803e3b92438c01f1a4d21b600f8b788c1b007c3064869803e3d6a3a8c01f0ea1219e00f8f028bf3007c2fc4033803e00ca2b1c01f0ac521962d090f68823142430085e10dd61aac20888430d8d14d628b853490c719a428686ca90c3341410b8d8a90bb13dc0b74853899a0e820f1c45b03c5213e3018fc8906706fca35482180ce520a135c56104d51fd637d933e8fc3193ca3342dd822e0b723edc1c528b11f4e09f94628f9b0faca2a43c38c220f0a3e5c01f044a04ec7df426b8d2209aa3e3c6ef25b91efe23193888f7315740ed94571b2d1e8e09d820111a91e560af90688eff11046cf476f815a17947a344dfa6b6137c4824753a16a3d6411543ab83ba076437d90b50f161e0c0d583ab0ff11cce09d8687844a094a2f7c6030dee41dc7c142eb9b7a1a1c17581dd03b60c044ad85ee8d0f0bac4a589bf0596226a342c6a90d561ab46f24679a16a4ec4435455f8f063d5c3c580c70382352c15281aa89bf0afc160889687571a0c987437189be0f22175c1dd06e209341d5855f05d6237a2afc56103ba153c33c8da885d704ec0ee81db24161b6c1758fe511a90eae2af83ab1211157e0ee81d905620abc294c6dd07c706bc18b43ab91360b0c4df4333839241c20cfcd5904f636da09dc3ab033e04ec120823f10b6090c436833310b205c4294886705e63ecc281887286670ccc4308601038a0bd47f585e310e504ee09d83ab033e0ccc121823f125e250c2a7855d03b617c44a58d970bc6426209dc3ab033e1a142af868703861bec1998fb3216a3d0424e83e30f12206409d80c1277e17ec9098980827718742a7855d03b604ec87d468785ea1a122afc2d3061e1a1c121855f01921bec2a7855d03b6409409dc0a702751a161d5819f0d0a) (ReplayFast.packedGroup 6 0xb0c5d7495f8bce436a4aed0c523a5256e230846308ba3a224acc6950d22158a4abc8a712a305ac27c494f89123f024a5c55904e9251e2e686e68e831d044194943805205224a0c5850db123be00f88ee85c30b840dc493f85862a6a248c065092124f6a4e85f09277026c07049399272398c3508e5892731a7c3528e5c926f2c1415f8a4e926b00fc48249338bf24892497c03b0ad63e72496c41d27de338a495c69f0ad25222494c39d09160e8a493c39d28960e8a491c7111e950c9e04b83270411248688e8bba923f337c0a68d5e923b416c154949d0ac50f461e88e3e923706e443393f0923306d40d88196922f061c0bd81b8922b3ce428e49138a821692488c8ed1aa122de04b85d11a6e22dc1e6490f86f63e72486c1490371242e2bc85f69213161448243d19c9e0f44723490780960fe405f49058ad64032481cb1314820b2c58f4901812a02fa47fc10f006511f607c80f3037111ee3f587e70f9e1f5c23d847d0da6069427048fd9a32159c68b48fb836a06dc08e48f9848a2bb451c48f7a1763c02475ca57048922060b584f689bf137c4a38881058623aa47ac0a5006523ce45384f291e30a1c70048efa24e0a62476c2871be123a65e89119280d239e60882bf178d238e15a858d0b6d1b1636286c31d9910c623a84d70f4e1f049fd80130861237e2fc849491bb171c96048db85962a9246cd05b04e113c627886e691af37bc6f586c51b791fde45384f88f8b18e48c447ab906e40047b5455f8ada16ec18f84d70c721fdc2a287ab0f8a157a1dec16b077a029246acd0f1bba085c6cd449189222d3a469c0a10795226e2b9948c912f0afc1658bc490fb3a4c968487985ea4d62439c87b01f921be301936290d703347aa4863a3764c4215bc25f060a0ada42fcfa90b8e100242dc385065121663e5823c90af08b4a40467984fa19e242ac1b51eba3bcc308841e8fbf014c1bd87de8fcb00f478a47e38ad23c223efc14d007201e23d4c05900ae3cd207dc0fb03711e96938843e8f4715c47e647a182e606e23bfc497028204ca3b1c7630efe36042328d688eff11342278d6e8ec731146c34747839205941838192878f0f241e385cd09ed1cce2bc8f951fea190c32282a50be11cc6677815502a2330238ad3a70ced1c3637492da8db315a478e86708da3171c105948120011b3632491768d9715c47d6468f8b5e158a343d207126117be8fa85ee8d0b00a4107468396ba2d7c2818b648cf30a84880433582a201048cd83348ccb05447d6465f8b1e0db22f9c2bb176917be23a88388abf4fec00984348aab15ac020833a8a9b3c9c020919a8a27180437b8ff31ea2188a26dc0c90c0240b226cc019005204ca24fc7ed0e5a109a206ca1f0a1a28b21f1c24d06190eae3a38fe6869f49ac6068a9105922d521a6c34518de31e42838c64868b0d1428684ff18e50d16635850318c50bee00b917e85db210c3c088410f9e0e9a15bc2ed22820acc36d83e2854b18c4a0f421d8bd617b42b1421b843629142618b2a843712d425b8a4e83a3043c147813283570a1c0a68fc282e315c423283dd0d7e1c343f2415d8d1e050424a402f82e221cc0b881d1005e238a0acc201018e1d9c3c5821a805f05c4175802f03820c2c4a5402f82e20bac0178309124d00be0b8815d05d606ac0ac815f13520c2c0178732843708a436893da805f0bac185894b02760804179922b136642d43c2875d04361584017801d014e02b44b483b52012146417d93c2835704ec06382a503ba07640d58135043a0abc48442a58276080417582f30ece1df411486d51fcd087609b889a82e305c410e813b03a2215c17582250616094a10ec15d043a217c15293f3056d0a9610e885f049a216c37782eb05e621ac33c850f038a1e1440885e70819087610e8b9910d50876126885b1efa1e2c3f7886f038a197a0b8c2a503a2057417582f3027605c4126830b060e237c46a87a30bc61e542f788db211223720b8c733069a08740b842fb869e13d210ec21d0dde070417582f306221e2c397813b018e076481380ef014e01ac3dc81fc843b17cc49f41718e660d3415281d102ba0bac09d81db043a05c428c83b520120c3435482fb121a080471242fb854a0bac17981dd03821bbc1888a650f0a175440884030d960bec1a2434f9f1a3e8210ec13b05d60bcc1a7821d11ae1a1449f893b06121bb4486815f1fce41f43be434f85d60bcc1a78fb3133d0d3e0e086ef05d60bcc82182eb05e604ec0ed8ee1204d0d365cc82a4868b195c14c42b79cfa153c015855d003a1bf442485b5068a3d2c91583ca854b076c1a741d183a209341528881058e225a152c2c9058a251a12ac50f1f6508760dd888083a30adc152815d05d60bcc09d81dd03b2076c0e882b1055e26dc37081b305e2248c3ca821d134a40249f941d1856e0bac12a82bb058a23ac0e883071245074612a82bb12020744175813b03ba076c100821d069a062c13e82871ab9095624f813b03ba076c43c82550402365210ec2a505d60bcc09d820107563e0c2ea821d0ec5127e09d822505d6094c18a803110f90eae0ee81db075609f468484799b2a085c6db43ab83a20d341d5840b842e382a1d5c1d103ba0eac69042b785d604ec0ee81db058e0b2444083150816198c13e8d9504020ada205c2c903a204ec1a682010816))) (q (q (ReplayFast.packedGroup 6 0x3e2278ac78d1ef93c261818f0924253c462f186209e131b541d44f058c063fa2781c0d325a9045e08b82ee9c0336fc1428e009de31bfc9054ee5995609ca711c87f0831256e0478e2288b311644ad44ef828e43840dc844109d213bc1ff4e7b8ab239ea756cead06d537ce1be8dec9a2b37fc6f98d14937f26fc200447588ea16a2770cde708aa3542424c63510924c7269fd3931ed134a669f83df87be34a2609c4cd07312a5e54b8c13094612c454a4c13953e129460d4a97983e2a5c25e8c129be708646df463f9be618fc6d84e279bde344410c8dbc87b737841ed8dee96f32de46d74d079a0e389a76acde708a637c2757d48b0c69375e6eb8dcf08923732756cf91115d34d630c933487bf0f7c69a4eab86ae0edc2b14ea99e663f02753c18902fa06e20b5c16b09f53a8e0c2817903713a86a3284cc9b1b09cc97e888e931b01047e54989891e121c1cc476393121d8c234898c8b9317241e244f189e2363274fc5c9079539a66e58ed11a21251e97e93e28b9317244a3443d89ca10f2694cd2907b239a274dc51b07fd3a668de91350c2a3e2263cc2cb25f5189e3138c789cff39fca404a658daa29925decaa7177a0afc5fa48f5913e23d2749d0c512453a3e9588ac89d1b3e841244e8785ca45b413a485f8aa215242ac885e9d031334797948721c139fe86287108537173c855829b041d31ce01f8c72879b51041e646558dca1b8c32a887e889b11347694e7d8c064d7273dc54b0be139d643f841e9ce31b8c20f4e6588721332731cc051cbf31a41658ab49cbb256444c469185621a4433b492f86e624ba72cc379290906ae22b81aa85db141c176431988aa0c62451c2eb114500262cb80089c8f093c9794933a5fe24ca456c619115922ce06788b290cb1bc4432488b8d2e222a1b8c5d106e139060259276936b1bc44da4d6d827e407a10ec21d049e00ba6b5c54b088126be0428081010e00bc0194949863e2522192c307064921de97788768b3b18342ce4923879e248a22cc459135d256e6b5895b1ad935ae7408e8508d235aa4d7c45f135d0dc6051837085bb0a6416e829c975f2ebc6f44e3b984e30242888c169c674a643768c2c9c5b0acc97788669a7f3a8469f83d51ce12636228898d1cfd38967d184fa91334bbc44c4e218592306a70ec2c7058a2b4270dc2c51561384662e8de595660b2c6004de38c96125a5e7c2cb058229ea49fcbcf127d17ce2f98b419682298415c8a7496830afc1628b4097930afc5e44ddd85d621ea0b6c02902da47c269ecd3d1d750a6e173829a91e7192c4794da58a1a303a6cfc1bf1521365604f821093133ebc4c48fb90ec5363608a947e930b1bb44c285269b17143c2858c1c92ff25fc3734d87816202dc0194d858ae617da4d0c167134136060978131006526863738165134135c60e380bb01f935be87980bb145135a623584571c81357e14582ae9abb05e423e4d5b87d6463a6a3c6db0dc618d2697c37b199d349e17581990336011444f4d2182d613d268cc2e7208d344e5cc84cc9a1f06cc0528866921b00a4050890c82a70bac0a981969a0b10fc1244d039b7e34541098da09a0315e464540cd819a4eaa67fc6ed1f8d33be05d89939452264a662cacb159a140c569499d94523dbc4ce490d9ef2243265bcf8b216e323e010836c99174f8c33b4c79a7ce4fb42b14c73808233f24bbc5630d271a4c4bb4c6f9fb23442631c6dd2365313e8d48c68988b15441b64c3395924e2a111c301044530966628215198d308e9c68da4984309dc33d4bd18a8e154c33b4bc78a923c5a0d5c03903552f166ec8de906f2333a5ddcd8b042a36325dcc56f08ca1afc5dc4bb7a4e2133a5dac5cf04152ebe92e8dca975b014c0288e1084a30c741284b798c7637c252cc24514b2130c5ba4b5d96da3eac5a94b4f9a2e085c6d2487997c2315c43c8c0096273cbc5294aa5954a300417e8bd4954b0c0417a8be094db2a945588a6d05822a3a582c5c30bed2bb6133830c954b2eb415f82cb178129be8b481f494af4b3c5524a41a292225c5378a90912f225c8a34a3b87220ffa516c15102aa330a506c18f07fd281602693c093d7170c35e49c1813e495a4dfc4070a2a474a4dec4c317151536235854c93470b0c1648b4091f323e44d182c9176d268e4d18a4e937700a410449b98ae624f24dbca4b165e2cd245bc8b707f926d637986e9196d26ce53b82bd15cd26c61248a82935f256c6c349ada7324f62441c697110526aea4c8f2e9353163c9f649a78dce1ad679d86b485c30b84a3649a58af224f2450c0b11141268e15e8a3a9337173c4cd49a1a93a1af24cfd3e31f2915762ae854f0be1250e0108942933b231c1b6499b85c6082a4ccc64b1f41265e1dc841c917f22fc35e4995a3aa0da24c9c1c703292646955843a931f1b8416f82b282bb06740ae498d88ce1d8a4c4c76308d63eba4c3c11d006517ce5af85f31535260e50689d3057e28124c0c5c30d6b1ad42b1497fa0c21a4c2b1497d94c20b0c5a0497b8a063a8a140cd55050238024bcc9ef138a0afc4f54921924230b24bbc35b0b3925d62838c20927f2ed449f8c2492e713fc2868c22881b103427f8503144925c60df89ca92df143480c496d915e3d824b5cc8b1bc525a622a846b1a8d25963258963822a3e824b0ccff1a06114c6804897912e) (ReplayFast.packedGroup 6 0x7249058e7b032e1b740b08167113e11041ae49a399ce46cc266849d047e268a7ffcfff06aa06c420c86df062d268e12285f507f61d1c60a81c91cf63b9479791c111f24a0494192e51345470653189c514c24b9451c51b3899a094c8d5d16d14a546a68ef9162a34b042c24d426d821e09b2328cf2f099909b6929865104d9466e28d819aa333343c159517f9e5e2474938517788be4e02342c6850dcd43d60f38252847708ec96a4fcd91a63f3487a516d83ce49c24decfb7137a29728b1cd111b3a084c6de516183ee07e4951484d9a22379c76a803f1099452e6c789311bb119ce2298672a29313341aa8ea0850b37c41428dbca28f0914765d3410d421a9476551438b6615ec1d1511d93020bba88cc1f503f9444e4ac8892a20307e493850fd8b5e07bc0fe50fb96c20b2c5314f63873a44fc0fe46b9836a1ae2597c41908361b7c597416386ae185420c40a582c60292479c55311e53b3e7b188369ae73b3c234844f1ae543e645e887f90fe107287bd265032943ce6a8803d1a2143be6a891a51bcd3b767678eb308ae35da767cd7b1d7211447634d839b063b7422b8ecea11747040b3908a94574fbc7999098881b10345154ebb9d763b042278eb0a1d706040ba8f78a1b7006c94950cd8a561c0a278c487090a13c2726c56b23d9349e0e48d269c7f22f420f4d259a4a38fc2298e4c968b2d1425f84c1157d265e01988bd132d431ea2d8192966306c429c4b2f836214da4dbc4a313a912a64db8b2f0952293a597c9b7165e2cc285dc09b215301840704e45826217e483a4d959e8a01e2659c6d51fc532be0e488a2945728ac5104c97996632e42838cae948f140c64b4a2b9466141c51549bd937a091224fc49f0a4112a625484c3148d34966928e448423434c1084d39833234e46ca4ea99d520e72660c03b0082330284cd00f1e1e44fa845cfa32382154c3fb5087890610fa63fc4831f8130560da81b10325287e63f8a1f182a104c64a5083897a292a739c09d235533969958e7306fa0e0c6724e739ce60dfc679427f84fe354283fc9b50dda1bdc65d48bd81b222f283ececb1cee0e0467b507b8386424283ccce723c236a283bc41f01b243d2725ccab28e134967258d24a0eb060c0bb81b88c9f193ca4f507382ee04c40dc9071814a17e275ace731d6a114c7654ed794ba3a261658b589cdf3aec76084651cdd3a1620689fa8ca319448674d3189063efa0f1c64b1f4506860d081e2889b2e442818b888343068422684651a6111360d0844d1d0913fe27f850d173539e636e8e789b833c3c56441e39b82078c74484471dad36962858da4984f059c27a497592ea309a795cf2b262141be0cd8d3923c13cae8dd88369d3b3cac4984df39be6372a745c03f1a2139e637086e512fd234e2e288d29ccf32ac1384d31889e39e2431c863224d34ae2328df099cf36f46f882891aa130fe8d58d289863051c34b84f121c12fd67508f2e8b9b17347a64a1582fe24024b4c18702f64b621bdcce71d3a399c1bd8e8a8d0b173c173868528e113ee45384fa865f2fd46188a1518960cbc61f496192c225a46958d30935301442c389a8a0d30bb49f05063877610dc2b14cb38a1a13fc6595061848a2d641608b3ea0bf449c35d9310a08b4b541705031821e223a0d5c69f0ad206aa813cad1152a0b1c52e4ba985862ea22e4d0f10b91323e1e18c8e90930264424467f83fa18bc33f4f6f897612e455f467f8cfe40c412190331edd19fe126867f0dfa16d431690d9174e133c0c8818d24e2409c5295043880240cea408d96a06316d4126867f0dfa40c452092710396133c29c5031973219fa60dcbcd057e306a816ca95058229ca813cfbd0539408624294a896834d645a0501f80460384655500d860243324b3c0ad12cd3e6e03981c31f3620ca805d0cf1f753ec61738fb0984b309466c4069828a01a27f3cfe71c374c8470d82449ff31bb4490406981ba01a27fbd32317f53fce50b82cb13993f9e9948bfe9fc31b7ca044fdb98922a9c1658bf49fb302741e54de389a237a233fcde30cfe134c6f44d0f836e343a7e6c09d03713f2e82c8ff724c53f2686791bb218d31de604937518ed3f1e93884cc9f8709145af82cb14c1241655082c918590c8e19b832312093e7e57284bf15d5378e6f181fc85eb0bd455082fd14f9313e627936d096e12d455f4c0f86060bfc6074de38b6a12ca4d4cf9f0b4922964d48563114a378a7dfc64b08753ef69f194389f770a548b1829c9f73019c44c4fb7848a12d425e8a609f63173c35e4faf839a452a7ccd3ef1f312b669388ad889230a4433d4421892210827d6c57d2259081e103823c9e37186478d80df277525b67e0896d066113c627881b89f3b256415a4f99a4e20d94912859705693e5e85b8d029f1b18647c64dbf9b7e37fa7c6c0df04793d3e7a78c369ee7012409780b500653dbe3178f4a85eb0c0417a8a8c8a53124c29484949ed31b9c45786989b4f2564158440b9a36102c6d34f63a0024c427b0cabd0bc62b027adc5e315d53d563d291269ea349b46054efb862a0c4c4cd913d261a3bec37382ad05c13d1e65582748ceb01349e5466f867e02e4027453d8cea14f43374f458e6e00127a0cf3f1ea2484279dc78910323c42793c4b515293c8e11893169e3b3f847884dbf9b4208546df4f1990fe)) (q (ReplayFast.packedGroup 6 0x1940a44c6198c249ba615c5e5185531f60df81c514a930ee61d8c7d0bc631ea4afc24f12be093c7b04c4581a203546229490a1f3133499b84d29f63121c4b14709a0b63ec43734053863a014c3844eb98b0e07926eec4651aed2dd65c68b910bc22dca5aacb7512763ecc5aa4dd7831e377483a4445888a116c75c4c39a1f230e46eb4d059a0a0a6287cd1771bad422e457836a86cf4dec6e5436586ce0d9400b93b6a0ff5194797507380ce0e2c0fe44ad849e12b412091f6a0e307640338032a0df15f4a12505785d64472805cbfd26b2314a7e4cc5726b23002663c219198d3e96082919f070225c27d1ce7909353dee672910b048d3dce01d916a999b333466c4ed7850e454a722d00f047a3e3499349a58dc21b6c4d24d17a01e07f24a5c2db12964b02335c5690cd515b635b8e070ada382235bc5690ace382a279d0f11a6e083c35b84f2969f086468b4971969e381a335c69d0cd5027e0dc8cab013d09fe6d7827f1b791f6e3ed8970941f1f6c72281bb141d04760db811d11793a1ea408d069cdf460c60a4e458fb625c454d4e3b9246365a0aed09b02b936960c389009b1738ec6c58c051b4a38ea4b8c1c312e1286e7ee8d4b1435324e64f8509192528560248a149c7f0f1c27a4e258126038230bc6950c2d12ae5c984ab174129c65388a929aa73e940fa4d0f870a106a223c4471aa532c637486c6930f227c4c344fb97a244b427d4cafa24e07bc9714c999d960a141224bdb826644248d2493b92762e2c5d0851116e924ee49d8b730a1a2dea49dc50b0a1e2e4211cc23912752ee632f839a9637525414e48fb847a23ec42c498b83f223d60fb83a289ff066c6dc812f11e905de0bb84ff1742141c5ca45018a02143c64c45058a1614142888cb08abf0f5c2af48e79636239a26dc6eb09b525b63888fc8813f027c743484b81ba212a496c30720ad193e2e1864e923b147c83f48ad8dde3dea103c0d7040d172e06f88ac8477172c11d48ff83ba23fa48dc02f049e262a22cc4592945229e4538e24909b0dbc4964153838e054a3a0c4c10e8119960ec891a8abf113c2af444d83ba247219ac461066910de230866484df0f745dc4177889a2e2a0b0c5f504de058421b829d0bea00bc0bb8f7302fe05cc04088c7073505de21b81770bea0ffc2e2829d052a043c0b0802f27922f6c6388653119625b44264bdb82ee17d414e8295021e00bc5ed916292db15cc34746b986b2265a21bc1610bea10dc4b68f71017a1ae46f4496d8bea05840bb843707fe17144b64bf5937a340a4b6c1c91b72066c03884d928ae21364d783a2886f05840bb85f5086e4e9442689bd0d720124673484d9c0209147378ed6886f094c0b081770bea4e946f489bd15921ae46738da927a245b400c816f086e494a3bfd08b0a963e8a35cc9bd19ce47346d441778d7239ec0b085f507ea1dfc14e8295021e09dc1fd83ef06de00bc0bb8131244225b40fd884c92db07241d1839b0ae6402c46390f90cbd1dfe35c8d0f010202142fa81611cf63dc41fd920b039214645fa8caf0dba516c2a48fa70efe3f145648d028d7305842fa93a51c7e094c35c81fb052a0a742fa83ef1e660fec1fa8161005e4e6473d8e4526051ae60b085f507ea38fc1f782531e6600bc1d1839b0b5e07e42b98e7b0e06515c3bd92f323be25b48bf83310d723eea71fc2531a1e07ec2fa83ef1e660fd40b0939923564c0a687c5f507ea05841d1857317eb0fec8d44bb19a1e3e7223fc981219d098e1318959056a21c423f416182c22fd47c384c90bea00bc1298e7b0396146c80a93c9295e1b6c36f8fa10f962ec42e391df2292515c19e83ff016a4f5c4d7803321a601941ce4bb1a79e0f347dd4b1b85962ec249bc93716350d661ac8e3e9c7b06cc0db90709c0725648cc4bf59c0613340b085f5005e39ec14e823f02622fd405a90b91c7a220c7dd4bf59c06058473d9399099a17d4017906f0af60fd41c2906320ae2fd47dd506f8bea13347018161053a04bc8058e7b04ee0dbc83789af11963e9c426cdcb1bda37c434f884ca0df13347018161201608fc7b182b7208e458a805d3d50db639ec2b981f923be49c48054e0382c217d483784cd1c0600bc9e480b50bf2094c14e802f113a3cd2701c16120de066c0978db90bea4f24017825320e628ec70181fd07260ffa839c7030bea1334129816120de066c09793c9005e458c8a48231204141be2fa8e7b07f60fbc2668161005e0a7414a82531c8b060c097916d113a09d483982051c8905860b08f8702c217d473d919b0396146c80a86dd20de0124099810f02164702837cef520de47061598a52a33717d401781cb0a3640548cd81970dba02f444f91b39df2294a0b0c5f504de05827ffcdd1036e43225edd14907fd0f360f3885886bb3c8c37342f985fe0be41818bda82c305842fa835d00920fcc05a817f099a04cc0878f2f14a6008c7ff8071047e03821aec35d1cf605842fa83ff0b8a133426c91631a6e52048b693d124a60f328a4cd370146520487893c700660d648624e03845a07a447a435d9cf605842fa818d030613641ae925322c6479c777831714a50d76266835d1e5d268e2e288ce86bb043c266813302ee060c28c916d028e06e48a4931a84df0fe42bd91a8822f09c408b826e82c300bc2fa91b3134613340cd80bd1c06) (q (ReplayFast.packedGroup 6 0x1b2a10acd59042a3532696cd991ba919c645e841a879715641e5443d890610f22a0c3390f26200c3cb87ff0ce21504696443d887a00a49184d698702523a6b2cd691ac9127e37b849e8f7f46e43df846908a23b4a6d2c17b08fa36924aecd37290251044ae4dbb9bba359a6cccd99042a36ea77ecd510072333a1a2c5010689331e90985e30dd63f5a5daccbd198e3362210d48128da2ed498684210dcd39f62608e7c9ddb02c40b9886708f93ab62c283770b4d3a7604e88bd0791131e28f8151098d1eae0ae87aa9d331b0429e4917830e3ec448b4e87879e257a1dec02b077935c6015925c8a1715ac99d4359807647d2012c02506b1140628585009ab7021c74c4d3983f63fc2210c6e50841283e50787db8a3e1f6a11cc05f047122ce0438d7084c7021c45942078c26081a068c24f01a107760ee82628647159c1914d2fa5de4662635d021133125d613b90789143071c45043bd80420ef21acc01706b125ce4b989748d970a1c36543519d3a0d425fdcf9921351a3e2d9868e977b1bc43758c5c968737b46978dd889974f5c69b8bfb23cd03462e380d1099607345a18f030bea4d5c2994b438996034408c48a3a4e21b462538de889970344265808709df12cc6f444cb8bea171c7e28d7084234f5c9c240d18482071c2e390b901a2084469c85f50b8e3f149ab421181a242e40e385c703b617d485b904725aa0064010830926ae51bc46040d18422021c9e080d1099617d485b851b21864ad2265c5170da103460438211038e171c26580d109de42dc067820b0146434c8158e7b1f61084600c90b681a3071c01080d1028a0842277c087099642e40e3920309de121c9888b4311460a548844b438b8e4112277c0870496132c0e3849d2406171c2ea84ef05e64b0485b904729024b5498a83090916051ca37942f1a8a17cc5a18b4114c242445ab44ef810e092c0ed889f2782132c0fd90b9038e480c2e38d39114614747e28e7b037201c424584ef2566372c76a8bbc97f700649e1461b8dd63bf22e0c5c10c352f8e74384009647125c24a859706d11f862bd8d5a8c2b0bcc0cd4427884e1bcc37a8bfa884f315437d8bfe86c7070c81c842686bf37b42b58dca85032c8c6338c6b1fca2f8a0b1cf331dda185420e80d908320d8c7c481630aa2151c96c82811406151c1a38400850315442a385f10a8e058c1a386150832058c7c483630b2e0a943188a030c2a10642cd8f3302c63e241b1835f083a06d40d881b701b23bb412685470aa2154c2ab8f9d25b20ffc9688aa90cee1f8428c8ead25b6063c16f830904920a0483052dba146064a96ccf370bee365a96bd0a305393abe37e8eaea5a3185420c835f02c6133a776c6150aa2520477651b98f7e360a8c3c3752372461c3ee52cf80ba093c50152bb8086504a95bc57322be16da95ad1d3012e0ffa67fc6ab0a0633fa958c1b503620652954cf2f089a49c2952c6471f6139168078f8d276a3912951c5f91f4516762f6859d04394a4e95c900f056133b61c08ceca43b3f0415844998066231c2fc921d0931050e0a182ae86ff0dfc2b78026a00b02ec5c74f9383160a524dccb9909a51abe3578257200904ae233804102563e4c19d46298dbe1b9431489b8a517135498851c782ba10fa17cc2f928ea2d1e17e8301168d111e223937c8137026c8e3426d82ca09b4174423b883208ec20d5279845a07f293ad275080149de4b888d506e6467a937cb2d193e328c9728a24a4db021c1d14e519ca21a7c72a51f199563d1c8f882a7012949ae67382449dfb180c2f18efca4bf0a2c1584205a4aa081412f86e50dc64be292ec56310e2081a92dc9432629203e31c880ea0ef0fec8ad496985f625a273cd077237d124e73c8492a4af043c0ee818110e549560148019040a2162928c57d23e51e8e23587a2a497208480752258aea16da19ac27b02020cd22a6c2870a9948860c68f84a437011c02e83890111485e2bd9102a42b529c15852078aee0e1ca1251f586fe44e28d6c2252901422e26c91ac81f70fd42fa40f581ea03ea813c3ed0f3d3a7e4bf908a9d133a7c014947e9c431274a248ac89c3b409c7448e1d1c413a267448244884f03b42138a0ea3e300cc0f68274a1ef43dc0cd51ed83d2094a8ebc25323ab08cc0fe51cb9f6206e28e4cf9921c1471e855823b0dcd10860db84209a2f44d468b44998932125436e86e109f251fa8e0cfa1034146ae92d8a34a34b04c402750a59e36094a6e6d28723cd111e6e68461088d37366e6844b1a9d28260ce90f12149211e50488469fe307e433f4b318fda06a47f848b1818e180c458484789920d544238b31083d0966064883f04b21ca2504c3550dbe1b942648a0897732ee41d1519b841a341a7cbcf971a29367e185829c86bb42ac1ae4c0984be083a427d355109d07160e28c09037a2aea0e2c1c51b3d45fe9388a408e2b15d438a4fcda216345a7afcf5f1d7d0eae06383aa9ec3106420f81b71f993d460c792269ddb4b5420e47a58f4a218a6cac48b1ec131f601c8d94823b06d408e4c2b9ea2179c6154b5f89161342530cc7d14c206f45af45cf841a08242e78eec9baf071c0cc812f0262375a8bbcc69098a2ad28b5c6031fd5415e9cc91df20ad45261b484c906d93b7681984029db7118c56845938b263b6a6b9cd731db944762ac8f489ec3) (ReplayFast.packedGroup 6 0x351c12181fd10a23eec0fa90cf004252ca428c29d23b21d5c7e9854917b20e4c4288295049e090c0fe820b054e28546834bd989a62e6498f41efa4e207bc9544ba99e5e0db42cb921c94d329a41658ba897572eac5ec4c658df63fe2360cec50d823b1a61acfd3274a2b225f2ceb11d82115c6ba43ab82be0eaa0a1c1ed028528fe6ae813f1b0d24de49b9179147d2c8e2868ab495e716c40fe4259827206ec039825889db13b47444aa98daa3faa40bc6eb102e2104a294963887e49c40ce475180ae016483a40d3849e035406987509173258c12448a580423ee22f9cb710bc62dba2dacf5d078d0e7e1cf857d1171017e02f8e248b6317cc2d885b515e6093c0178be509662aa460b86fd0a7214c40d781b10a2a34e43168f1707d2229400b801b083a15642208b2298630a741a74c17a6ee3dbc8bb4be595e637a25e4c24f005e265a2f9c3cf0be50f761ee8dea95e716d43198af3202a134a5ddc299061251c235ac24f005e0c3435a923696ef1f043e24b2ba19e0be2501ca03144305e40c28f78813f017c04f48a7914e470a4bcd17f09a11c16382888f005225e465549839776364a33ec649051a19f230bc6171ae125e6117820892cf12746e04961893a4e5c25945f38be634e21b1c0c706c5220607988a08c1b093c017860c90e3089409d88708e0b08c49864215842a358a2f9c5b52251172647f8e2c89d70e4c98f443d8c5e4ada1f1c05921450f160b084d281d310f412787e10b8a36141f1839900ba03a4a02890b22d200bc126808509d60f141b685c90be613b424682a48be7414444045c9828e26240d08c1a89d71f842e28d850732242c95d916922b2105c1aa84eb0052470485c44eba18642fc5648d3d1cc634141a743e381d2093c21e92bb0c5600bc1c68e7902ce13ac57c83c1083e06c40ca801f1b0243c41f144eb8b8a093c31583c9087a4aec1c68e7901d239cc12684eb0fc2242c01786310b9206bc2668029004200646358c351101172612784cd186213c4520836112ce306a275d3f509bb48ac1e240e98c5610f426e838d03123d84272922b031e127427e824f0fc217144858631049a3a0427583090532392c06085c901d2260a2e4c24f25761c144b040e9849a093c95d80e90e0a25845e48c1681d301ac38280e889d7093c95d82f30be63eac78f891116b228844bc44dd89ba171421e87e11b0a45a48ac862b0312313428e84e5031e1714485824907320934042824f0b8a242c0178631054a07dc70e8189031e1714184829909d60aac3e98e9d1d4d13ae34c8e4b06aa39ca26ec43d0b8a18ac36d84eb28f63f6420f838d21b2147221ec24f0fc217142fb8d8522d24564485839d074609345bb84dd087a172415284eb1f1e063c1848e1d069e4a34510c0ad12c1172633f8489129e1a6420b8b2b1d4d13765d385c50fc236141d190f9049e1f842e28d85073a3bcc318824d0746127448582f30ec613341aa84890b9237ac6c59359193e31946408a2117ca02b426e4ef38fc217146c2839d07463bcc5d38181099a24a41aa8e7303713bce2e28ef296ef1f842e28d85073a0e8c8ae8b7726653d867b091bea18726bc89a50b9959234f47314705849e4aec73f81fb1b2e17140fb8ded03f6365c30e86310c560d7c6c78d9d1bb24acc6e581d300aa023418e850b007e200440387070e0a1e6441c80ff0672242c23989991da93cee2ba93e30ac53b961c2881e9c271ea48514d838a2e059c0e581949a3b46342494c3d86fa15ac19c44e989d2472a5ebc64b03c63e9c24284e70dcd15062b8854096ef48ac89d4b3f8d764d0a596c0d5114250d2595c2ad0cfd2ca63568bd6964f3474709495b811a256a58bd30b16ee179c5d24b09a1a63b9204fc06303da027a57fc165060e065a579d12b1a710bfe17f8b5894e730bc5f88c3d142603243778301204929160c78f8693cb3cec32c48b9a0420e7a365c6cb1656291416588b88d972794365825293cb2ca45228b17164e1b2c4f2821b27a61fb440c87e910222cac53982c315fe0adc5848b2d1e220bf4356869f075129ce5948a45162e2c9c36589e504364f4c3f688190fd220445798a7316592c5e595944f05922bca539d2cb1e11297646391b69173093458b466f810e19ba365c2411b050afe08186ca85730afc53982b914b90bfe17f830117210b160e38d8111720a5c6558032857f0b1415f8b3e97932f245664d839b0629141658b2aa0c3178c1808fea9fff178c7f14d838496090458b4d7fa2da306a6a6c23504a51efe69b8402889f113c3df8d7f1af533f667e82171a9935f67ff8252889f1efc6c18d7b089e35f2822c9f7171a2d649ce8b7c9c2f058c89a94b89a3b34741f08e16a0730e0c944502d82e636040bf88c6a0430e848f9501f81920d8a132c265012e463493c820c84cb50e433d918d04ca483245bc23b116d3f162338fc49b1b3634014901ea03716845b44ff18376406a7a7d15101c251ba35ac6e10d692d165a28f4e9d57040413d812a85ef03fc17b487f9d5621fa22fc45f08c235ea11dd0c5290208ea7ebc3ed28253f162328d7a9e0715dc3ce4dc78ae2461a656cd1b1b8e08647054c1b983645f48164c1b98362b42538d1fb126126ae4d5907091cf239c5388ac4894b12946564eff8ad63bfa769c3cf0be9377608081229b33120c8b846cb829a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c1208a4327362a040b2847d26a20d3c1848dd721a911f61878885016e02c423e886714810b8656081ad157a0b8411f8f8714863f941838a8085c32b040d68abd0bc62ad41b786eb15220c0455f8c170cc2168440b88310d4e1b4c36b8f7f0d9106b612681ad15762a4455a8c4f158214341808faa835b2a4455f824f139e07049158ba7156a2ae456084fd06021984377409b835a026c7c841ad80c63cec7b0809b0b62093403182431ef6093c79d93ff099a2bcc6318d471b2e389ca40823b047213e40d6818905c2121c8d044f9809a3f4c5ed828b0a8e1524797923e835b08ec11c9481099a1a8c24382e1035a13e483f9311227a181c1848b548d47438452044dd98ee4d646068a9118063f2c58a409b8dfa16c412682431e763134031863518c6351c305809b1a0e0d3c52091410415026e351804d0b623cec37e8c4d0c6a182c1268c6300c6137404d8ba70396214226ec5b128060d3c520828b09ba34ba351c5b11e761bf462686350c1617ec126824327fe2bcc0ef80632806093c618879d003252cc4b88d071ede0bcc55f89cf14862a443518a1b1eb24ec2618c5b11e761bf462686350c16093412180630afa30c41a782992582365a428c04d1fa251bc0c788509ef704a47bd8f91989e37a27bdc12918993dbe082814d06f13d961808fb29ec30bcc7134f5d899237027a1c57b160a0a94318862b049a090c2cc857b160a46bc8ec879d002e07d41548d01053248da79dc5f50c6218ac2bd824d048647643ce911f002e006402390b715e617dc8ac91690b8607d4226867705323cb691b91629e433cb46f74c7998f22bac1638a669e3f0a1c6ac4f018086062c3d483269de71a846df4d798ad635e2563c34b24222b1a773d27d18f2298c1638ae69db707040dd8a9c9d670dbc7bd4e8b904e3d0c69441f38a8e15440f98da69a1309f46844d498dc2263c159828b206118b63168f3a99933a2c6e54c9f993e3d9466440a1917a00cc050841c807b343401e8d4e814302840dc49aba4e226ac96f495b81c6256c0574845817a013a377c6ef108a3522758d3a50f3919c60e5851b032d195620c8671021e195274ece7f1a0d0c9e175809702e605fc47f8033064e08bc0384e8982a23b6a740ce230836191c324811c92730a7449c4e73963619ea49cc93924d50ede1db8e229ce31afc2348b909b873944122476b8ed61d3c1509209001a3ae21acc35924652d3e6e18b4f1c0d398e2fa8e268eeb180c0638f01206a08a2003c1550d420a8416787730eea1dac38e80072271392e1c88d3997a234e21acc79b0e3e0d62687c58f1a1d38fe34f85409b4b163c2db45958b2a17026bcc37d22ea35e461e4cc5998a2b742838ae4948f291c64e4d77805249541394d5d8ae616da687c38b24cd33f60ba8181037133c60209258974702b482749758aa215242db4919847e43ec12245ef9f2248b21bcccfd1ab10d165738c5900e628d20a7c05506f217bc0a742c59b0206520bdd40309a5054e05888671d45018e48c804b1e1a018c9ff815280c7448c025829d052a47647e984eb031a05fc2a5817b10a2018c9248da3068a37bc05f809305d631d40fe91f10a6e1b6c8674063853a05cc17580f3016211f4162806303f92466891804b031606146ae81b7223e4ffc786854b02a60c2414c8cab04ea0a6415381fc835735dc7598cf11d8606ac76349178dce0b7c44741538096054c0bf91f928de042c0798a1482a705ec88f854b0692012c4ba8917088200a40118153017d245e0bd911f0a923d2481e834912ea24646878ce71ae62dcc5c48b7d122e43a24bac17b223e152c1a4804b02f206146ae81b7239635cc4888deb122f2e245b9850917210d260258da500963c345d18f21122e06440c68ce7069237bc6f892d321de179c5c84349831a064414e417b809638fc1a4854f0a2e05ec4ba80b108fa17e426649759c7e012c4ba8da5836e36924bacd851c7e06440c6804b1e1a3c8492491bb053a245c5d19123233a25d46a38b171bdd38fe7258fd30a9e152c094817f1c7e012c4808d8505f606dc7d88d209c9740f40b3804b0252447c786854b0a9e38fc6c280bf05f6460c8008d2101263e848e584c9030a07244ba829d05f224ec7274e3f82ce03cc07c80b1239648a47388e3e9abb35741a0c185120104a61c281290682151c1a1801706d6120c6f34e25a24a151c89a4235846a07f26e0d3a50bea31360e58c4c975740ac2468f3894d3094c0fc833092ef3efc32589768b6f16c42db47f7927e23a47f788e6889f113c2bb80bb223d12665348baa889f113c24c8577163512662bb93cd072200bc24c8de8888b111475984491d8d12661a4911f1dce012c61a817f025e05cc05a8498889f3704025830b1b161f2c7518191279a0e440c58d8502f200bc2bb85af0fee0a640c8818b005e012c88f9311016a113c4338c1a9b8306449e6839103160c2c0fc82990fa6046c2278c1a9b1716c41294d8580963f5a6bac74f0ed646148564acd8a1e14445664a8b95d6293c7f28a8a81df031c0778fdf20b934e62d892249a0b462c65ec62b0c62340257fc1c915fd19a63348d7a993f00fc01d8cbc9903458c0688e26988b0e2c9124bd9960a0a92440c3ed00960264033859b03b202fc440889f01f23114120866490a344ac9ff829d1fa647642a385490a96) (ReplayFast.packedGroup 6 0x25c73481ac964b07dc4b14b158e7e00142308de886f719bc020873f0246003400284610e3e0dec58a807919a52c561958ce486f719bc020873f024603fc006800508aa28ec6ee871f06560dec58a8ce31b3233441c08df4962b010403c8cd719aa33442b5947722e236642398ccb0b0a0d4c38387911002524c2d283cf22ce33321bdc45508d6010408f8e3906f6362489b8cf886f70104195843f09060dec03c8cf68cdf010439f8123001a001422a846108d6377438f832b03f62c543378cd324d201e2337c32b1a7238e46fc8cdb0ca619bc6ef8078962b07ec1b785b300f2336c8968cd09477119c00249cf87fa1cc46e481ac934716c48c5499d896a312a4bec97d1432092c6f2497d9bca315c261824d18b60b2c600823f25ca2c823a8c7512145233e2a485590b8a388a45fc3cf187d1eee30086f70f751a069c38a408cdf120ca05910c89f7468c27d851c8b83134c22c45939a2a48346df443ba1d6428a130c59f1d96096c70c416f868e01b65c780bb0b82093c73d9399171e0984043943104960904036816f24da0e741ff866f0b8a164c266870309121b9c7b18d6f1a9222fa0b7c06d171e1704127855d01a215ec3bd833f0496021c0b7843b04c70be46de416f810e28a40e3868104c60b12036c087171e092c51485c1049e03440b7857b067e1dec82b806d087505be0438b8f0b82093c9cc826124da0e7433784cd21f20d54878816f038e098a2e0c24f27322e3c130808701a20fd41fd926d073a50c4337824b0482133438183550912170449e8f630dce14647c7898f22c519be0438f5d039a267221dd237239a33ba130c261119e10ec125830c8877233c12780870ae61dec13089a31cf615742fa80d1246a071c05d843b07ea0cfc92b90f68877021c05d81c707fe063c337887304ce10ea467c24f0ae61dec06890cf049e021c2b985f5119e24f412587031b8243346b748cf8dba28ec130824f1cf6233c4e790790bea034405d897d17e928ee12790070be9273e2ac8f9490f7111460d4261849e17d405d89cf1476021c5149351049e17d42ae824b03f20c240e38e491166098c1628d8107ea211414c887b1eaa098469f8c1a939f021c8028a2926a2273a51dc24f231525f61c5824f0bea25f428d85190496133483f8a5292fb17d44d18a3a90ff163c6ae458d8b1a3572425cc5905962ff2308c1ad162a0b2c592443b8496294a20dc10f2179106643f8e74881b0bcc9ac416b879e17d4413411d809e047204ec16b0b8a43145aa88cf0bea0e7491783b507de020404289af083223fc1ce839904a63e140fb90a1093a058404e8deb02ee103421d841b24fd10ee66282c9192e327220dd2e511f110665aa816b0b8a233c1ce85f5010a02041f783f3218a00bc0b088c104770c4c129416b96aa175420d841901b218440b088cf1cf617d41cc839d010a26bc5ed818f08320e645ed86e3109600bc11d85151cca05aa11dc91108320e645ed84fd0dbe1b9420d81b704764c449a29015099908ee20c86e30bf61b9420d81b7047600bc08e82b3053248dc21d8245282225f25edc4190bf61b9420d81b720aa2cbc1ff818b099a126c83f931105323514122817712fb25f4941889125012f264be824496ab15ec3e692f308312b6e56b85e315b52c8e7ad8ae6958308fc3654abf8d3224f255ec67b1c712aee031839c85db1a24176488b8aa2323a222c4451d751efe127802f2226222c0d790490999132e26587be907b03040d3883d04791dfe3bf8c2688f31bbc205827d08f11ff640887fc95730ee42004ab78782147255ac101054235d243bcef910ed2aa637d8e328a8724dc49f836118ca0d8a0b8c26f0a8605c23b5c69f1be10276043809c895f09f43b5434987ee0d2212cc4af04b12a8e3078bc8952300ec6b448f3845a3bea2b0c56111e50ef600c83bc807b31cc01e41f38aae07ca540c3891c4929962c78c44914b005c45248d9836e2362012c0230049290e4a3856289ff0bac27f44fba87a13ea50dc25f2525273e6eb924292e70174839447f85d611fa278c4f112c923ce2a588f2921b06dc95248d9835e3ec204ed0eb21460e340178045025e00cc0c0818f06160c24145818b05e6485c03588d9245e232c1ff8211074a02744b98f5d202a2e9c48686dd0dbe35f24b9c49d099a283c7978deb01de35fc49f935912e503be49b836101de239a46cd0eb214606040c7830b0516062c90b85f501d2412469484cd1e5e2902442c25f055d139e318862b0c961104273899890a323641548916902f0c549ea8031111e09cc315854b25e5139e2738485054916762a9862f03e216723ced3e32841066689a900f0cfd065e0cc819728125052377cd091a351b4e1828f868d4f178428886a394ca3faa27ccfdf21c911f63768e6c85c31bb494741ad85c22aec5608b2309f21a8c170847d038a2aec0d68abd1fc6180c1208a428d472b040d685e3157913e60d6847d15220b8455d8ac1157a273c1809097156911f61708abb15822c8c1708abb158206b455e824b139e070c2f18e6b1ffe1b544c2869f157d0b861708aa308fa2a443808ab515823e147b8941121a22afc27e849d156e2ae434486ab05da1f64386447d835a2af456086eb0bc60c0423e89cf038219643c28811157e2ad43308aa90d9111f656081ad061e072c1708aa3157a)) (q (ReplayFast.packedGroup 6 0x72c050468f812e172c6c5465f81b2439c7f08c428c5b00ac2c785750ac616c40fc86491b4e23a42db83551286190c32280210032167c49f870315921b9c69a8937238a0d8444f888c876f0cd42d881fb069600842cf865f22020edc120862d11ce23a449b886b127d18b6067802b005200846c38c42876f16c4010865f22020cd41a5859f06bb239c1b088e90c0248443db88131e26189437c8920866b15d402985b10056163c0fd87a50b6e0dbc4d1823f06ba18b40fc8de9199e05543478f211b96365c33e8099076e1cac1e7833509223542395c1ad0e2306446e4468f812e248c42f81ac8c5b158c52186450c920c5491e820b1e410d762c7823f078615d42db83550496014c7b881f9134600ac2d880530aea0d72302c1f90aea1a4410686050b62167c316801900a615d4758462d95921a3a302c9a303f216c402985751ee208fc1aecac906ba19f411d8da724b6250c04a938a841b268c0fc85b100a615d42cf8605041a18b457e804b07da39749138ac90d1e08fc1ae818b062a0c2c74089471f9d1a3e1298a0f218a1fda316c9a30cf6389c6cb8309041d083630289a303f2014c2ba8bd10ac619246d3862d1ee208fc1068c33009602fa316c9a30b6229041b088e9015a17948908d428c0b07ec2d8805307361c522deca2d123d16b60aa810489f736fc0c5938a890304140aa938a88fb143454a44338c0a365a1d4c81510220ea21dbce0f1c5e38c471b805107a60dfa1aecdbf23ee3452132cdbf222e3452110d12d1a39034e4ef8a33098628da029c2650b62299469c80530aea034c017835d0c920e5c1b78e4b13460f3c110435d876e1a3a132c67b04ca34e41cb836f1c9616c453289a300a60f3c219829106b910ce4d18f20878f3e8c266435d83f211f46e542659346014c69c8e4b06ba10041cb826486bb0f1c69c85af0b6229942ba8fa906e21924321867b0146257469b83050e060d721e3d1931c9616c453289a300a622dc20343c19b4e294a128c6011ea64042109ccf11a9d034e02989a31a720e442d782132862101c1278a6503f615d48968677231a50f43218fa3099a310c29580d2842702ec0294069a25a13348c692a280a734e41c58053218a18b46c5805304260f1c395851d078219ec316802f072e15d418581f91ce601a433d42138716014c395862d005e15d471186470865014e1e3872b0aea13ec2ba912d00a5041e38b874f2295014e1c8871122b6084c1cb838b06de15d433b920f231a18dc70f8f4d079232fc6d7808b1ece09446a18eb71d2a041c056805284a3342c7b383e10ade347c69d8d330b7a041c12881f9164d0f1e109862d0aea44b424085f507223a2c2d683c680d313340348d80878f0e2c1c88d8b218a0f1a2d6c391042615d42408e8b0c5a17d41c58dc90132215405f867b009252b21e3cdc9013221541e344818b5a18b401784808e57268c1c882131236209c51180990e561324316838b2306362c42a9171218a0f1a511c9a30722084c6e4891b9236268c109838b072215d4511818d1ce5288e74e8f4a923714ac4d18fbd123608c40c88d9692371cac3168d8a8e573e1c389c30b0cf518b612582130aea07e43168691a41e1a42316c06d1bde093c2f288e889034634316422183f2372c6f7856f044111f66f78ccf1aa215bc70a814d004d084e1cb838b06de11f4240856f04263bf419b879b0d731c7c292cccf1bb2453c6a842138426268c2ba91951e42389c0b980970092525c120924889030e446e5447d934637ba110cccf1bb2363c6d787dd0b120a849fc879084270e5c0d6867b05224baa0d0d1c10342044422c41379fca1b2a078cacf147604dc6508ca30dda03c46238b15144612fc87187ed0e5a120456740f1959e28ec09b8a3b01e2320c28f8b15144606ec11f86cb19d6328493187e70fda3d5c3969059267243940ff8213042e2f9c0ad8ca319fe3252078cb15144606ec078822118320a04651847d1e2a1fca110c22101e32aec60c851f0e562e341858ceb047e03c209bcc9b11a20882078cacf19461bb458a8a230386147c36580c719421ae427e85190a4a32543f387e90d5620440788b8d026e1c4c0af8be7056e0b0c5e546b999422b3c48d86b905922e3235cc1c9295e4f2490586df0d7104de567813702722f2c6468f2f272e0d54750851916491d060e1883316621d02395c2c9194108865678281047e2c5451186cb015a06ec8268281047e328c58a8a23015a1b2c06381bb0a1e326c3ec870118c21cac3ae8221040200c45f3450f8dda143c8404b2586aa0ed482a4b15959e092c51dca3b18312aee5678a3b85963282469cf550ec5075e0eb8dae88bf117ca5148cb8b0e3bfa174d1bb11a60ba2319c23f15e118b6319862c8f4b15dc1c38da48cdf186c365450b95760e82140ce5f180a0a041268c66850331a472f8c05035a187416182c917862dcc11f82b7050112067f880c7158104d609a848088ab0b7c186437b96d62d721b9ccaf1ea90d4e146867a800b1cfc002835308d637c21a9c3530e7e001422a8de686a72c5433780410e7e048c07f800d147637748b88d9908e60dec6da8db31b5615aca3b83730b0a0d4c6d687070f222004a49850b079e0f4c30e91651b6d0dee58a873f0082048c07f86471dbe0dec08f832b164a0a340fb87a528a2455c26989af1196) (ReplayFast.packedGroup 6 0xda41dc90708217372c0e881d704b637a40c5810a830327046cb410ba84a151c026931f031e06049e182cf28de506408542cf809a4f0418482cf1b2d075e6e581d104fa0b44a00806d0af612441c281d9009a075c2d590bd09b219540c090bf04663d3a0ebd40103f212441c2836f051637c40eb8d9d0b8e0efa0ebc1d716f237646f68de10d3e0c742c285690b7e4102168cdcb03a209f4168818b1b2e08b4a4083bf0a923f4c0c78402877f0c243f842d1870a042e026841b0b5642f426c9151031e060408590bf05a213347c285370dba38b452942d1a1c2126c36e86e10466354a166c1771bd509f66e581d104b637a202dc05b00ce0e82130c2611d95096e248825b093a07e4765425b84b60dbc24e8f51096509862bb85910b6d09762bb85b684b7096c0fb825d093a3d44564425d84c2509424e81d9092245141c3859b1fa601349d290631c4244fc12e8233217d09760c5818f080641c41df825c84c315dc2a48491009a097624e818b04ba04cc18487f11b2d0976087812f06b9096e24e804d04b607e433d91cd06b9096e0fc82911be237b4145829104ee476c2ea81f705e615a45bc8daf1bd6333c22d8155220a1b64385807b105620942c0877710060b449dc853a83a3372c13e8d8f03a212742e482cd08ea1adc1f4827705163b2c0fe825b1c720a8412e826106de0ddc74b92150891097671c82a10c6e09740888fa108e649c42248bc10b520e2474b4449979a12ec53c425b893a3b2c14582770d6e2de46d784af0a52096a1f4c2cd03a211d435b858703a616ac265869d1bce37bc19084490c72148c3f19041100a16ec3ff8de123d619ac6f585dd07d20a02291c4cb08ea37bc16681d10b0e074c24e85c906ee0e0c6ec8ccf00ba16ac6f3804d031634441ae818f11fe37ac2af82171bc2028c6ce44cb83a237c223ac2cd03a212742e491db1d961f8423a85ab088a309c6f38deb23c6378223ad1db04ee0a2c23a8ec71c6a15a42578529125511d61458daf04ee15ec6f8858708b618ec8fe86d8859b17246f641d1a0de01342e4829103a216ac1b78d8f1b5e379c1508475059a376224cc5671bdd0b361c481fc84fb372c13e82cd20de37c2167c18f09950b366f485c90a4509f66e5827d0516106a13ecdcb059a36bc2e48ded04fa454a166c6571b961724179811f04ee075c6f68d8f1b5e2de4495869f0ad212bc2c382a106de12643b9880110464c7c502945f059e0b342d191051bde06f42eb86bf062237ac3c383e90f923784237831f0e9619e22e4c7570b9209dc148828b089e37a43ab83950c0a481c6678d8f1b5e2f140034605872a33dc70c8e391e160a843d28e9714e239622e4c5c90056063c3ab87a50c0a49840ae92271591181601582450ba31a846f845c98eae37a2255c4ab14cd16f62be867c8a731bfc79186348a67171c65e923a85c70b9c17182948a53208c25782a1220a1dcc25d82ce89f701b40b044998c7612bc336448f814e365a225c6a5169d10566b58f16878725d4a2b43b78af6440c667439b968637b46f88d511bd6244434f852508d21c2a090c1210cd10d76765926104890cc6836843f0529027e1938f01013e07f211ccf8704720cc48a884d9009a23fc11f8da90b9e3edc7cb912f09f50cc67c38ce71f6e08e4125824d047e0d748978d85066237ec132900102ed0d761268d150af6477c6814331848a44bc1fb9121162e25aa11cc22104963e1c8a884d92416072411f86dd06621724024835d1b5238044b391c70ca610fc795896312c2123c11c8b0886bb3edc7cb433189b230e4088819d23f236a42e78fb71a050886a51845f1cee118c6b3420da25614e20a7c5d1066102860c8818d052501864db89dc805716c438a80a1005615d40fc80530d2250f4896867b0cee46340fd829106160c2403087a5044208342ba8053287a02842d881f90d2244b433b918d03f619ec148830b061201843d282210056083c4d182411836126449b82010b7a366c0a78cdf19ba112c661414f86ba38346b08e2b029e38a21aecb2315b6128c6d04061934615d433e802b0b6207e4029839b069601840db806506ba4d444598191114214cc5648f5f14810d762d881f90b3e4ef41ae40618736190c24b83b700c23a8c75394451faa273a1dbcbb9130e4ef405b804e81430edc05082eb005616c402985750e2a19ec73981fb205a0e6a1dbc0a100963c0c2ba80bb231a00ac89680530f4a0bac46f8604814316c4731805301423dc44d1823f17c6268c02985750f4a44b429483c2814315d490782eb0b62014c2ba859f0e2a44b433b918d03f607e43218da701420e6c1a583b725ea125c9a8835c876f268c02993a5082902862ba805305d61e9411089a3231a00ac3028241233500ae2d880530aea167c00c802b014207ec69c839b1e0648bc1db8221241e19dc8c681f91b4e239c47486010c5a39cc9d280b5186a24fc32f87db195118b61db85b10aea00ac90781f9231a369c050801903f6014c69c839b1e0648bc11089430cee18b4302865f8482033c6218703128d18b60498ea2882b014c1e1cac91a290ede0fd80530496028469c839b005615d4110918d0c090cd679091f71c4d02862ba858f0b6e0edc1aa802b078607e42b186491b4e250c19a89a30f4a00640fd80290042014c316865f0d1e2ae45208f4b082a))) (q (q (ReplayFast.packedGroup 6 0x3d0a10ec48d043a45a41b9c13f05490876938848d0c5e093c0fe805d243e18c4126864b293a087448590db21462eec52942cf891a0b3c31893ef0c1e093412186e708aa492a167c2cf05163cbc121913e859f07dc126848d0c5e090c23f82a5249615ec2bc82df0c9e339491385c11fb5098e80b82630cfe090c84c4263a02e09349c38c1b22b2455c110413f8db6405402d80e789a613ba02dc13f00b6039c2cd867f071a37041ad81d1959237a209fc0e700b618ac317839d073207dc3498d1281df455c14a40e781ce016c12682430c6218ac2f585ed049e00bc2b1905b27c60a6414a813f0cfe369c035808103a22e646c080b5031e283c91783ff074a03ba0e8c05b027e19fc1c6813f0c6218ac2f585ed049e00bc2b1905b1b4e039c9f182950532192c126818f10f504fe02d80e70bd617b4127802f0c5e090c0fb898b073a15bc7b1897308fe0db44ac8893027e469455140e78bd617b4127802f0c5e18c4315805b049a039c33f808503a2416c10e869304c60b3c4ac8f9d113206cc0d781b7016a431a167c24d14a5098e1868b9905be22bc60941d181ce17ac2f6824f005e09341e040e78bd617b4127802f0c5e18c4315805b049a090c0fb839d1ec611fc2cd8959196e11344d386b504c5016e167805b06e60e4c07383f503a10dce02d83f907ea1f842f5824f005e37041de819b20263bd43bf86b31cad016e02d839301ce0fd45d3405b867e0fd43f0832b0bd617b4127802f1b820ef4800805b02160b3404083731a410ef6317833f07f20fd43f085eb0bda093c3158631059e09340738393005e07dc4bb887b12b22ec43848da683df0cac0858d7281cf039c02dc3f50fc24004121904700b60e1431586310ac20874317833f07f20cac2f6824f005e404c61388530dc207bc21c859d04ea00cc16683bd03ae36e2073c2cf048618c4315805b070a0cfc1fc83f50fc216c42f585ed049e00bc429897f0b7e266c71e8fa327ce4c4435e8fa70612351407345bf83363bd47d193e71f4d016e2d887e1067e17b4127802f07f217ac02d81fc8adf17b433f859b00ce0fcc1fd83a1099a11fe121913f0c5618c40f743a1a29241240d8942680b718c4315805b0742166c121856303ea416c7978cb71c05096e1c2825a876f4fbc43f81fc86232814166c5a906220e4c6828299059a0582188c1610b5218bc68282990ade15ec31880e7074207f42cd824d0486208465b86b5127211fc17c40e7849e1f84318862f1e760e141fa83f929720914121824d076e16fc6a081fd03be039c6f8831118f22d92188c2450dd24b249638b7d0c2a2d647ee8f59062116fe50089f70b7e4b2470245bf940227dc286901513f516a60b085a90dfa405480b45a982c2134c6828299059b18bc1ae41619a0a0a642bd877b0bea477c1fc816122c6092c91b416182c217d41fc83f50af6477c3bd87cd1a0a0a642b78f2d1f0a458c179901315fe37ac5b58e850bea0fd47c2823f0bea0fd46f582cd173a2e545a5879515e90b3652f84c100e60edc6f441618bea0fd42bd91df0ef61f3468282990ade058480982cc82c301b47c2923702c1166631781fc8adf16646a282770ade48022ccc56f04ee48046d4832b03ae28122b7c2770c5618c44cf92608abf35946b14553890a2662294d271087e42847d045239be637a2274c32b1eda15bc2b5802b1d9107167a5928500df3d2c03781c503f606b40fc8ccf02aa0efe4bc8de8838b07ec7d7938f03f2290493883be80df3d2c27481c52566093c5208c77168a3e649ac80d5083a302c60685fb00dd13fe94e8cce89d33d2c274938f0d022312274d2b31f322902265ccb3130912ee9aa8620886b203ca0e8434895f0a6494389bb1295126e2f1887888eb310446d8bf2889313a422044459eda00ac6e943e990c2364a1dfc1ad049e0efc3088c6d181a31ec62f81bd0df20c44980908c877f0b2c6058c072542300a1a1c28f0cf50b461c584c91d5d09b65228f8483e301cc3a041e3850a2d920e8c06d174e0582026c10b1b7a078c0e8810d0216372c1c98391009a235c2bd91d900da44bca0082cf050a05842f586310c560b4410e826d052a07f43df859903e21a1427f426d849a2d1c0fe90fd211609b2168c62b0c620bac2a9905b052a09345a38243130248f2167c57b059e19da0f1c1d11b96042c08688d71a0a1f840368dc10af6013416881e3068618bc0b0434385d63b2c0fe83a100b6166c4ab9311088a291c6f541e38af644bc8ec8d0500da0bac1ca83891932020477a81611a4e17ac88986310c56189c0f1887a85a33414897857b052a326431791a8859f191432182a51cf5096e1c481fd00b6166c7e08f3303e907466e5810b23b60634713410d9b96042c02693c11c4e074402693c1284a15243ab8f211e0204340fe41d185a20b3c0e8906f04b6393c35f8a051ca50b4616781d120de395412dca0504b507460e882cfa3b60b3c98f41d1940a41bc6f88de9009a07449e5906f1d9647bc76141d183a2167c0fe8f211e02389a130cf212492389a12dc6c50d8107460fb906f04c219d464c8295021e01341a18f170a92151c0e88c7104b641bc14a810f05d601340338369132e0ed437192c284b7326414a83312136218c116923e83a30d0c78b85472782074412d8445059f0fdc713425b978a31220e8c0671456) (ReplayFast.packedGroup 6 0xa9c5d3824d055a0b3c042802f0102227c90b8cc91b9616c4004861d0c5607dc0778d291cf2463c07491590af2066c77a8d2312da0be47dd90a705690b3e90b849d00d6491c45f8c37185e284c5f886fb23c90ab65d3805b09a503be0778dec854f047400482a70b62485c95942a78c5e002443e857b06de0d1c08ec11d001216c45a142a5a07233a41bb8cf2823b0a9402d89b9023a0a9402d824d0c620cac08683f507d616c42bd824f0baa1cc42988ab3151e2ac45568a0f06023b2c86f912d184e2aaa152cf3b023b18bc6e580090c3a04741e7816284c709dc4889261050a043c4284163999e37b401d80ee823b00241ce8243049a19fc127811d014e457417d8163142a06340c5916914e607d41e882ad054e4e8c5ec85790529058e08e824f0cfe0bec1218a6f00120e746e58cc1049e0d7c315824d0c621ae43cd83391a02058c11090d120fe133a0b1cdcb065e134c680845e823b372c64f8ded001218740778ccf1bb23444056892e81df24246ec400981de00240b1805b071a0e148ac867f18fe455c6e5811d1daa0a0208ec0ef02c600241c2838d0cfe016c08e894f054a3f04245824f048651ec4b48c6e823b058c02d800901de0e341c2867f18fe3f044a7811d17b20a94121913f10424ae468c8f8f184e17340cbc0e922c5058e07793ef0b3203bc92091690b2e0dca08ec00902c615ec1c291030239058e077800902c619fc1c6824d1f32294a0b1c5b10e6603bc004859b00ce253c9f78fc118fe452402d848b22b2090c3158631049a0a9489f882102c6065c67382451ca20be417f89150ec5065e1278a1523c2136448a88bf069d047607793ef1f3219fc9e08a05002e006c4ca85a881df03bc0fb800901de0e3408e84ce827f2d04341411d823a49c431880090c1e03bc126824f00ba505c1c68d0114a62eec96b411d801203bc127838d21b503be2d881fd001203bc80784890b36499c19485b10c1e090c318824d08fe0a947c5913f293a152c2f6857b0af204744c786bd21a250b208ec11d053a339c1228e51253e4e8a08ec59b24ce183c1278d49142a458a077c63100b603bc00486e10b860e1433f8243227e45641aa811d284e06dc159813f04be1af486884cc827f093c004860f00b60e141aa867f049a090c7c5913f01de1b84582857922b2268408e9427036206dc09f82b302c6065c8188e6f111d065e1228009070a19fc89f82b30716093402d824f1e723dac7288197142a3b6417f41979a7e387209fc6e1056609dc09f8163931e0c3209fc277032e339c0c69087027e0d3c6928e1c827f31bc607411d8c1e016c8ac80ef0dc22684582857900120e2c1c2867f048644fc7c5835501d2105c08e82850b861b8412682451ca20be479c8f4922c5047614a82a704c606e2077c009070a19fc121913f0716183c7c5824d00b6456457c86e7055204742bc813f01d20ba40778da902c5098e0e584cc827f093c0179427036a03641788199246e41e417c813e8333360414c413fa46e370a08ec009070a19fc121913f0c1e1b9c154838b1f16016c2fb85c5284e06d4178835511162be4126824f005e322c09f84cd22b24344698811d0322063405082f90abe387208ec11d1b02063c83c816385f2370a09fc00900b617dc2e2835506ae2be41d084cc8013002409f824f00b618ac0cc82cf043a45a4317802f0c62058c60a94270f3a060e14e8c9882c70b3c004813f049e016c3158199043a2be48ac916902c637041a081f70af2060a10ed4092489060e0228a8100d63bc410e818303422b241314183882e060c0388ab7218508761279427043a06dc06c88ff055d0d0609f819915f2093c01782cf008a227c02d915922d2058c6e080090bee2c142e2888b284e229c79b91a11b710b3e09f819902c6016c004862f049e450c1d185f70fc2222ca138907182a476c6dc4199827e016c8b481631f820db402e8af282c704fc02d91590c5e455c0048163053a3bc41aa8dc10c5618c48ec8295025e0e8c0fb927104ea25b45d5851d1f4e21ea0b1c009027e016c8ac862f22ae326209fc0090c5e093c3158631027e403c0cc81630cfe017464592d71931058e09f862b0fc24dcc167816323790b3e09f900f0b31098e69e82808333151c2bd8198827f0024126824f027e49c42cc805d04c615e496b8a5284c704fc2cc805d049e428c3158631001218bc6458b1b193104fe31782430c6218ac004824d03ee11fc9f7913f2132492c2f6857b0af23e2c34b82a5027e03642769426827f339409f8697049e00bc4d59415234a3caa09fc29d274624e2004c2cf027e02141c4805b0c5e093c01780e922b2098c1e09271068200240a0898907be38f4121899b05490f7e8ac862f0322062c613862b0c620a944f5915717760b7c1ae4341859e04fc042805b049e0d0409f805b04c609341e0927101d20b3c1c48dc100d6093c10e43c184c604fc02d916901d20b3c04283891b820174035824f005e0db4a13824d036206dc45e8901077a087652083df04390ef63e98aed2141098e0fb82ce827f0b3c0fb813e843b0d84520893f15523c1a09fc13f077a0874167805d049e428c131413f8c620b3c90f805d049e00bc2f685eb027e3a7a1dec631059e46f489a8e1722d20fbc29886d0859f090c1de862f03fa403c1679098877b18bc1d18af300b6)) (q (ReplayFast.packedGroup 6 0x37b4a4081f71b1e074c2c389351b96026c6f78de10ace0c7c04785bb23d220043d3874d27f618dc26a824d032e18d437e805b07120e4c7478de8832f183419e805a832747a40ac41878012365a0b1c58702b307dc6c740d981b23f9a09dc46b0ae20dd47b9914e825b40cc7a54127899e49c460d40ef801217d2066ce11023a036448180cd14da3f9407792f117a903be08e80d901de240c7f28a6d05964bc453f40ef920604743018bff156206f48308e10819b036453686e10d521b8c48180ef2572097c50d82b3056238440db81df023a178c0668bff156206f4180916a823b016c99740cd8dd2178c0668301275e068c8b540cd97ee1a24066841f17e503be48186a900b603bc08e884b05962f547f28e10823b2ffc62c8b1f025a2f7a077ca8f155e04b453f40d9824e29b40f3822501d23fdc09d80d901de0474372925e827729b40f38127044a03a47fb87d3252a45b412f894503e60474148825d1fb6133c7d08c3881df08940748a6d024e25d40778ff703ce083c06c90c9023a06dc6af40ef844a03a40778ff6824f29b409d812703ce1f4c12081fd07c601146e888850f961b948649247041d04ee53681e70fa609048b685510c26081c09381fd00d60f8c02291351c260abc442885905160a3c78d91e7195a11d45a78e110d3e2ffc1678a16824f0894074811d1fed0366536822501de45b40f3897503f600ac10782951c8a07742b9857701b1047653681e7044a03bc120811d024e07f493980471df2050c02b86e504be43245e3820e824f079c112813b12ea15dc6d38c0903b9047653681e7252a45b453687d31fb6133c7d0844681df29b409d8fe7252a09048b681e70042491c06b8205040e03bc3728d3510e2374415881af03fa08c4973802b0aee03641458fdb099e22e206cca6d053e260c6968c25007603645d681e10eaa1c7489c84cf0b2503be0e58a6d03ce090492380190fa60f34103916d262a03bc53682b1248e00640fe802b1fb6133c21f93cb187103be36e82ab12b207f42ba8299052a063c267853081d3240c7f38a6d22da079c28f805b04821f6c25380d91f9203749de90532016126c8488bf281bb0c244a240d985e62514552405b8b6200241278a6d053e090c48180d9250a03a45058a8f0376016ca0180dd17e5016e02d80e917ee2ffc54784b1049e282c06c92850486240c4928ff681d3036494282431206016c1278ff301d2109c7fb84a7015a0d8a074c24f1fe6070406c928514da090c48185b100120a7ca018a5701bb182406385b10012093c30e80ad209a1ca47ab87b71a9608a481781df00aa16240f281ff0e9e20040fe918111fa45cc4b840d997320024121890301ba0364053805b1fee1344253840d1a290376112805b173213445fb8bff151e12c406c80a71fce16c40048a6d1a8e4e2c978914d0412082c2008019178d03667f3805b0b6200241278a6d01b22ffc5058a8f17ee06ec25881391732109c7fb901f17e6090c4818d47180240249788bf916522f5455283aa81b33f9c2d88009049e29b47f980d904861bf4a01890314ae318c31a9239018e182430587290e5e0cd47ab815905e6352c81281df0dea0ac412f8bde81b3093c7f9805b084e3fdc25383630486240a02dc5b10012093c536916d1fce240c95c805b1fe6031c06c9403084e4fdc552843281b3093c02d8ff314da45b4481927103be3cbc0048bfb2392127452b8fdd024e1d9c1d287ef0e5e1fd491c8ff7014e4c4406c80ad2509036628a840280b729b48b6890324e2077c1278bff151e03645fd91c900b612742118ff71fb603745cc8bf081bb2fcc7ee87670e5e1d943e48a0b03764214093883f07b20f540a6846e81b300242d894031fee29b47f392b917aa093c5058bff18021ab417e88bb1fb5016e505927103be2fcc5fd8fdd093a1d9c3f792be801318bc074805b001252e406c87e12899036602d800929721874077811d00b60024a5c860f1cf218c4074841f01ba0364060824f005e233c30e85f70fc215e46e5824d03ee098c0b181871b024344269845f1fb5061e5b889f120ca2d4a074c05b001243147c5800900b652e430e80e901df0f3c1f583f32566372c66480ee81d3016c0c380090c1e107c06e824f2972047407487e10cfe065c85141878012183ca5c824f075a087433f411d80120dbc80b92b281d3016c00494b90c1e39e420f81b1036a04740c385791d9618c40c990d101d2134a0c3c00900b6093c01788cf0bed047602d80092972183c73c841f036206d4127802f119e047427287e1121634fc0c980e91891047602d80090c1e4ac420f405b997a061c3178ecb054e002402d839918ba093c0c3862f054e3b2c50b8c41023a01ac167824d17fd0b3e0e086590ebe20fa02dc1870c5e3b2c153811d00d6093c12682431e76016c5ff8c5d142e2c7c156c78f0ebe19620c3c11d242e372c2d882a7049e0ab40c38cc9059e1d44315863100b6456c5eb8ed51b96063c14282e8859f18c43158d01023a485c0c38cc91b9616c41538911059e0ba66f68e3f1be10b3e08e862b0c62090c90b8187055a093c69f864b09ce236401492bd216e3a9c8b14187855a047490b824f07f6491483b818703220634049824d053a18c43158e1d09e234fa156c11d093a093c5d3824d055a029c12181f71f8e150a156c11d049e) (ReplayFast.packedGroup 6 0x52040ed935122264b844ba8f191f322d0a0ebc24f01ee1e7c0259027218202cc44a88771106444c372869512ea133c9b9801082a7041c12788e91dce05bc12081dd03b207b40f081d701e6012c0a941d7810e041c12781dd065609040b78ee711d207b40f081d71dfa07e40ec80b701c6333c6cb8ded26a2520424c890f25c23c64121828d17523762121c1dd049e0904083816f1b2e23a4773808726a20cac0f681e103ae4a1c0e3946c83bb021c083832b049e3b9c0b781fd00560e442278e271be2075c3988ae70d4237a2083cdcb049e23a40b780b7020e04740ee81f903ee13fa0eec24124e207740fe85b70b1e0876267824683bb07ec07b92b31b2e52046ad4107849e23a414f808703ba07f40158ccf06de372c071803b1b1e37c41ac80511bd201dc1c5810683bb05bc6f7824f048205bc77388e903da07740f0cc811e4203e40799117253621d414941dd849e262c24e808703f20e7447481ed03b243f46e582411dce05bc05b82f303ba34446cb935107c2085ca4092e11e3210048a484dc83bb07b40ec8a3e82df01b405b824f11d2047472389ad03ba1f347c48f9902de2d0a0eec24f00da02dc474811d1dce391c4d6929f03c24acc0fb808300fe155c8af8f990fa6265a05bc54703ba02dc036857b03c3093c474811d25664a7c9c39134816f15241278241016e0cd410583091dcd02de2a4824f04820cd42a78d9701e602dc47441dd849e09042a785770ae616cc0ee811d11d207846cb80f3016f02dc0a941e185e65204256840100dd07764ba8334832f03347f3419382aa0dfa0c3c06d2235060e024832682f730844c640e581ca441c93b417188b2306a072c97127160ddc46a409f895e0a7204dc4611af1003e007821c80f70fb46e5405b850a01060c58910806f3c040fe4011854a3a42007c0090b3e093c0208243032e333c02d809f1b96003c1b78b43070637a40948011080600dc0bd83652176122c75340378082061a008c04104860024819400f80b6027c0858d511b9601040cb8ccf00f6016c04f810b1aa2372c0208d11032e333c01b82630012126430e809b029a26a46c780e50b4a085c40088071b3a1cf438e885700f237840078011001a048c13b88ed0b761d3431b947881cb027c0208197199e187468880370012126402d810b1aa205344d48dcb05e6090c12785850b0237640f0824d070a37a43528a9f149e27745cc80e50ea62b8a04fc05b05e601040cb8ccf048634441318009093218741958ed107021f7454882170f221e4c6c78d9d0f4e200c8b985a50a76215c1268dd90a7e1a942008de103c2019c6f4808f075e0b4420484dc80b701040048e26808301046a8818b0b3e01046a880490012318c02d8f21064e025c29c91b280b7016c0208d5100120a3c79080970486173a02dc59f0082354402480091be20a1434f824504863c8414a817f013d010602d811f0b3e01046e5819107ee2bf403181828083064c02d82a70c3a01040ee83cf02e107760218009049e064413041938b3e00241378dcb032607741e783670dfe2122137c05b0012093c025819107ee09820eec59f199e1874153811f1dfa002424c814d1352363c02d8d470656064c1b3819110ae36f486782f48327333c153800909320534a4980270f3600342a68df1011719ec13b800480b70a9c00484990116372c02d8de70326333c0a6831883271874153808b1b96010413183dd02e307dc0ee405b854e37ac0458dcb08ce0104004849906721e4c401879b0e3e047c02d860f0012126430e81930012126430e8ccf0cfe4ff42928c7f1bd1016e153859f1bd6022c6e584670082002424c826307ba093c31a86fd0dfe05c446b805b05020ff4493802f144222a4755811b1b5d05c615382630c3a0c8a045cdeb02e215f4896859f1bd6098c1278d851bc20f5c2dd81710afa012c1538009093218746f3845104de17a446b808b100245cc8f48dd91b1e3b9433e8de9280a090c4108ac88117135c00487a70f8244cc1d891911b3a022c6d78539051a473a137c80b101a1f044018913231105c6153826300121264127861d1be21afc0b88dcb1b0a37842dd83d704de17a46f38b77101505c66f8811f008224440b8426f8d7e16ec1eb826f0bd2372c406880322e647a429d8dd91b1e1a7442d8de8854f098c004859f0932351c127861d06de0a9c1558ccf253e0e041c18d85021a37a46f08d510252390492885bb079e37ac6f886bf0bd2202c3e087c51bce120c8f9854b13210aae153836f259d0a9e1b782630b3e093c9598b43243237646c2806b021a0ddca5c8d511bd2018c8838e411be237ac5cc86bf0d3e3b5c6448a371972493455491e484c700246f7425f83163c8210ec5b11bd901ee0a68d11043a201c38e80ad00f508761e780090932187429d91731bb21a940948de883c3093402d41978b62065a0eed48f1b1d065e0cb836f03ba372c086804703ee363c0f0824f243507860048ded093207842c3800921e618742d18801101237bc3d3858703a6090c0048d9729020dbc68883db1bb2378418e8055011e16ec9fd801509aa10bc07f84151bcd07866f6836f0d3e207c6f841dd8486065c19592b300120dbc90f86350dfe1bf46cb8ded290207dc1be8f4b08020efa0cbc197048600246888d9729020f6a0cbc00918c6090c30e8d11030e)))) (q (q (q (ReplayFast.packedGroup 6 0xd82131c00b25050966005924684a700bc4364251805e21a2127c02f10cd093601785f8817f002c05f40e180160382125c00b04a5090e00589d28483002c4ed42358016278a115c00b13ed089e00589ec843b002c50041ed801627ba0f1c00b13e1078600589f883bf002c4fd41dd80162712044c00b011100ce017803283b7002c4e441d9805e158a0ebc00b13c107360058a1c838f002c4e841c58016277a0d1c00b1461061e0058a188303002c4e64179801628920b7c00b145d05a600589f482a7002c4fe413d8016281a096c00b142d04a600589c2823b002c4f44119801627ca083c00b13b103f600589d481f3002c4e340f78016277207ac00b146d03ce0058a3481c7002c4f340d58016272a068c00b1421033e0058a328197002c4eb402f801600ba05dc3071dde00c205ccfc127de0d6c8a440b399222bac2528ca4803b003c00e80b30a5615f4031910300a619ec645867727aa08d41299435128d02ce00e857d0cee19145e8920f231a44b47868019002e440c09491a1079243140298651223100768ad80631fa2066c9589223003a072c0dc918d030100767e8806324463c3400e8129016502de2828501192502ce2be912d231a0f1a058ca9f1822096460f40af8bc6021a02ac2a100aa3ae204fc4d3288d024662e897d1565023e10c90ae811b02b42874087801e01fe62c80f1155e316c330811d05920b0c5b78bbf06160adc7c38bdd212a314a03bc02b03f901d63818f6880df0ae454a8bb305762d62036d2511b95002e00580d100ee01fc0378075193e34446e580e3199e3674046806d06be4a7c25087dc80db01b4005c06f048201d4821807500fe01bc22280770482092c64f8d111b96038c6678c811b2e0bcca4081c506de1f74927879b00161c9c057407780de090403a812d049e3b4a037c07f199e021c0a6806f031a3542037c08701ee05346a8807f00de07f401580f301f201dc03a807f24d233ec68787a080ef01d46e580e3020e00ec6c7805100ee1c7c3cd8deb1be2119409e406f8482092c03a807f03f201bc047839d032d023e0ec8241227e023c0248eec811f021c03a824103f201bc974810680df03e4079836f256601bc92580b301720242043c0751b96093c043835f013e023c1e78e870bea37ba04fc07f010e07f49b0807506de4acc2cd806706d62cb49f7406fa56601bc89f408f81c63a0c083406d849e01b2043c07f010e28a412581f9005601d412781c7286a03f4067808f04ee24441429261061a063c16f896302d621740d6408f810e1ee403f81c701fa033c9a88a291c9201d464f824f1a22092c120802b0b3e372c64082f3011e46941848209058a360443981991aa203fc08d800502464e4c3cd873910361c946f7889b18de256a047c07f038e03f406094351a22372c05b8a551472296c37c884f04a229841d283d51d3606b2043c0bb200a37ba036c06d135901d60438d5100ea00ac04f8de91be2118c043891100fe333c047807501c607e46c78f4522f5027e04780750aee021c03f824f01c60e4402981f91dfa24446a88ccf1b1e45ec38b871b156a1cec6d791f326a2238c058819d224e417c120809f279d02c6877916f1bcd023e043808e80eb021c0478074812332ac838408f80fe4baa03ac075011e021c0588d9680eb092c03f81fd0482061c048807507da220405d850b2522065a048c18701a901d60c3807f03fa077c04380b70c0603d43c18f571fba089c11580cb00fe3bf405b80e3199e01d438b87a71bde17940488de081eb02dc30181870096023c125807f03fa04647ab881301e9046605b860301f203cc0ef8fdd0456068c790886f05e63ff45498a7d1f124cc40b48def20e2179405981ac817702ec4af40f5849602dc9098aa126de02ec0d6408f80fe07f40ef8241010e02dc0ff80d110ae03d430182270ece1ef4047804b01e603e404b91f7222e15440b28664811f01fc77e80f71aa237bc68880e31bda37841ed808f015e1c8439187a70e3215943ef902e81ef01fc66740f58482034406ac0b71bde178c52840b180fe093c0c380fb1325021e0438d1101f202c40798071217902c619580d5010e3444086810b05d601fc05840d580560cac085824b010e3444026844f18f2078a043c0a70656042c640405b8056016a037c24f06de021c06a81cd049651f4015910100de03cc07a910b118e050c032817302f20a7458440f5810e0dbc880807f043901be1b78241087a01ba06ac36f010e4404041408786de01fc67284d306de01fc67291a700fe0dbc9598f9901aa310c45292ef11423f3203fc06b00fe2e3c083808701ee0904125815300fe01be6408d9705e65204037407f810e03dc03f815303f601ac12781190a36101c9cc855d1112041c07a9267256501fe043807f270e020e2538de280ff021c0a981fb00d6020c03f824b020e4acc26f889f01ea2d7c291415383ae021c269815303ae021c0fb88a282a7075c125815301ee0cac043824f14a623a449f810d048224dc301816f19020bcc127808703f637b46f485a109824d7c5918e431fd5075e07b80870482046490b8b630a363b720b7d107242e027c6cb4153810e092c0cb4107820e333c043824b0199041e667824b010e3f9a058c0bb016240b428540b7849605bc05b824f1dce23a40838153023a075c1a382411b2e) (ReplayFast.packedGroup 6 0x2438180e7000e39ec9cc802b0af2269443891df127a1a640f387d32192185c4d791d4800f001c00493991cf61c0c03a916106c615ec55f4075800e00249cc8e7b0e0603bc0d5807523ce09243e98116849326bc0fe862910b20cfc05e91a480eb001c00493991cf601d46b841ab800e00249cc8e7b0e06037408bc699127a01d62bd84cd022d001e00493991cf61c0c07780df0c3243141b6841d0ae60ee400382a51f1a07f417190c30fa63da2003c0ef01be18640048e7b06da1524862800700ea13ec18486bc834300241c28b54822f15cc981400781ce001c139811700124e6473d89a505664aaa003c0ef022e039c26681a1219606844c5800700124e640d5877b0d7615cc1f09196835706840049399035615cc8a19197010a02041da8326835700241dd85f08343002473d87cd0af61dec955419d853202720b6c9af01cd045e28c80ee80eb08fc0f38074813b001c03f800900364ccc04e40e1a566030203fc67b001226b403f83d112224984142841b07824a7a03fc0e103c60914004807f01de001c24e811711a22db409fd2e50c65045e0048007135a4e64077801b093a4e8c1258e51218a037c801830d24ce0dec0e590d281c300249cc801b000e038412590c501be499c4888cfd0509038607788d109a6001a060cdcb27224e4c174401b818215cc070801b21620f42070c0c1003642c4488854b24a6043c2b98b9f0036045c8588911021e00240fe83630552079c18a8595122d030600d8117216200242f880ef0b8a03040d089108183002408b801b0be2171407781a10012045c00d90b1027e0c5449e80ef25e6001c06083f51b960674070824503a64e4c267836f1be235446f382bf199d0386004811723be1dec00d8e7b000e4bcc09f8315127a0674189848921c24fac138816d1cce008c070419d8236154a060c01b022e00242f885c5027e1dec8098f850626002473d92652162001c24e8817032a046c65580a71ae603040bb80f10456127c5c5413f8036045c858800923be39ec2f885c501de1dec97982f3000e127412592c303422444124921707f20fd487b92b103960eb4864819d027e06aa124c01b022e42c4003800901de17c42e281a112221dec96182f3093a17546e582490a364c449c982ff17162e444bd8b5884930ffc0538ecf1ae60dda0d0c41b0316283208bc249001213ec08b857b1b9615cc0048e7b27320924142801b0342067492982712726008c1b492b316d1068608b857b0ae609241428f99256606847c393a31b85045e004824923be09cc08b911b22c509ce00484fa822f002473d801b0ef6477c08b8249050a3e644d692b303c62d9c0d0807f22c603247c38bbd014e2cac8128b52849342c400dc249000e006c18882730a564054077427384923e1400d8a531fce3e649598d5d0b1a164415840e1847e0382124c01b01cd0686003849d0012175403f81e316da41ec5b3401b80361ccc0fc926107a1006e399836f000e006c1cb814b9b5e37c46c7892b1bd9006e00d80071b9607f41c58daf1be2333c6c7814b1bb1006e2ad800780361ccc0d083eb06de09240fc8006849307ec0d041f58e66006c9304007a4c236bc6f48df1199e001c6c741a18e660d7400dc0090342006c73d82708037068400d8023001209249cc81f4849308fc529406f879e03ba00dc27300364f040d0819d021e09cc18e81fd00560924203806e84e742c40d08a530342002427d810f033a0c4c65583df001237042cf823f077e50dc9408ac911f2098c8e28bc904cf23c46aa41a180120fac0d0823f064a09cc00d802904ce046c08788990cf61b7427d831306e602741ef81fb070e101e39889b0864b002415481f7228642c449e831509f509ce1f58009034209cc2bc881709f509ce00481a107b209cc8ef832487b3002473d41a187d61ccc004836324e2092c07784fb1cf60f641de81a10af60cfc9798858834306840c78e8d1c3906860d08e1c87d703bc9d280e687c701741b043e186160a921efc911228d0f6e2d0936687b3237411f91ce879b140c7fd409d813a0f3491d43d5849e06e2190c91103a609141bf829c83a707ec109407b842635cc4888d511bd637c46f38ded0ad2203c19086390206208c4148825086a1cf43cc880309aa135c3f28de11a2244ec6f781f71b1e074c2c385a30e9a17642dc855500f63d221e8c24504271dac6f641999982084a017c02f0331002e00591aa80c3002c030426180160982069c00b01a50f3601788ce8793002c85443c78016505a1e2c00b0ea101a601780688783002c21d423b801608ea04ec00b01390efe00592bc875f002c6c243ad801629a21d5c00b1b150d1600583448743002c709437f8016280a02fc00b00bd0df60058d4c86ef002c822437580160f121b9c00b1b190db6017841886d700bc6c04365805e40b21b1c00b21e90d8600590a286b7002c93743578016475a1aac02f1f450d3e01784928683002c8f6433d8016429219ac00b141d0cbe00587da865300bc71e4327805e2542191c02f1b4d0c7600590da863300bc45e42ff8016287a17dc02f20c50be600582fa85e300bc46f42eb805e230216fc02f11dd0b460059248858b00bc461401f805e007a15cc02f11510ace01794208557002c8c142a7805e2272152c00b27790a860058a26851f002c946426f8016)) (q (ReplayFast.packedGroup 6 0xcac03183f7225e042c790809f012e3e1403441239be244bc1958123021605fc0b9813b1dd6060c790413b8eae018c1f6815703f9048e03183f71bd63544234806307da0f3c7928de10d7e048c6f387c509ae1f0a091c0631e4a0fb41fb912f02460bcc1448f211ce2025c14d829720264c42091c0631e4a1afc23483ed07ee127405381231f0a08fc1ad412382f203c40d08c1d1e664e746424115889a0ca204fc09f027600ac1ce850b0056068493c8115030a3c8208ac0770682012c05a803300560d5c0f78afd06c604541a440398072048c39b91548693306c6a88deb08a2379a0f7c17f03de51ba09dc09f0276062c0c681a11e42060c93c822f0eae221c08b413b82760e441a4839a8277372c6a88ccf1bb204ec6f8409f800e44bc06080ef07e60e741fd80530ae62cbc13981610036062c14c843f0ec607e40038f8528ae027c0d881b70a6e1b7415a8c1a889b08745d0894d17090016a4980050f350ffe21982cb07fd11160e285e3048102be057818688832b4c2f180f0830f2acc0748c57030e38447c3830516e20b2462e418797c2061c0748c57010e38443808f8705e608fc590879521a2314221ec225034103a662e899d030e021c9728b21010708fc074400f801e020a051c00f0145002e007800a81e3003c078416b801e05aa11dc00f047510ee0078b228873003c76d4435801e3b9a219c00f1875109e00789b28837003c48c4345801e0d1220cc00f0be50df6007837c882f003c58b4373801e0dca1b1c00f06c510560078b7486b7003c1ad4357801e0d5a1a0c00f06810cf6007833c881f003ca3e440d801e43ea203c00f12390ffe0078c2a87f3003c4da43f5801e23a21f5c00f19d50f86007936887bf003c65343d3801e49fa1e8c00f18e909060078240878f003c5a643c5801e2a221dfc00f17d90eee0078af68773003c52643ad801e2e021d1c00f190d0dee0078ac286ef003c5734375801e2b820b7c00f02dd054e007815286db003c531436b801e30a21b4c00f17390d760078ad6869b003c53b4333801e2ce2079c00f01e5038e00780e2865b003c5864329801e2e92193c00f16650c960078ade8647003c5814311801e32d217fc00f15390bee0078c7a85d3003c57442e3801e32ea16fc00f172d0afe00781c515d22bac572840f14a1093e12782ae8553372c87c9392854b0f4c75242699e3e382a058c0b101a1092e0a28ea2816f404c05b4249976a0e0c68a421185f23a8c2458fcc83eb36fc0a8821483df02d41b541ed819a01fa004c07f01de001c004912f07ea15eca128f85049607a60a0816107b2001c0e592b1032a432416e41d9a7de4c6411e41ab805609cc1e141578726011c1e2836109d61ea49e1414f88d636ea09ccb590272102400d800f16c22d942f1867b25923b3209cc00f16c207b4122814f16a616840d58a5514a606ec03984c522da2d6c09c81e921ba07643a1883502ae219422b8b5883b3003c0ec8b6083d3003c5b087d103b320647888b64835709140078b6103da2bbc4588a54829f003c5ab8a530496028e30c80df03ce43247999433054a053c0518d6d135e06ac2d992788357076413483228343003c125419d89f248420c4c2d1219d05b62b88672816f02dc1a640b983420272033c067017103ee00480fa82c300248ef414180124bca098c05d078d04ae0d7890c81cf00249cc40db84ee07d206bc007242e3702060cf5d000d02965dd829c813f16c41d6409d9b82001a00ec847151e00742d08a9e803b0074423861d15422a3c54a8a9f0972198476087151d79007600e90891532211c5478a95153e168404e852b1542141c3308ec300a63b1a04ed015003b211c5478a95035a0cb455085e1013a2a7c330809f039614dc6e5801d222a3b3204fc5110a56528400e8ec6813b2a540d68aa10bc2211c547832d153e12e49138dcb222a3afa03acdcb20fa3ad42298cec800f027400480070612059482b857909f6039a003c09d001201d4125830b24161b6c36e81c91cf6001c0779157013e0fcc1fd80bd016a404ca57824d08820dd424b409f801239ec04e80750496455c185920b0dba07240038375013e52bc77a8333252d027e04e800900ea092c1858e7b01de14648ab800909f602740038fbb013e0a5203ac23f013a001c03a916d001239ec8ab8fba80eb001c004916d00ea39ec04e8189031e029411792031e8e0a62052c0ef00ea0fd41f7818f07f6001c06081b702820ca4052816d1089030603a818f000e00248b68e7b1d4e036c06b80e706de04ac0fd80ef07ea027413b915705be0302095c0751d4e0024003916d09fa17541ab859f11d224fc735826e80eb08fc0778007013a06ac073800904224bcc9cc82fb0be2171403a81311cf62c6c04e80ef04ee0f3c0b08441262203fc166819d005637ac6e5835f025635420b0c00722da0274077816107fe262c05e88fb051a045a0b0c09d00120584146887a826304bc153813110b207dc0f481f907460dac1fc80a480eb0024003809d042217c42e280ef1a0a0dd4185870322da24f42428c1b03de22ac03a42118af2001c2bd809d001213ec185916d022d06ae00491df0af6084208bcdcb1bd634ac60d4007800e0272041cae905fa2a22003c0091cf6001a03acd05053a07bc3b14007a2ae020c0038009061613ea003c0090496) (ReplayFast.packedGroup 6 0xbcc18383c70d5a054c07888bb0489018e060821d018201bc37b80b900c6028418982f3000e0c1c5a8823f15f6180c0638795206e419c3b78b9b014e149c5bd816709fa0ed4073819481830284183806f05e6030484b80fb026e2d2207dc23f0141030605c806f05e6178c0508307044e1ab44b7822a8173028403781c300af054c183821d00ae08fc0eb406381420bcc037806302a605a43008307043a089c3568cc70a1a08aa031c0b900de0bcc0608063170a425c5be406380de030437b81c30c0203243b78063014e03ec20b8a591fd103ee037816701420c4c0038519032a039c1d287bb0a26178c074c06f14ce130c12240e789ea16ac202406381820284183806f0386136c5a8903700c50306050830700de0bcc1e383ad0652030428680f081831bb406486ad0386149c85790190fce085c7ab9059047e0eea05cc06f03860284179830701720f1c1d682df06521ab40af80c90dda43b428190df0fce42bc10b90b2817301bc05c8b85079a2dfa05cc6010182207405c92131735030603786f703861fbc0bb852681730324300806f0dee070c3be881d24263cfc31288e111ca2d442ef85db02be1ac48118f3d0ff6085c31e8583022a06743a285450d3611dc151868c81430bcc0378139216a1e2c3f789bd0fea01ba04dc0e91066299a03ac50d0636299a037cfc300de01d45d0836903be20b47f2881316963d5c90581651f061b6c4ff407580ea0c1c5a5407586d201d45d04095847e04e2040c2cb048901d67f2806f847e2bd2036c307288101a618781a080c708fc57d40579fca089a02ac1c103b9013633d92c91dc500fe0778ec4807724845e79092803f007c734403580363b2c01a8d511d1237c201ac01b1bd1008e08084368037006c1e7838d07260e5c1b780231b96007c6ec8cc906be161477f8213009a0562011c3971bd9006e07783931b96007c688803f071a0e5c1b784e903ee006c19b8793100637b46ec8d8f009a1dac887401b87260e341e7801b1b2e3c84a0d871080370f3c73f8f4b012e3cda004c00900363414139401b813a002400d912f0af605848b1401b800e00247c3807f003606ac95980cc803701fc004887f0036001c7c380cc8037001c0048f87003615ec3f081610342039c0a08f3303b1006e073807f003649041db401b81ce0f6400380091f0e068479982b3053a04c494f4009800e002446880ee801306840048d0500363ccc05180b901de0fbc08b401b80360684011832b225e15ec07d810b03d1008e0118007001203041b7916101de00ec28d80348077007c0fe4035803609dc6e58d11007e052c1098df11bda0a2c0a785408047002404e81a1044a014c1c881fb03f20e2c6e5806f199e37c46c78dc71bb100261e18d0500460684073800903ee035c7c69241256607b2004c07f013a008c0d08009019a4acc722848300ea35fa011c09d03420f0c93c825923ce0b6c29984cf07823734589401f806a00ec1c68dd90046014c009835f1b960dbc040801f03ee363c02683cf01de37bc1b3813b07ba0ae46a880ff231a05ec3b88ee0809b014c6f685851dfe0cdc3c887070e9e20e402a893108e636bc14f82bd05863bdc6a8937f1bce046c8b8403b9bd200ec0fd8d511bda1a94031403b813a3c0412f4035874207dc6c78023005637b401d8d512722026c6f48069009a35440fb8d8f00760cac011802b1bda010c6ec803501120c7402b806d08ce3b842698deb0c8e14b4224406d8d0e0b0c553403b80da008a01ad2b300a62eba00fc03b199e02040fb8d8f1bb200ec6678023272200d40c5801f016a3414130401f803e23fc6f38daf04f21db2026c023009a372c08f93910b3e4acc6ec8585012a37bc1af85a71dfe201c1b383dd0f320ce477094870ee202847fa409580de3bfa031c11f009a372c9c8859f08c237cc61e87970f261f54401809500c6443c6ec4095898e001a031c15100ba01346e584610b3e37cc1af806306ce0442031c2f705710136011912f00262bf46f784991bd237ac22e804d222237ac6f08de907123764756880100c63eb46f3406387ae10c2026d43f004701346e583af004607ec6f68df1009a372c0918de90d3a3544231912f1bde15a46f08095071237647568801100a1f043ff913100c636bc0c88deb0d7e1f1429e8de704ee1eaa04ac023064101360fd8ded065601341b792af00d30174a2e404d804635446f8846b03f637b40e9939112221502011cdf1009a0cac03480951bd204340118361013a37bc081838f1bda1a74088813b831a0f72088c1631c99040e19581fb0731008e0118102821b0dbc1f18bae820702546f48df1293605fc0b9800704a637bc05a86a10865025602181031bce0444884817f02e6062c1298331090e0252081c1311bb201a46f8863902fe05cc0c58f79050a0d841b783971bda084c4a04069809a37c42328068809b37c46e5804d021604348978123072a0e242b68de91bda376434e8ead100a1ffc142853d08b601a60c68dea80c736f46738e9880730644688401380d2048c928836f00963b94883857d1aa2333c6ec80130cfa36bc0808607029a00e2009c123005637b40318f2507da37842dd804b1dca37648838ccf1aa249441b783cf1b7a053414187df00721c5c009810102061e9c1d88daf2516379a034c12324a2012c77291070afa))) (q (q (ReplayFast.packedGroup 6 0x20f40f3803a807301f437885e5005a00e403f8a8d00aa43fc3b0908e80ff025401c806115c900e62f280610072013403f823f149501fe0168fe5105a2a1c409904b02b501361e780ef1f0e145c185804d150500e6030803915ba1c0411f8a491fca00c45424039879e03bc03e85e5005a02b40308509047e01fc3ec803f0072394a03fc6ab0de2179452586031fca3e048358a8706061a2c00a82b714e901f6030807d047e2a2c04a8ae280fb2bac0168a9f03820c043538ad080c72b3435140618bca147c0038dee805b018c00a802d020e03dc02b8242805b00b404080630cf6090c00a81c501ee198c380807d04821bac80a80ef035a178428886c71dc6145c0658411038e211c07e806105d900b604080630cf600540e280f70cc6090403f8f850a3600b40d6408180c6020203ec1c50d5a076c03e8095860e3e1a031c1c5012a0684137916d00c502560e280f706160904222823f0252180c7c38107048612d428691dc80c7018c121408386020952040c0f7012a0052031c44501fa01f40ed86ad00c6090437580f70cc21a243648841107620c43fc88650c02180c1378181038e028c094407d851e09bc184806f86c62512031c30101a9015e333805700c601bc21f827704f62af2037c06300ae12d428f84cd023e09dc33d8be480c7018c03e931104ee20dc03780830fd61f24211867b00ae047c25a851f0cce020457f84fd0a32026c23640818cce12d402b82770cf6018c03780830fd601f498887c908460284236850d0101028628f811f1f8a026c28c8ec68137001c0d68ec71d9a1394152407d857a3cbc03e406384ee19ec02b811f0a3e018c15e807c810712d40e193d30cb60ba203ec0f9069a29ec28692cc80c7438478784d300360e141c582a880af12d4333805700c60cbc41787eb0fce1f243db8471057a108c03e8083012b0b1c06a40838a3e0b1c53582ff0d2e051c8708f0f0696134c9089345152502061638aa080fb12d428f84cd0cce09dc33d8ec080c7018c037c1c500ae199c25a86f3048214843f487ed1022206478440638cce12d402b81c3105e1fac15e806300de0d32031c057259a018a037c7c908e2108c13b867b1af6136428f8ec71d82134c2668697028e438483a9345047e0f22031c667096a015c0e1882f0fd61f242388423057a1f9c3db82770cf635ec28f8a7b1d8e063c03184cd0471018e7878697028e43842699345158d015e25a850d038a0ba41638aa125ca015611f8a50809b1444026401580ae04e400a82450e02002446890d100de015454a8415171203c45c880630d561bc4a088b870d1241ac3018ac080ab005402b813911a24b4c12280550cc20ca453386f1037608fc20b8ba315f501be00a80570272234433d84171d99018e02b8139048a01545b480f111622b0202bc057061e018c52980a30341018e031806f0102296a037c06f00aa01f42f1841280fb0914187840c80df0c04031c08114cd015e12280570596299a02bc05700aa386c2d089e480af0154043836d00e60ca420d82ad0775015602a8015043a08ac2888119202a1c04147405580aa015c7c3801480ab054c10e81390bc60c0435181bd00a90056037801500c604e403e8329201a03c203ec01506d9018e00a836d048a01bc11f801502a60eec06381c324c61fb439680ed014e018c03ac0071c4d005600a807d00de01d420c821d03861bdc533809b20761304833821926b2025457d407580fa01bc10e81c30dee01d47bb906715f61fcc3c687ed0e5a2e4400a8a67096e020c5cd80a1170a4f448628b930696109423d40a1843a0b6485a8094810701f410e80152616018c0378007010501d603e8b91043a0054985806f03861bdc031800702ee299c03a84b720ce2bec041d003170a04543dd80a7074a028200ac06f00fa08740e1801501064b948488afb170a24ec8018176810701f40744015802a01bc07381c30dee3ddc83382450182020c578401580de039c7bb88910c0217ec36a86d703861bdc833801500fa03ec37b8afb170a2dec80193d1218a037c5cd8b93069610745c183a5034a138a07dc06f01ce224430081c30dee3ddc833807d15f62e149e884aa81cf01f410e401580fa01bc00a821c818312fc1ed40158dee070c7bb88911cd602b478387eb0fce1fa43f990670dae1b5430085ff0bfa42bc3bc87d70eba1ecc0d381a90186031400183e507ce0c7c1c0856b01f6039c27083b312921ec43d780c10e92095c35780150c81039e18f80e7076625243d387af0f221d24216833881f7075410f40e7885e1e4419c842b08521c3a00ac56b07020c7c07380c1043e075416a801501f60ecc3d687a70ffe1e440b687a3021103ee270842f104605b2073c7b110560ecc0b684e081831d6c05cc203043d01f62f1806f00c6001c03e8e5306020bf409c80b9044e072406080e7037e0772073d2a721223c147f487eb02d2075c36b87cf218a037c9e8834b21a604d40f040c180de077425b822a80fb01bc03e81e303ba178c37b81bf106613043f98f050f1a075c7be80948173001c03780630bc6394c37b81c30cf61b147668f7720ce08fc965407d8bc6018c03780071ca60c0409c824511d602e406086c300f90306037824511d6168409f40b9848a01bc0e184cb1cd64b2480d40a18a32059c073819a80c7018c03780a10652) (ReplayFast.packedGroup 6 0x3ccc033406d801a04144b888d50fbe1c6c6d7873b1bb9018e1668063034208b424740639ee201860318061045a068418388f280c7003403a4061800e017e6cb800d80c6017c00640338752484a006c009034208cc0fb806300da0184019802b004e01bc751800d12523aa2006c1911ba6062c0cc821119c637ac6e58dc91aa2119c006406f80c60184013927480db01b40308033005623d2036c0330cf607dc019802b00da0d5c1be8061004e2134066406d8616018e036803723fe00cc036805503ee00ac0308f87000e374c696821500de0f3c6128063029a1f74045879a80e30a4c13f801480df01b40fb8f87000e015410a806f184901b60198d0500d9018e6128d2d0702308c93d4061a25e018c030806d834208b4790406180c60184009803315fa44bc01b823f222e09940fa8da3042a117454140638066481401980130056018c7b8806d03ee01c42de8f2f03a101c62be8013227e4082036c23f00c7012c019802b004e06841a0836303ee475440f804b00260e7c12d8185016a0942030d12f00aa0684116825e806701840128055034208b4019912f1e4100ce030802500aa07dc0fc835706c60d04013802500aa05fc0c68071006603bc6e48a4080c307dc0fc802700c606841be834106c60d5c0f5822d03160644751804f0226018436d806d002600cc077804f0ba615fc97187631b920a02019c0bd016a00ca036c171009600cc05a808280c70c2c02b404f8532351400a402780c601b4013800707e60fbc3f08f85068207dc02781cb05d5009e0fb806300f20fb46e5806300f20fc4013807d08ce37aa03ec06d1aa1009e0368d5100c601e41f681f91ba60f3c0368199253e003619d879b0e7e333c0a68027001a049202fc30b00bd01e642b8d9680db215c004825f1b2d018e031806d0dbe0df49ea867a80db01e40fb8063005601b4389835680db01f403c81f700c601b404c82ab03163a8c03f83630102020e3988002810304ac2da8d95083d01fe03c871300c501f603c81f701de215c0c8818f1ede000a03cc1f701de215c6128d07013202fc024821500df0534001406380da07e404c80bf00920aaca0d8857004a06440c2806f06fa0d8c1ab806100c61b6c00a93cf0532449c7a39229223901be0368099017e0124012830b007d018e04c80bf00920aac0c8806280db215c0778d9680c709dc6a2827114120f2a030c0a5002a21446a24003800606b202fc67b00af015401f40398072015602a80150316015c087867b1b51015e02a91f88017178c0054055809200dc0e4830b241648840b9812f0dba1b6c003823f00aa06dc049831904a621dc1b2805f00ee3eec7c985590a96194c1aa8ac9099a164a02ad11702e601240dc8055049a2b242668de880ab001c0c680b5013202dc6d1404d8dd6178c7a04037860e00da01fc911002900de11f816500621b6c17791f70dba00dc15b8ef9002a3fd40c18ce6806f059401886db05de08fc8fb85590a921544a408f87000e02ec0e493f1006e08fc0b280310db60bbc8fb918d004900de0c68049006e465492982d1089e0ff201cc67b004b339c00ec29d0029003e00e82e9004a0dd40078f6505fd003e0e482e9004a0dd4376802d038600740788003035a0ddc41780570cc21f9c3f480151eae20441858039001e0c5c11f86db07724f3c06381ff04521b540478cb0807303c41bb8057002a0c2c330802d03862cf435586ad064a0f1428c806d15fe0d0c7304025800606b44688003003a0ba4078802d08720bfc45683010f161e143de8811004a0c94355870d06ed009618081ad0a3603c4016908906f603241bb87c70e1a0f1436a903f2001007617480f10a0e0c940b3850d06ea13f400181ad06ee00749d290151f0a132436e86db05fe13dc21f83e106c60ac200ec003035a0ba4078850d06ea141c1929089003a1c0404a853527aa133c00a88b5084d00760788377005a000c0d682e90a1a0dd4283832521120dec37480c902ce13f417f8301204a0b04053834d203a360c1b190a724be0b1c00a400380060ba40168003003a0dd40e180ad0106143c17f80c7047e0ee200ec00306ee0ba42f3802d015a007402683250a121aac54186611962210442187cf0f021ed4012835d258a021c42392ad06f5009634484a3074d0076001837705d2179c016843905fe22b4180878510221b3c078400380c200b405685e500fa1bc401c803f00aa000c550801d151e16840128f10803b00b403080ad0bca01f401c803f00062a8402a86f1003a484c012ca95102a204440e87b50a2219849f083e515320e9459f401d805a018405685e500fa00e401f800300aa072c1e78165034217ec3008a9301be00740dc8d11004a0aac051814880070b4c0d082250de200b403187891032188c31085fd0b42000a031d3b10cb20bcc01d806f18f1000e0e0878b0f0a1cbc3ae80eb01da000c06180c500f21c5c3ac80b880ab179419a8a9b15ca0c04031403f80c201f401c81a105ea015437885e5005a02b401f833504462a6a01fc03f005a02b42f28039034201f417a805506c6072c17a83cf01de34447298191061a3b1429b92950a22142436d852924522b2a01fc02d0bca01f401c82f503420f3c0778055015a306c6888e530a22064401f40558de217940168aa1151a07047f693b11fd61e0c36a85fb0ef2)) (q (ReplayFast.packedGroup 6 0x9c0c5920d05b6013a013c0110056005c013844f00820052013c0110b9607ec009806f000a009c11e81b50362297412340278022172c0fd8017002601bc11b8247236e092c7224011802e0dfc009806f19ca004c03783af004e3ccc03180110096005c117809712663a8a013c37f002f004c0068017004e00c402380430112017402c82f900b63eb424a93a503a1016e0068013002e00c402380430112017443e806e808f00242258d14806301bc00980170062339201dc5e3007500c60378013002e009c9288009169e00241244027802e004c765800c802f004c00680090056005c68a86a11959005e006806f002607ec00b822f00560094013840f030600c44439253089e091a00bc02b00123bcc6f840138012005c023801300e200ac14e82a702fe133c79a814510ea3c82009c005047e011c00b837f00ee0644184818b0026013c4698126808f005c0238071000a0dfc0fe4047802a016c00bc017008e0054032802b001a25d4207823f00ce4984118800505b635dc1074067802a002465686671c39011e0048e27002e0034032823f093a01bc004822f008e1d5c03990c51d264c4c52089bf00cd01ce0328d0f19f9011e03289750056103c0fd806f009e4a1c1078019005209d402393cb19f50196032801680e301940048f2080df08fc06c4067a53224fc1fa826f21c6168478e803a80cb017c032806700de0e8411f807280df019c18e806500e20b9c11f807300865034037818880e700340048005169e065c2d083f5128a10d2037c22f00ce019403882e5004a192418e8259046201bc03990c523a613cc63584d30a5e472a039c4d3218a0dc2037d10700de134c295901480df00241fe406780ca0964002820f0ab2019c038831d176e09d2033c0090742389a032c4d300ca0c2416d8015078219ec6a24065847e0c741bf81cb04b208c41178d37041e0c342a885490ab209dc0328253058a06e42958449068e499c64580e080cb0c341bf81cb001200140d9817502fa14dc36e82b508060b74a1d800302d6225a026c0cf0bc605ba019c0091a1a08646ea4031845e0192013c2951b520052006c03100660034013804d00e6034418080f4809b2a7c1808aea804f00240138033001a0d140268e5280cb05fc79a806510e900360068cce804f009c033803105e60034019800919ea01bc03a80f306d60b3c17140758bc630b481480f480df0e8c2f18c8880db0c2400a4067806200cc1798345004e019c068802d039a06f4300804d1fd5019e0398a9f20522b12013c0310342009c8624063801237b46678d9707020e0c6e580131bd101362f1843b00e603d2013c0310342003400281fd12ea011c2cf803304de009c0398cce808f00149388e451f9a00848d88142804f09bc1fa82f3153e070421d84ba802f00246cb400d83f600cc00680472566018c0198031001a005c022804700ce06840268309000a3e3416d802680cf096418e81fb25660684002830d009a3e3410785510a92156468b927104ea19dc017404d86963e641fa803b04de0134473400d80c60dfc12c831d05e607ec01881a10066002400280890f96017402c90eb1d4e019c027824f0cae03948558a5306120cf469b901307ea00ec47386010019019e04480630062019c036830914a501b602e8063063a0bcc0188033000a09d419e91270c9a3cc405883f504de40a4473406781120164031803103420c743e58ea721d609640fd800524e20ad413586e10dca08f436691b52026110c03d40638066001403083a1004a01c4031945d05f22b6418e864904ea059433884b280c737a4030945d00ba07ec0198013256501860048e26806308fc019803100c201b4031806716762cd452786eb207501b605380330062018403180ab0152019c59d8b351192233452786eb0bc6070c17084c103e23e6c3f38fe9023e069c06287790daa1d1c58782fd05ae425c080827b0e69019e0198063018e019c03981bb213e32e437b8f9a80cf2b8c25992e480c7068c08e80f5005a178c73e4061862203cc19980c7080e3e6c00740318e0200cc018806100c62bac59d80f517de080403981bb0ee90186380803101e6003c1998345077e06ec100806111ee0e8a030c70100620efc1998201068a073c0049015084210cc0308ce080c73e1c18580150e0200c47c2826d11a213f433d8003024219bc5f44033810e00cc0c381970e0200c45ef823f163e4d9430d40619f0e1c04185803100c10146027800904d2001466c8d931ab2382c028814d18fa115c7aa8df680c300541e0831d04d247440cf405f800a07f2019cc4918aa04b40e1895512a6021c05781870a1a39ac7ff84cb0bfe17f42b4865d208100365f58032800b0024002865700be018c03a804e800b0014030800d1b2e3414002800d1a350186030800d045a018c0d08f8700ce005433d86ee800b001403a806d00dd01d6030822d04da0682037c00d08161244683406d9a0a37c2002cdf1000a01b4031c061045a018c7c381a080db003468283531a0d018e03382db11e6473a002c6070009009e33d804e800b01c400a806700c6013c0fb802b1a0a00340138f4b0009019e11681a1060a23ca002cdd3001a0de47d28f6f000a467a031c071002a0b3403181a1060a23cc247406380c60184166800d009e07dc774802b004e08b41bc8f6f00da) (q (ReplayFast.packedGroup 6 0xc006836f000a001c0a88d59003e0154713401f9ab2008c01a8060803b00646f4401b80060014003804d0346009c6ff82a124e20b0c09e40178006006401b8003004e005c00d84b7098606ec00281fd00d60fac84f8ca48037000c00b8027037600140fe806b0036007403b8055008d0076188909f1971006e0258002802f000c003804b002b000c02980728007000c00a8025005607ec0fc801901b601bc01085e300350056001803101b6010c00b806f002a006e0388904802b178c1818dc48007001421e801500520274001801b004a00ac02c8020802b001c0218003087a0014018801b0056009401085af0b6600ec020804f003e0f3c034801d002a00bc0bf81730092015c1ea402f9a2a2ed40198e150325005600a8e268043364c6ff8cd91baa0d64705401f8b5e16cc012836f009e01a400f8035028600ba00fc2210e6201b422080508037017c001c0430036008403c805b007637fc0018151274a35645208045003d016e03c8043004207ec00b801b03ee10f4033805b00c626bc032859301662a5c9d283010082371203cc043004201e401d8dee80f3010c00d81f703f6008400b843d00ce016c03189af00ca2b242c940759f3e01d203bc1510d4a355a010c01b013900561b28014802300440104027844a009a014c029004101d611282be805f00bc00a4073844a0992038c27718f101be13b843480d335c40104067a2da0082032c2070041018e4a2801480b71f4c00a4057802a0a9c010404f80424a5400a403d84ee098a01ac28b0029008e1488014802f005c02f808503ee294c01183bd0265008e02f80170cf600d200bc05f010a07dc0d0836f00ae008c14582910afe018400b803a8047013c6e98277010a006c1b78035051a008c01d829f22da1f4c12782af05621f2c1028207035e1b7437290c9241a259401e8ac9088e36c46aa863f1ee9013e00d836f00b60a2c1488ecb00c2013c21940619c0e3b346d7892b1b25016e6e9827700360dbc01a828d004601669d28040807700ec1fa40239bfe36bc6ea80231ab1015e02f801b065637a46f6827d1aa237bc35281510875000e9d28002806700cc6de404589d60cac06b804504fa0982027c01b274900e611f8026806f08fc010402780ba003c016830f0042009c97280371e4e2baa01bc02d001e008437b803920ce3ddc187847c804f00140078603005a000c5728ae30dd6178c027927114ea1a2c0138a87006e24b428c8a8315ba198435587fd27c1013e0078ae50bc61bac016800315aa1a240138a87006e24b428c8a831f6a2b743309068807f10041e84021804201740d040218342008402b803e8043013c0348b19004201641818015056e00fc58082c31495016602c86cb00d22c6419380070bc6004c72d9083007d01660348b19060e008201fc03f1669013e59b803f80b2016a010c021009e00fc01683b9149629440e185e30d961ab417e896e807f008446880028043004c010803f1ee22cda01fc05700b5008601f805d166a013c17e80610bc60014003801300420c2c72d84a9058649c4580402180422cd2030c03f064d013e1968b0f162201645858a3d034200243ec85e300261b2c25e804f1cb501760098f7080b700fc59d405980ae00fc58e82cb14a1015e01f851f000e1b2c25a801314a2013c02b93d505861b7436d8b072282099202bc6cb0cf608e2027c30b0041012e1858014807f147c003803f01c604742f181a10096013c009830b1cb60bf411a8053806e3452027c03f023a068402580e30bc6147c00380150cc6004c984404b898600b201fc03f03420ccc00985e30436147c0038ebe807f068401f851f000e0ee426182c9002a0c2c002801305860c8c06e8264807f070c36586610a1a178c2654039838606fc0164025807e0e4402b8387005600e40258025009e0c2c0ae80151592099a01cc039009700fc1c881f9005602740258052807300fc1c383ab07220e540fc802b00ae15dc1958025009e020c19f8039002a0c247aa8de915920bc4103834e80af00fc1c88577072a4e940018fd30e61014e2e48e26807f00ac01f800d0ba237a201fc4d300a619d401f825d00a619d40128011034208ec38086d31f0a083428a85ee80970cac2278015007300e414240198032004c021c011034100e6085891080630684014c0110033004c0d082250012006c00c838b072200ac862809f1eda00a401c803080830ffc0014039800a372c6c791871bb100c600d8cce8053002471d40278c061bac3568769211d008616480148027004c01080608027001418380270052004c105820912ea09640fe402986160c1c013831503921c1400a8005003608fc03b820909b23512013c23f0e260c2c00a8307062a00840e48009000a0fa423c840b06e60a1c2048379206242748f0829f0a96009c1b7801b06a207f41c588d4804f00141e0858b03f9008611f8029002a01540028027007200841bf4029806e445c004830b1e41009e02a800500ee367c02b4021803601dc48840198036017a00bc1f3049e4a546b84011802637a4008800503fa01bc6f9800d0d4a1a848888e0880230044009800d001200ac00b840b0d424e2a00bc0170cea07ec009926900dd005e00b89750056103c0fd801300de001402782db041e0064010802904ea49c49e58eb28023005c00889750056) (ReplayFast.packedGroup 4 0x4001800d01e5000e006800300263dc40018013000a006c2f1800101e900160038001005a00f4000800524e20a82000c00300263dc4003800b00120004171400980120036003800b8592002a004c003000e00dc01382bb000600dc0138001000a32e45e992e524e2435a000c00100ba000a000c011002e000c01b80c70022003c0dd800d0002023418840018006003c0098009000a00040fe8731004a015417d8481235a10140c783eb00290006001800f0026001400381fb057600041ef927107a500061b78d911bfa14ec2c388010e9e079449880011bb6232c1c48dce8023000c01b80030026178c00581bb0036055484f400d80060174008800d002f005c0034011803200340088091116201d200cc00d000e005c25985e30032006e0048dfe802f0b24007400b8072000a003c003000e012c7c340078006001c01b80170b3e009401581fb03f2006400e80210036101c013801f0016034a00dc0070042006c026401f8006001c39880550b5a07fc1f586031e51006e00180270006001c39880550b5a07fc8d6801b07f20fac00386031f063d5c409803f0c3d006e00383111972178c0104017800600dc00c80170036007400f84c3004d007e001801b004e12dc07881790bc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31003 : (runProg 6 (evenMask 217) (s31003,get4 s31003 0) p31003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h28 h40 h76 h78 h82 h84 h86 h88 h92 h104 h106 h124 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have good : Claims4 f s31003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1025 22),(R Z4825 u126 126),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z1973 u104 104),(R Z5716 u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z7286 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4078 u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1298,(R Z4993 u76 76),Z1298,Z1298⟩,⟨(R Z2214 u47 47),(R Z5819 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R (R Z3017 u106 106) u124 124) u126 126),Z7759,(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R (R Z3017 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4458,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u22 Z1515 22),Z5439,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2350,Z6895,Z2350,Z2350⟩,(R u127 Z3300 127)⟩,⟨⟨(R u78 Z709 78),(R Z4646 u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1834,Z5563,Z1834,Z1834⟩,⟨(R u49 Z2595 49),Z7162,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4885 u106 106),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R Z2029 u111 111),Z5743,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7440,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z4318,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u28 Z1343 28),(R (R Z5011 u76 76) u126 126),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2244,(R (R Z5850 u106 106) u124 124),Z2244,Z2244⟩,⟨(R u28 Z3087 28),(R (R Z7799 u40 40) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z475,Z4504,Z475,Z475⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5472 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2475 u40 40) u47 47),Z6970,(R (R Z2475 u40 40) u47 47),(R (R Z2475 u40 40) u47 47)⟩,Z3372⟩,⟨⟨(R u15 Z727 15),Z4696,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1869 u104 104),(R Z5583 u126 126),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2664,(R (R Z7197 u18 18) u82 82),Z2664,Z2664⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4956 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5766 u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2935,Z7691,Z2935,Z2935⟩⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨(R u28 Z1401 28),(R (R Z5028 u76 76) u126 126),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2260,(R (R Z6731 u18 18) u82 82),Z2260,Z2260⟩,⟨Z3195,(R (R Z7826 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),Z4540,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1759 u106 106),Z5517,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2515 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨(R u15 Z766 15),(R (R Z4732 u124 124) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1912,(R Z5615 u124 124),Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R (R Z7244 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1264,(R Z4975 u76 76),Z1264,Z1264⟩,⟨Z2151,(R Z5796 u106 106),Z2151,Z2151⟩,⟨Z2977,Z7729,Z2977,Z2977⟩⟩,⟨⟨Z349,(R Z4417 u126 126),Z349,Z349⟩,⟨Z1481,(R Z5051 u76 76),Z1481,Z1481⟩,⟨(R Z2318 u47 47),Z6791,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3253 127),Z7848,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4604,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1809,Z5539,Z1809,Z1809⟩,⟨(R u113 Z2538 113),Z7080,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨(R Z938 u20 20),Z4799,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1943,(R Z5671 u126 126),Z1943,Z1943⟩,⟨Z2767,(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),Z2767,Z2767⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3800,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1070 u86 86),(R Z4836 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,Z5721,Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R (R Z7291 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4092 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1307,(R Z4999 u76 76),Z1307,Z1307⟩,⟨Z2223,(R (R Z5837 u124 124) u126 126),Z2223,Z2223⟩,⟨(R u63 Z3024 63),Z7765,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z429,(R Z4466 u126 126),Z429,Z429⟩,⟨(R u78 Z1532 78),(R Z5447 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2356,(R (R Z6904 u18 18) u82 82),Z2356,Z2356⟩,Z3319⟩,⟨⟨(R u78 Z713 78),(R Z4660 u106 106),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1848,(R Z5567 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2610 49),Z7171,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3848,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4892 u124 124),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2089,(R Z5750 u124 124),Z2089,Z2089⟩,⟨Z2886,Z7477,Z2886,Z2886⟩⟩,⟨⟨(R u22 Z250 22),Z4326,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1382,(R Z5015 u76 76),Z1382,Z1382⟩,⟨Z2248,(R Z5858 u124 124),Z2248,Z2248⟩,⟨Z3124,Z7811,Z3124,Z3124⟩⟩,⟨⟨Z483,(R Z4512 u126 126),Z483,Z483⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5491 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2479 u40 40) u47 47),(R (R Z6994 u40 40) u104 104),(R (R Z2479 u40 40) u47 47),(R (R Z2479 u40 40) u47 47)⟩,Z3392⟩,⟨⟨(R u15 Z735 15),(R Z4706 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1874,Z5587,Z1874,Z1874⟩,⟨(R Z2672 u20 20),(R (R Z7216 u18 18) u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1218 88),(R Z4961 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2139,(R (R Z5772 u106 106) u124 124),Z2139,Z2139⟩,⟨(R u113 Z2947 113),Z7708,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4361 u124 124),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1410 28),(R (R Z5036 u76 76) u106 106),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2273,(R (R Z6754 u18 18) u82 82),Z2273,Z2273⟩,⟨Z3199,(R (R Z7830 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z562 u76 76),(R Z4548 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1763 u106 106),(R Z5525 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2526 113),Z7030,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3464⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4739 u76 76),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1920,(R Z5634 u106 106),Z1920,Z1920⟩,⟨(R u113 Z2738 113),(R (R Z7249 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3710⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,⟨Z1274,(R Z4979 u76 76),Z1274,Z1274⟩,⟨Z2155,(R (R Z5800 u106 106) u124 124),Z2155,Z2155⟩,⟨Z2984,(R (R Z7741 u40 40) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R Z375 u40 40),Z4424,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1494 u95 95),(R (R Z5055 u76 76) u126 126),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2328,(R (R Z6849 u40 40) u104 104),Z2328,Z2328⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z656 79),(R Z4618 u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1814,(R Z5544 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2543 49),Z7131,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3543⟩,⟨⟨(R u84 Z949 84),(R Z4811 u124 124),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1955,(R (R Z5691 u106 106) u124 124),Z1955,Z1955⟩,⟨Z2774,(R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104),Z2774,Z2774⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1075,(R Z4857 u124 124),Z1075,Z1075⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5730 u124 124),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z2846 127),Z7344,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4104 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1333,(R Z5003 u76 76),Z1333,Z1333⟩,⟨Z2235,(R (R Z5842 u106 106) u126 126),Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R (R Z7777 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4478,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5453 u126 126),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨Z2365,(R (R (R (R Z6910 u18 18) u40 40) u82 82) u104 104),Z2365,Z2365⟩,Z3326⟩,⟨⟨(R u78 Z717 78),(R (R Z4672 u106 106) u126 126),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1858,(R (R Z5571 u106 106) u126 126),Z1858,Z1858⟩,⟨(R u113 Z2624 113),(R (R Z7183 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1159 88),(R Z4899 u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2105,(R Z5754 u106 106),Z2105,Z2105⟩,⟨(R u88 Z2900 88),(R (R Z7605 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u78 Z275 78),Z4338,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5019 u76 76) u124 124),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2252,(R Z5865 u126 126),Z2252,Z2252⟩,⟨(R u63 Z3140 63),(R (R Z7818 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u78 Z502 78),Z4524,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1730,(R Z5497 u124 124),Z1730,Z1730⟩,⟨(R (R Z2501 u104 104) u111 111),Z7000,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,Z3399⟩,⟨⟨(R u79 Z744 79),(R Z4716 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,Z5600,Z1896,Z1896⟩,⟨(R u84 Z2686 84),(R (R Z7222 u18 18) u82 82),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1228 88),(R (R Z4965 u76 76) u126 126),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2143,(R Z5782 u126 126),Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R (R Z7715 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4366 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6758 u18 18) u82 82),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3234 63),Z7835,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u28 Z581 28),Z4574,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1788,(R Z5531 u126 126),Z1788,Z1788⟩,⟨(R u113 Z2530 113),(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3500⟩,⟨⟨Z811,(R Z4743 u76 76),Z811,Z811⟩,⟨Z1929,(R Z5650 u124 124),Z1929,Z1929⟩,⟨(R u113 Z2745 113),(R (R Z7253 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3721⟩⟩,⟨⟨⟨Z154,(R Z4044 u124 124),Z154,Z154⟩,⟨Z1285,(R Z4983 u76 76),Z1285,Z1285⟩,⟨Z2159,(R Z5809 u124 124),Z2159,Z2159⟩,⟨Z2989,(R (R Z7750 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4440,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1499 u95 95),Z5421,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2340,(R (R Z6865 u40 40) u104 104),Z2340,Z2340⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z660 79),Z4628,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1820,(R Z5550 u126 126),Z1820,Z1820⟩,⟨(R u49 Z2549 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3561⟩,⟨⟨(R u84 Z953 84),Z4816,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1959,Z5708,Z1959,Z1959⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1096 22),(R Z4867 u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5735 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z2852 127),(R (R Z7382 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4116 u76 76) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5007 u76 76),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2240 u111 111),(R (R Z5846 u106 106) u126 126),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3068 u124 124),Z7786,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4488 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1659,Z5460,Z1659,Z1659⟩,⟨(R u78 Z2383 78),(R (R Z6915 u18 18) u82 82),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3352⟩,⟨⟨(R u78 Z721 78),Z4684,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R Z1865 u104 104),(R Z5579 u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2635 113),(R (R Z7192 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R Z4952 u76 76),Z1167,Z1167⟩,⟨Z2122,Z5758,Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R (R Z7617 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z286,Z4346,Z286,Z286⟩,⟨(R u28 Z1395 28),(R Z5024 u76 76),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2256,(R (R Z5871 u124 124) u126 126),Z2256,Z2256⟩,⟨(R u127 Z3165 127),(R (R Z7822 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4532,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1736,(R Z5506 u124 124),Z1736,Z1736⟩,⟨(R (R Z2505 u104 104) u111 111),Z7014,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,Z3415⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4724 u124 124),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1901,(R Z5606 u124 124),Z1901,Z1901⟩,⟨Z2700,(R (R Z7226 u18 18) u82 82),Z2700,Z2700⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1257,(R Z4970 u76 76),Z1257,Z1257⟩,⟨Z2147,(R Z5786 u124 124),Z2147,Z2147⟩,⟨Z2966,Z7724,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),(R Z4396 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1471 u31 31),(R (R Z5045 u76 76) u124 124),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2303,(R (R Z6762 u18 18) u82 82),Z2303,Z2303⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),Z7841,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨Z618,(R Z4588 u126 126),Z618,Z618⟩,⟨Z1798,(R Z5535 u106 106),Z1798,Z1798⟩,⟨(R u113 Z2534 113),(R (R Z7051 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4747 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,(R Z5661 u124 124),Z1933,Z1933⟩,⟨Z2756,(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),Z2756,Z2756⟩,Z3735⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4070 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u28 Z1289 28),(R (R Z4989 u76 76) u124 124),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2198,(R Z5813 u126 126),Z2198,Z2198⟩,⟨(R (R Z3013 u124 124) u126 126),Z7754,(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R u88 Z393 88),Z4448,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u22 Z1505 22),(R Z5429 u124 124),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2345 u111 111),Z6873,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u78 Z705 78),Z4636,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1827,(R Z5557 u124 124),Z1827,Z1827⟩,⟨(R u113 Z2572 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3589⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z4820,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1969,Z5712,Z1969,Z1969⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z7282 u18 18) u82 82),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1049,Z4827,Z1049,Z1049⟩,⟨(R Z1974 u104 104),Z5717,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7288 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4080 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u28 Z1300 28),(R (R Z4995 u76 76) u106 106),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2217,(R Z5820 u106 106),Z2217,Z2217⟩,⟨Z3018,Z7761,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4460,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u22 Z1518 22),Z5440,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2351,Z6900,Z2351,Z2351⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u78 Z710 78),(R Z4648 u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1838,(R Z5564 u124 124),Z1838,Z1838⟩,⟨(R u49 Z2596 49),Z7163,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R Z4886 u106 106),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2083,(R Z5746 u126 126),Z2083,Z2083⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7461 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),Z4320,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1357,(R Z5012 u76 76),Z1357,Z1357⟩,⟨Z2245,(R (R Z5851 u106 106) u126 126),Z2245,Z2245⟩,⟨(R u28 Z3089 28),(R (R Z7801 u40 40) u104 104),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4506 u124 124),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2476 u40 40) u47 47),(R (R Z6985 u40 40) u104 104),(R (R Z2476 u40 40) u47 47),(R (R Z2476 u40 40) u47 47)⟩,Z3373⟩,⟨⟨(R u15 Z728 15),Z4700,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1870 u104 104),(R Z5584 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2669 u20 20),(R (R Z7198 u18 18) u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4957 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2135,(R Z5768 u106 106),Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z7693,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4356,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u28 Z1404 28),(R Z5033 u76 76),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2261,Z6733,Z2261,Z2261⟩,⟨Z3196,(R (R Z7827 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4542,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1760 u106 106),Z5518,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2518 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3436⟩,⟨⟨(R u15 Z767 15),(R Z4736 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1913,(R Z5618 u106 106),Z1913,Z1913⟩,⟨(R u113 Z2731 113),(R (R Z7245 u18 18) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4022 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1265,(R Z4976 u76 76),Z1265,Z1265⟩,⟨Z2152,(R Z5797 u106 106),Z2152,Z2152⟩,⟨Z2978,Z7731,Z2978,Z2978⟩⟩,⟨⟨Z353,(R Z4418 u126 126),Z353,Z353⟩,⟨Z1482,(R (R Z5052 u76 76) u124 124),Z1482,Z1482⟩,⟨(R Z2319 u47 47),Z6839,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3254 127),Z7851,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4608,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1810,(R Z5540 u124 124),Z1810,Z1810⟩,⟨(R u113 Z2540 113),(R (R Z7121 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3538⟩,⟨⟨(R Z940 u20 20),Z4801,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1944,(R Z5673 u106 106),Z1944,Z1944⟩,⟨(R u22 Z2768 22),(R (R Z7268 u18 18) u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1071 u86 86),Z4849,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1989,Z5722,Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R (R Z7292 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z194,(R (R Z4096 u76 76) u106 106),Z194,Z194⟩,⟨Z1320,(R (R Z5000 u76 76) u124 124),Z1320,Z1320⟩,⟨Z2224,(R Z5839 u106 106),Z2224,Z2224⟩,⟨(R u63 Z3025 63),Z7767,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4468 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u78 Z1538 78),Z5450,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2359,(R (R Z6906 u18 18) u82 82),Z2359,Z2359⟩,Z3320⟩,⟨⟨(R u78 Z714 78),(R Z4662 u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1852,(R Z5568 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2621 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3849,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4894,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2090,(R Z5751 u126 126),Z2090,Z2090⟩,⟨(R u88 Z2889 88),Z7481,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u22 Z259 22),Z4328,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1383,(R Z5016 u76 76),Z1383,Z1383⟩,⟨Z2249,(R Z5860 u124 124),Z2249,Z2249⟩,⟨(R u63 Z3127 63),Z7813,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u14 14),Z4516,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1712,(R (R Z5492 u106 106) u124 124),Z1712,Z1712⟩,⟨Z2492,Z6995,Z2492,Z2492⟩,Z3393⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4708 u126 126),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1885,(R Z5596 u124 124),Z1885,Z1885⟩,⟨(R Z2673 u20 20),(R (R Z7218 u18 18) u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3882,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4962 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2140,(R (R Z5773 u106 106) u126 126),Z2140,Z2140⟩,⟨(R u113 Z2952 113),Z7711,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4362 u124 124),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u28 Z1413 28),(R (R Z5037 u76 76) u106 106),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6755 u18 18) u82 82),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3200,(R (R Z7831 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u28 Z573 28),(R Z4550 u126 126),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z7032,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3465⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4740 u76 76),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1922,(R Z5635 u106 106),Z1922,Z1922⟩,⟨(R u113 Z2739 113),(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,⟨Z1277,(R Z4980 u76 76),Z1277,Z1277⟩,⟨Z2156,(R (R Z5801 u106 106) u126 126),Z2156,Z2156⟩,⟨Z2986,Z7744,Z2986,Z2986⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4426,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1495 u95 95),(R (R (R Z5056 u76 76) u124 124) u126 126),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2329,Z6855,Z2329,Z2329⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z657 79),(R Z4620 u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1815,Z5546,Z1815,Z1815⟩,⟨(R u49 Z2544 49),Z7132,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩,⟨⟨(R u84 Z950 84),Z4813,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1956,(R Z5700 u124 124),Z1956,Z1956⟩,⟨Z2782,(R (R (R (R Z7274 u18 18) u40 40) u82 82) u104 104),Z2782,Z2782⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1084 22),Z4859,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5732 u106 106),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z2847 127),(R (R Z7355 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4108 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5004 u76 76),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R Z2236 u111 111),(R Z5843 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3061 127),(R (R Z7779 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4480,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1646 88),Z5454,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2373 u14 14),(R (R Z6911 u18 18) u82 82),(R Z2373 u14 14),(R Z2373 u14 14)⟩,Z3327⟩,⟨⟨(R u78 Z718 78),Z4676,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1859,(R Z5576 u126 126),Z1859,Z1859⟩,⟨(R u113 Z2632 113),(R (R Z7186 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1161 88),(R Z4900 u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2107,Z5755,Z2107,Z2107⟩,⟨(R u88 Z2903 88),(R (R Z7612 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z277,Z4340,Z277,Z277⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5020 u76 76) u126 126),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2253,(R (R Z5868 u124 124) u126 126),Z2253,Z2253⟩,⟨(R u127 Z3162 127),(R (R Z7819 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4526 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1733,Z5503,Z1733,Z1733⟩,⟨(R (R Z2502 u104 104) u111 111),(R (R Z7002 u40 40) u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,Z3410⟩,⟨⟨(R u79 Z747 79),(R Z4718 u126 126),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1897,(R Z5601 u106 106),Z1897,Z1897⟩,⟨(R u84 Z2689 84),(R (R Z7223 u18 18) u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3946 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4966 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2144,Z5783,Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R (R Z7716 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4368 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1447,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1447,Z1447⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z6759 u18 18) u82 82),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3237 63),Z7836,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u28 Z582 28),(R Z4581 u124 124),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1789,Z5532,Z1789,Z1789⟩,⟨(R u113 Z2531 113),(R (R Z7047 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4744 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,(R (R Z5652 u124 124) u126 126),Z1930,Z1930⟩,⟨Z2750,(R (R Z7254 u18 18) u82 82),Z2750,Z2750⟩,Z3722⟩⟩,⟨⟨⟨Z159,(R Z4046 u126 126),Z159,Z159⟩,⟨Z1286,(R (R Z4984 u76 76) u106 106),Z1286,Z1286⟩,⟨Z2189,(R Z5810 u126 126),Z2189,Z2189⟩,⟨Z2990,(R (R Z7751 u40 40) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u88 Z382 88),(R Z4442 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1500,(R Z5424 u106 106),Z1500,Z1500⟩,⟨(R Z2342 u111 111),(R (R Z6866 u40 40) u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u78 Z702 78),Z4630,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1821,(R Z5552 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2568 113),(R (R Z7152 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3581⟩,⟨⟨Z961,Z4817,Z961,Z961⟩,⟨Z1960,Z5709,Z1960,Z1960⟩,⟨(R Z2802 u86 86),(R (R Z7278 u18 18) u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),Z4868,(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5736 u106 106) u124 124),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2855,Z7387,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4118 u76 76) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1339 u82 82),(R Z5008 u76 76),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2241 u111 111),(R Z5847 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3079,Z7793,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z452 65),Z4498,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5462 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u78 Z2389 78),(R (R Z6916 u18 18) u82 82),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3355⟩,⟨⟨(R u78 Z722 78),(R Z4688 u124 124),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R Z1866 u104 104),(R Z5580 u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2636 113),(R (R Z7193 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1171,(R Z4953 u76 76),Z1171,Z1171⟩,⟨(R Z2130 u106 106),(R Z5759 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),Z7629,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u78 Z288 78),Z4348,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u28 Z1397 28),(R Z5025 u76 76),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2257,(R (R Z5872 u124 124) u126 126),Z2257,Z2257⟩,⟨(R u127 Z3166 127),(R (R Z7823 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4534,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1737,(R (R Z5508 u124 124) u126 126),Z1737,Z1737⟩,⟨(R u49 Z2509 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3417⟩,⟨⟨(R u15 Z763 15),(R Z4726 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1905,(R Z5607 u126 126),Z1905,Z1905⟩,⟨(R u49 Z2706 49),(R (R Z7238 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1259,(R Z4971 u76 76),Z1259,Z1259⟩,⟨Z2148,(R Z5787 u126 126),Z2148,Z2148⟩,⟨Z2968,Z7725,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z343 79),Z4402,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1478,(R (R Z5046 u76 76) u126 126),Z1478,Z1478⟩,⟨Z2304,(R (R Z6763 u18 18) u82 82),Z2304,Z2304⟩,⟨(R u127 Z3248 127),Z7842,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4592,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1799,Z5536,Z1799,Z1799⟩,⟨(R u113 Z2535 113),(R (R Z7052 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4748 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,(R Z5662 u126 126),Z1934,Z1934⟩,⟨(R u22 Z2757 22),(R (R Z7260 u18 18) u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3737⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4072 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u28 Z1291 28),(R (R Z4990 u76 76) u126 126),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2210 u47 47),(R Z5814 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R (R Z3014 u106 106) u124 124) u126 126),Z7755,(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R (R Z3014 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u88 Z396 88),Z4452,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1507,(R Z5430 u126 126),Z1507,Z1507⟩,⟨(R Z2347 u111 111),Z6882,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u78 Z706 78),Z4638,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1828,(R Z5558 u126 126),Z1828,Z1828⟩,⟨(R u113 Z2573 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3591⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z4822,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1970,Z5713,Z1970,Z1970⟩,⟨Z2806,(R (R Z7283 u18 18) u82 82),Z2806,Z2806⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1063,(R Z4831 u106 106),Z1063,Z1063⟩,⟨Z1975,(R Z5718 u106 106),Z1975,Z1975⟩,⟨(R u63 Z2820 63),(R (R Z7289 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4086 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u28 Z1301 28),(R Z4997 u76 76),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2218,(R (R Z5822 u106 106) u126 126),Z2218,Z2218⟩,⟨(R u63 Z3019 63),Z7762,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4462 u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1527,(R Z5441 u124 124),Z1527,Z1527⟩,⟨Z2353,(R (R Z6901 u18 18) u82 82),Z2353,Z2353⟩,Z3317⟩,⟨⟨(R u78 Z711 78),(R Z4652 u106 106),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1846,(R Z5565 u126 126),Z1846,Z1846⟩,⟨(R u49 Z2597 49),Z7166,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R (R Z4888 u106 106) u126 126),Z1129,Z1129⟩,⟨Z2084,(R Z5748 u124 124),Z2084,Z2084⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7470 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z244,Z4322,Z244,Z244⟩,⟨Z1361,(R Z5013 u76 76),Z1361,Z1361⟩,⟨Z2246,(R (R (R Z5852 u106 106) u124 124) u126 126),Z2246,Z2246⟩,⟨(R u28 Z3091 28),(R (R Z7802 u40 40) u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4508 u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5479 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2477 u47 47),Z6991,(R Z2477 u47 47),(R Z2477 u47 47)⟩,Z3375⟩,⟨⟨(R u15 Z731 15),(R Z4702 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R Z5585 u126 126),Z1871,Z1871⟩,⟨(R Z2670 u20 20),(R (R Z7199 u18 18) u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1216 88),(R (R Z4959 u76 76) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2137,(R Z5770 u106 106),Z2137,Z2137⟩,⟨(R u113 Z2943 113),Z7696,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4358,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u28 Z1406 28),(R (R Z5034 u76 76) u124 124),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2262,(R (R Z6749 u18 18) u82 82),Z2262,Z2262⟩,⟨Z3197,(R (R Z7828 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),Z4544,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1761,(R Z5519 u124 124),Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨(R u15 Z768 15),(R Z4737 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1918,(R Z5623 u124 124),Z1918,Z1918⟩,⟨(R u113 Z2732 113),(R (R Z7246 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1268,(R (R Z4977 u76 76) u124 124),Z1268,Z1268⟩,⟨Z2153,(R Z5798 u106 106),Z2153,Z2153⟩,⟨Z2979,(R (R Z7734 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z354,(R Z4419 u126 126),Z354,Z354⟩,⟨Z1490,(R (R Z5053 u76 76) u126 126),Z1490,Z1490⟩,⟨Z2326,(R (R Z6841 u40 40) u104 104),Z2326,Z2326⟩,⟨(R u127 Z3257 127),Z7852,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4612,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1812,(R Z5541 u126 126),Z1812,Z1812⟩,⟨Z2541,Z7127,Z2541,Z2541⟩,Z3539⟩,⟨⟨(R Z941 u20 20),(R Z4806 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1948 u40 40),(R Z5689 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u22 Z2769 22),(R (R Z7270 u18 18) u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1072 u86 86),(R Z4852 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1993,(R Z5723 u124 124),Z1993,Z1993⟩,⟨(R u127 Z2837 127),Z7305,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4098 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1321,(R (R Z5001 u76 76) u126 126),Z1321,Z1321⟩,⟨Z2229,(R Z5840 u106 106),Z2229,Z2229⟩,⟨Z3042,Z7768,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z437 65),Z4470,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5451,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2360,(R (R Z6907 u18 18) u82 82),Z2360,Z2360⟩,Z3324⟩,⟨⟨(R u78 Z715 78),(R Z4664 u106 106),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1853,(R Z5569 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2622 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1156 88),(R Z4897 u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2093,(R (R Z5752 u124 124) u126 126),Z2093,Z2093⟩,⟨(R u88 Z2892 88),Z7485,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u22 Z263 22),Z4334,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1387,(R Z5017 u76 76),Z1387,Z1387⟩,⟨Z2250,(R (R Z5862 u124 124) u126 126),Z2250,Z2250⟩,⟨(R u63 Z3128 63),Z7814,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u14 14),Z4520,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1723,(R (R Z5493 u106 106) u126 126),Z1723,Z1723⟩,⟨Z2493,Z6997,Z2493,Z2493⟩,Z3395⟩,⟨⟨(R u79 Z742 79),Z4710,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1886,Z5598,Z1886,Z1886⟩,⟨Z2679,(R (R Z7219 u18 18) u82 82),Z2679,Z2679⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4963 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2141,Z5775,Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R (R Z7712 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4363 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R (R Z5038 u76 76) u106 106),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z6756 u18 18) u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3201,(R (R Z7832 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u28 Z579 28),(R Z4552 u126 126),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1770,Z5529,Z1770,Z1770⟩,⟨(R u113 Z2528 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3467⟩,⟨⟨(R u79 Z793 79),(R Z4741 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,(R (R Z5636 u106 106) u124 124),Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R (R Z7251 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3718⟩⟩,⟨⟨⟨Z146,Z4038,Z146,Z146⟩,⟨Z1282,(R Z4981 u76 76),Z1282,Z1282⟩,⟨Z2157,(R Z5805 u124 124),Z2157,Z2157⟩,⟨Z2987,Z7746,Z2987,Z2987⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4428,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1496 u95 95),Z5418,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2338,(R (R Z6863 u40 40) u104 104),Z2338,Z2338⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z658 79),(R Z4622 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,Z5547,Z1817,Z1817⟩,⟨(R u49 Z2546 49),Z7133,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3555⟩,⟨⟨(R u84 Z951 84),Z4814,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1957,(R Z5705 u124 124),Z1957,Z1957⟩,⟨Z2791,(R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104),Z2791,Z2791⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1085 22),(R Z4861 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2015,(R Z5733 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R (R Z7363 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4112 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5005 u76 76) u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2237 u111 111),(R Z5844 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3062 127),(R (R Z7780 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4482,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1647 88),Z5455,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2376,(R (R Z6912 u18 18) u82 82),Z2376,Z2376⟩,Z3328⟩,⟨⟨(R u78 Z719 78),Z4678,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1860,Z5577,Z1860,Z1860⟩,⟨(R u113 Z2633 113),(R (R Z7189 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨(R u88 Z1162 88),(R Z4901 u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2108,Z5756,Z2108,Z2108⟩,⟨(R Z2906 u104 104),(R (R Z7614 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4342 u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z5022 u76 76) u106 106),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2254,(R Z5869 u124 124),Z2254,Z2254⟩,⟨(R u127 Z3163 127),(R (R Z7820 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,(R Z4528 u106 106),Z512,Z512⟩,⟨Z1734,(R Z5504 u124 124),Z1734,Z1734⟩,⟨(R Z2503 u111 111),(R (R Z7009 u40 40) u104 104),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3412⟩,⟨⟨(R u79 Z748 79),(R Z4720 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,Z5604,Z1899,Z1899⟩,⟨(R u84 Z2692 84),(R (R Z7224 u18 18) u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3974 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,(R Z4968 u76 76),Z1236,Z1236⟩,⟨Z2145,(R Z5784 u124 124),Z2145,Z2145⟩,⟨Z2961,(R (R Z7717 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z4374,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1452,(R Z5043 u76 76),Z1452,Z1452⟩,⟨Z2295,(R (R Z6760 u18 18) u82 82),Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z7838,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u28 Z585 28),(R Z4583 u124 124),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1796,Z5533,Z1796,Z1796⟩,⟨(R u113 Z2532 113),(R (R Z7048 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4745 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1931,Z5653,Z1931,Z1931⟩,⟨Z2753,(R (R Z7255 u18 18) u82 82),Z2753,Z2753⟩,Z3729⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4048 u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1287,(R Z4987 u76 76),Z1287,Z1287⟩,⟨Z2191,Z5811,Z2191,Z2191⟩,⟨Z2991,(R (R Z7752 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u88 Z385 88),(R Z4444 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u22 Z1502 22),Z5427,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2343 u111 111),(R (R Z6867 u40 40) u104 104),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u78 Z703 78),Z4632,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1822,Z5555,Z1822,Z1822⟩,⟨(R u113 Z2569 113),(R (R Z7153 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3586⟩,⟨⟨Z969,Z4818,Z969,Z969⟩,⟨Z1967,(R Z5710 u106 106),Z1967,Z1967⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z7280 u18 18) u82 82),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),(R Z4881 u124 124),(R (R u22 (R Z1098 u18 18) 22) u24 24),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z5737 u106 106) u126 126),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2859,Z7394,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4120 u76 76) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5009 u76 76),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2242,(R (R Z5848 u106 106) u124 124),Z2242,Z2242⟩,⟨Z3085,Z7795,Z3085,Z3085⟩⟩,⟨⟨Z455,Z4500,Z455,Z455⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5463 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6925 u40 40) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,Z3357⟩,⟨⟨(R u78 Z723 78),(R Z4692 u126 126),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R Z1867 u104 104),Z5581,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2645,(R (R (R (R Z7195 u18 18) u40 40) u82 82) u104 104),Z2645,Z2645⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1181 u95 95),(R Z4954 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2131 u106 106),(R Z5760 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),Z7689,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u78 Z291 78),Z4350,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u28 Z1398 28),(R Z5026 u76 76),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2258,(R (R Z6714 u18 18) u82 82),Z2258,Z2258⟩,⟨(R Z3175 u126 126),(R (R Z7824 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4536,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1750,Z5510,Z1750,Z1750⟩,⟨(R u49 Z2511 49),(R (R Z7017 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3418⟩,⟨⟨(R u15 Z764 15),(R Z4728 u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1906,(R Z5610 u106 106),Z1906,Z1906⟩,⟨(R u49 Z2707 49),(R (R (R (R Z7241 u18 18) u40 40) u82 82) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1260,(R (R Z4972 u76 76) u106 106),Z1260,Z1260⟩,⟨Z2149,(R (R Z5788 u124 124) u126 126),Z2149,Z2149⟩,⟨Z2971,Z7726,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z344 79),Z4406,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1479,(R Z5047 u76 76),Z1479,Z1479⟩,⟨Z2313,Z6787,Z2313,Z2313⟩,⟨(R u127 Z3249 127),Z7845,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4596 u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1800,Z5537,Z1800,Z1800⟩,⟨(R u113 Z2536 113),Z7069,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4749 u76 76) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1941,Z5669,Z1941,Z1941⟩,⟨Z2761,(R (R Z7263 u18 18) u82 82),Z2761,Z2761⟩,Z3739⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4074 u76 76),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u28 Z1292 28),(R Z4991 u76 76),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R Z2211 u47 47),(R (R Z5816 u124 124) u126 126),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3015 u106 106) u124 124),Z7757,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R Z401 u104 104),Z4454,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u22 Z1509 22),Z5432,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2348,(R (R Z6884 u18 18) u82 82),Z2348,Z2348⟩,(R u127 Z3298 127)⟩,⟨⟨(R u78 Z707 78),Z4640,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1832,(R Z5559 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2575 113),Z7158,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3595⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z4823,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z1971 u104 104),Z5714,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z7284 u18 18) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1065,Z4834,Z1065,Z1065⟩,⟨(R Z1976 u104 104),Z5719,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2823 63),(R (R Z7290 u18 18) u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4088 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u28 Z1304 28),(R Z4998 u76 76),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2219,(R Z5835 u124 124),Z2219,Z2219⟩,⟨(R u63 Z3023 63),Z7764,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4464 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u78 Z1529 78),(R Z5442 u126 126),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2354,(R (R Z6902 u18 18) u82 82),Z2354,Z2354⟩,Z3318⟩,⟨⟨(R u78 Z712 78),(R Z4656 u106 106),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1847,(R Z5566 u106 106),Z1847,Z1847⟩,⟨(R u49 Z2598 49),Z7169,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3847,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1151 u24 24) u31 31),Z4890,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2087,(R Z5749 u126 126),Z2087,Z2087⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7472 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z4324,Z247,Z247⟩,⟨Z1381,(R (R Z5014 u76 76) u106 106),Z1381,Z1381⟩,⟨Z2247,Z5857,Z2247,Z2247⟩,⟨Z3092,Z7807,Z3092,Z3092⟩⟩,⟨⟨(R Z482 u14 14),(R Z4510 u126 126),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5490 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2478 u40 40) u47 47),Z6993,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,Z3380⟩,⟨⟨(R u15 Z732 15),(R Z4704 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1873,(R (R Z5586 u124 124) u126 126),Z1873,Z1873⟩,⟨(R Z2671 u20 20),(R (R Z7201 u18 18) u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1217 88),(R Z4960 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2138,(R Z5771 u106 106),Z2138,Z2138⟩,⟨(R u113 Z2946 113),(R (R Z7705 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4360,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1407 28),(R (R Z5035 u76 76) u126 126),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2268,(R (R Z6753 u18 18) u82 82),Z2268,Z2268⟩,⟨Z3198,(R (R Z7829 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),(R Z4546 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1762 u106 106),Z5521,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2525 113),Z7026,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3462⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4738 u76 76),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1919,(R Z5630 u124 124),Z1919,Z1919⟩,⟨(R u113 Z2733 113),(R (R Z7247 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1273,(R (R Z4978 u76 76) u126 126),Z1273,Z1273⟩,⟨Z2154,(R Z5799 u106 106),Z2154,Z2154⟩,⟨Z2981,Z7740,Z2981,Z2981⟩⟩,⟨⟨Z364,(R Z4420 u126 126),Z364,Z364⟩,⟨Z1491,(R (R Z5054 u76 76) u124 124),Z1491,Z1491⟩,⟨Z2327,Z6847,Z2327,Z2327⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4616 u124 124),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1813,Z5543,Z1813,Z1813⟩,⟨(R u49 Z2542 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3542⟩,⟨⟨(R u84 Z948 84),Z4810,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1950 u40 40),(R Z5690 u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u22 Z2773 22),(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3813,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1074 u86 86),Z4855,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5724 u126 126),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u127 Z2840 127),(R (R Z7325 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4100 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1324,(R Z5002 u76 76),Z1324,Z1324⟩,⟨Z2230,(R (R Z5841 u106 106) u124 124),Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R (R Z7776 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1606,(R Z5452 u124 124),Z1606,Z1606⟩,⟨Z2362,(R (R Z6908 u18 18) u82 82),Z2362,Z2362⟩,Z3325⟩,⟨⟨(R u78 Z716 78),(R (R Z4668 u106 106) u124 124),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1854,(R (R Z5570 u106 106) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2623 113),(R (R (R (R Z7181 u18 18) u40 40) u82 82) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3855,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1158 88),Z4898,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2102,Z5753,Z2102,Z2102⟩,⟨(R u88 Z2898 88),(R (R Z7590 u40 40) u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z269 u14 14),Z4336,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5018 u76 76),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2251,(R Z5864 u124 124),Z2251,Z2251⟩,⟨(R u63 Z3137 63),Z7817,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u78 Z491 78),Z4522,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1729,Z5495,Z1729,Z1729⟩,⟨Z2499,Z6999,Z2499,Z2499⟩,Z3397⟩,⟨⟨(R u79 Z743 79),Z4712,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,Z5599,Z1894,Z1894⟩,⟨(R u84 Z2683 84),(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3668⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3886,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z4964 u76 76) u124 124),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2142,(R Z5777 u124 124),Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R (R Z7714 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4364 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 (R Z1418 u20 20) 28),(R (R Z5039 u76 76) u106 106),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R (R Z6757 u18 18) u40 40) u82 82) u104 104),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3203,Z7833,Z3203,Z3203⟩⟩,⟨⟨Z580,Z4554,Z580,Z580⟩,⟨Z1782,(R Z5530 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2529 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3498⟩,⟨⟨(R u79 Z794 79),(R Z4742 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1924,(R Z5648 u124 124),Z1924,Z1924⟩,⟨(R u113 Z2744 113),(R (R Z7252 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3719⟩⟩,⟨⟨⟨Z152,(R Z4042 u124 124),Z152,Z152⟩,⟨Z1283,(R Z4982 u76 76),Z1283,Z1283⟩,⟨Z2158,Z5807,Z2158,Z2158⟩,⟨Z2988,(R (R Z7749 u40 40) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4436,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1497 u95 95),Z5420,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2339,(R (R Z6864 u40 40) u104 104),Z2339,Z2339⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z659 79),(R Z4624 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1818,Z5548,Z1818,Z1818⟩,⟨(R u49 Z2547 49),Z7136,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3559⟩,⟨⟨(R u84 Z952 84),Z4815,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1958,(R (R Z5707 u124 124) u126 126),Z1958,Z1958⟩,⟨(R Z2800 u126 126),(R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104),(R Z2800 u126 126),(R Z2800 u126 126)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3828,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1086 22),(R Z4866 u124 124),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2016,(R Z5734 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R (R Z7381 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4114 u76 76) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1337 u92 92),(R Z5006 u76 76),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2238 u111 111),(R (R Z5845 u106 106) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3063 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4484,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1655 u92 92) u95 95),(R Z5457 u106 106),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u78 Z2378 78),(R (R Z6914 u18 18) u82 82),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3351⟩,⟨⟨(R u78 Z720 78),Z4680,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1864,Z5578,Z1864,Z1864⟩,⟨(R u113 Z2634 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1165 88),(R (R Z4903 u124 124) u126 126),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2121,Z5757,Z2121,Z2121⟩,⟨Z2912,(R (R Z7616 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u78 Z284 78),(R Z4344 u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1393 u95 95),(R Z5023 u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2255,(R Z5870 u126 126),Z2255,Z2255⟩,⟨(R u127 Z3164 127),(R (R Z7821 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4530,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1735,(R Z5505 u126 126),Z1735,Z1735⟩,⟨(R (R Z2504 u104 104) u111 111),Z7012,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,Z3413⟩,⟨⟨(R u79 Z751 79),(R Z4722 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,Z5605,Z1900,Z1900⟩,⟨(R Z2694 u124 124),(R (R Z7225 u18 18) u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1254,(R Z4969 u76 76),Z1254,Z1254⟩,⟨Z2146,(R Z5785 u126 126),Z2146,Z2146⟩,⟨Z2965,Z7722,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z4378,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1470 u31 31),(R Z5044 u76 76),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2300,(R (R Z6761 u18 18) u82 82),Z2300,Z2300⟩,⟨(R u63 Z3241 63),Z7839,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z587,(R Z4584 u124 124),Z587,Z587⟩,⟨Z1797,Z5534,Z1797,Z1797⟩,⟨(R u113 Z2533 113),(R (R Z7050 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4746 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1932,Z5658,Z1932,Z1932⟩,⟨Z2755,(R (R Z7256 u18 18) u82 82),Z2755,Z2755⟩,Z3733⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4062 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1288,(R Z4988 u76 76),Z1288,Z1288⟩,⟨Z2197,(R Z5812 u124 124),Z2197,Z2197⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R Z7753 u40 40) u104 104),(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u88 Z391 88),Z4446,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1504,Z5428,Z1504,Z1504⟩,⟨(R Z2344 u111 111),(R (R Z6868 u40 40) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u78 Z704 78),Z4634,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1826,Z5556,Z1826,Z1826⟩,⟨(R u113 Z2570 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3587⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z4819 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1968,Z5711,Z1968,Z1968⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R Z7281 u18 18) u82 82),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),(R Z4884 u106 106),(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5741 u124 124),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2881 u24 24),(R (R Z7416 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z4314,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z5010 u76 76) u124 124),Z1341,Z1341⟩,⟨Z2243,(R (R Z5849 u106 106) u126 126),Z2243,Z2243⟩,⟨(R u28 Z3086 28),(R (R Z7797 u40 40) u104 104),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z459,Z4502,Z459,Z459⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5471 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2454,(R (R Z6939 u40 40) u104 104),Z2454,Z2454⟩,Z3359⟩,⟨⟨(R u15 Z726 15),Z4694,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1868,(R Z5582 u124 124),Z1868,Z1868⟩,⟨Z2647,(R (R Z7196 u18 18) u82 82),Z2647,Z2647⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4955 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5761 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),(R (R Z7690 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z296 u86 86),Z4352,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u28 Z1400 28),(R (R Z5027 u76 76) u124 124),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2259,(R (R Z6724 u40 40) u104 104),Z2259,Z2259⟩,⟨Z3194,(R (R Z7825 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),Z4538,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1751,(R Z5514 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2514 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨(R u15 Z765 15),(R (R Z4730 u124 124) u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1907,Z5614,Z1907,Z1907⟩,⟨(R u49 Z2719 49),(R (R Z7243 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4014,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1262,(R Z4974 u76 76),Z1262,Z1262⟩,⟨Z2150,(R Z5794 u124 124),Z2150,Z2150⟩,⟨Z2976,Z7728,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z346 79),Z4410,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1480,(R Z5048 u76 76),Z1480,Z1480⟩,⟨(R Z2316 u47 47),Z6788,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3250 127),Z7846,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4600,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,Z5538,Z1808,Z1808⟩,⟨(R u113 Z2537 113),Z7077,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3531⟩,⟨⟨Z917,(R (R Z4750 u76 76) u126 126),Z917,Z917⟩,⟨Z1942,(R Z5670 u124 124),Z1942,Z1942⟩,⟨(R u22 Z2766 22),(R (R Z7264 u18 18) u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3742⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4076 u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1294,(R Z4992 u76 76),Z1294,Z1294⟩,⟨(R Z2212 u47 47),(R Z5818 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3016 u106 106) u126 126),Z7758,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨Z406,Z4456,Z406,Z406⟩,⟨(R u22 Z1511 22),(R Z5436 u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2349,Z6891,Z2349,Z2349⟩,(R u127 Z3299 127)⟩,⟨⟨(R u78 Z708 78),(R Z4644 u124 124),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1833,Z5561,Z1833,Z1833⟩,⟨(R Z2593 u82 82),Z7159,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3596⟩,⟨⟨Z1023,(R Z4824 u124 124),Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R Z5715 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2811 63),(R (R Z7285 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31003 ok31003)
