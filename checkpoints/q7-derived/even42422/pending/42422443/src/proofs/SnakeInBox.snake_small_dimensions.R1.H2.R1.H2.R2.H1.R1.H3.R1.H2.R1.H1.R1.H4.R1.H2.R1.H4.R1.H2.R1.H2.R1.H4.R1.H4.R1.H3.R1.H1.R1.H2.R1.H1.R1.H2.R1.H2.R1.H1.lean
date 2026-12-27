import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s27540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 57349) (lf 57349)) (node (lf 125905424130181) (lf 9297915703657241051164) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197744817) (lf 98416625664012) (lf 141300197744817) (lf 141300197744817)) (node (lf 136905372803301) (lf 9445777894319919530026) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 148437157003279) (lf 3391845) (lf 148437157003279) (lf 148437157003279)) (node (lf 1342104577746755618) (lf 8855464061865049227292) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 117661972979858) (lf 130851011411976) (lf 117661972979858) (lf 117661972979858)) (node (lf 141303419347177) (lf 9445795934007196483672) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119307817394327) (lf 109961766567966) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695672361) (lf 9371981909726180720680) (lf 62125695672361) (lf 62125695672361)) (node (lf 9150593986187843240088) (lf 17180917772) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 9445854497302812360888)) (node (node (lf 86441664369572614550798358) (lf 139650862661696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16711688377) (lf 8486511182484352008250) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 8560009910810986151962) (lf 15504023779) (lf 15504023779)) (lf 116061638510494949099438144))) (node (node (node (lf 1409359877) (lf 3326257) (lf 1409359877) (lf 1409359877)) (node (lf 11745435815) (lf 7822203199355556839452) (lf 11745435815) (lf 11745435815)) (node (lf 1468229559387742214) (lf 1153057304226037780) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 68726792429613) (lf 127556637229126) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 8264916051025648255006) (lf 3288703013) (lf 3288703013)) (node (lf 52232641470535) (lf 1152999578522468364) (lf 52232641470535) (lf 52232641470535)) (lf 2007251)) (node (node (lf 7969822190145161560200) (lf 126455112319016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 864788446912544936) (lf 7896107278036934131756) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 138553297895580) (lf 1062971565098647564) (lf 138553297895580) (lf 138553297895580)) (lf 114852675792889672658419804)) (node (node (lf 53328528793629) (lf 126458199326806) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362559541) (lf 9298239982621621616704) (lf 4362559541) (lf 4362559541)) (node (lf 1062977070778040484) (lf 8117540254620284813338) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 9482770506746634698944))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 8264979100320919928860) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852041) (lf 655411) (lf 48933703852041) (lf 48933703852041)) (node (lf 1648379043718676526) (lf 129757136912476) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 117110136348821) (lf 3441023) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941189349391) (lf 8486313014205142695976) (lf 26941189349391) (lf 26941189349391)) (node (lf 48934106603545) (lf 10737680396) (lf 48934106603545) (lf 48934106603545)) (lf 7852433461)) (node (node (lf 18143888236557) (lf 138550008840236) (lf 18143888236557) (lf 18143888236557)) (node (lf 101716973625493) (lf 9371981911925203976236) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690051153) (lf 9445777878926756741134) (lf 53332690051153) (lf 53332690051153)) (lf 115457138711701987074490430)) (node (node (lf 123708011454617) (lf 136355548954736) (lf 123708011454617) (lf 123708011454617)) (node (lf 8389042221) (lf 8855464086054305038408) (lf 8389042221) (lf 8389042221)) (node (lf 9076870068535266164902) (lf 1044923081460154400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178765))) (node (node (node (lf 9740205152083657170948) (lf 3424599) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128104447385737) (lf 8412670146501176623132) (lf 128104447385737) (lf 128104447385737)) (node (lf 761869) (lf 765686706262343688) (lf 761869) (lf 761869)) (node (lf 62129856913457) (lf 1044953867785797712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429708439) (lf 95667980976156) (lf 14429708439) (lf 14429708439)) (node (lf 131403384971431) (lf 9150539916047970631720) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709622509769) (lf 1044928579017981964) (lf 123709622509769) (lf 123709622509769)) (lf 2089207)) (node (node (lf 88521223397525) (lf 105565599039546) (lf 88521223397525) (lf 88521223397525)) (node (lf 1368215) (lf 8486511179185817124916) (lf 1368215) (lf 1368215)) (node (lf 106390194929471084095471648) (lf 127553281785876) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 70927023808609)) (node (node (lf 1351717) (lf 7895918118056491204636) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 9298276029010826690656) (lf 12953575583) (lf 12953575583)) (node (lf 66527500738633) (lf 8117360119431282688042) (lf 66527500738633) (lf 66527500738633)) (lf 3408153)))) (node (node (node (node (lf 286727) (lf 3424553) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 6862963500321660567580) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197695649) (lf 417804) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108474212521) (lf 127555160834096) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745353871) (lf 3457383) (lf 11745353871) (lf 11745353871)) (node (lf 102266259734699) (lf 8855473069064303984668) (lf 102266259734699) (lf 102266259734699)) (node (lf 102762974726248130400632852) (lf 8560181037701221892104) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 9445777921807710224476) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 119307817394325) (lf 126454441230366) (lf 119307817394325) (lf 119307817394325)) (node (lf 11216124826914795126824) (lf 9372080988917983051816) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1810525) (lf 120952453726220) (lf 1810525) (lf 1810525)) (lf 2056315)) (node (node (lf 122606352326811) (lf 125357748158536) (lf 122606352326811) (lf 122606352326811)) (node (lf 9150449853405299277976) (lf 9298185936127558189114) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 57731139264549) (lf 8117360110635189665818) (lf 57731139264549) (lf 57731139264549)) (lf 141304358904001))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 8855220867485170778140) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 1112507865551798298) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127590573) (lf 14764703824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 3424633) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 8486403080700132130846) (lf 7315267629) (lf 7315267629)) (node (lf 119311441748167) (lf 990873288056143884) (lf 119311441748167) (lf 119311441748167)) (lf 2056403)) (node (node (lf 1270046982769180699) (lf 139649252048936) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1080969475564880040) (lf 9150485875051465343020) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53332690001951) (lf 1071984262045827084) (lf 53332690001951) (lf 53332690001951)) (lf 141304224719069)) (node (node (lf 10625756967207516225564) (lf 131956428636256) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 3959857197) (lf 9372081002112122585152) (lf 3959857197) (lf 3959857197)) (node (lf 61029942616135) (lf 8707854079378573721626) (lf 61029942616135) (lf 61029942616135)) (lf 3195139))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (node (lf 89464347826474012186542088) (lf 9297996768450533867548) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 119310502125705) (lf 16577658968) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735783) (lf 129757942218856) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7822230218758660702340) (lf 3309953) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 61027123585067) (lf 8265006128515753967656) (lf 61027123585067) (lf 61027123585067)) (node (lf 66526426882073) (lf 1062937480237678604) (lf 66526426882073) (lf 66526426882073)) (lf 16712114357)) (node (node (lf 1946378253) (lf 109962840309806) (lf 1946378253) (lf 1946378253)) (node (lf 1098979476296319124) (lf 9372062976718496792620) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332690018337) (lf 87970862596116) (lf 53332690018337) (lf 53332690018337)) (lf 140203773386943)) (node (node (lf 1008911880453079196) (lf 139654620758136) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 11658900736126495326236) (lf 9150666034429723279432) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 66527500755045) (lf 765702101975515172) (lf 66527500755045) (lf 66527500755045)) (lf 3293453))) (node (node (node (lf 110511187370117) (lf 3211615) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160329) (lf 9298113862040845713436) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630351) (lf 1044909887320064008) (lf 1630351) (lf 1630351)) (node (lf 70926084186161) (lf 1071977664975962192) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18143619768341) (lf 109961632350236) (lf 18143619768341) (lf 18143619768341)) (node (lf 8781505959783715651750) (lf 8412724196293774934056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441666201) (lf 990888681219162124) (lf 119311441666201) (lf 119311441666201)) (lf 70926621024345)) (node (node (lf 87971467575444) (lf 125356808634426) (lf 87971467575444) (lf 87971467575444)) (node (lf 3825639465) (lf 8486529193584326639668) (lf 3825639465) (lf 3825639465)) (node (lf 123710025212065) (lf 972858889278717972) (lf 123710025212065) (lf 123710025212065)) (lf 70927023611969)) (node (node (lf 88255274414894044227608610) (lf 9297870667660967264284) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325179) (lf 9150666049822886068324) (lf 17114325179) (lf 17114325179)) (node (lf 66528037642281) (lf 11409162282) (lf 66528037642281) (lf 66528037642281)) (lf 3244315)))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 8264916049926136627228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231119008) (lf 12013142028) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9150666052579048063144) (lf 8117540266714912718896) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (node (lf 26941055131685) (lf 9150666010240467468316) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785941) (lf 9445777875628221857800) (lf 121510330785941) (lf 121510330785941)) (lf 958563)) (node (node (lf 119307817394313) (lf 94569274638376) (lf 119307817394313) (lf 119307817394313)) (node (lf 97318524526761) (lf 7084360466799689891884) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725718556701) (lf 140746078945292) (lf 68725718556701) (lf 68725718556701)) (lf 17114833147)) (node (node (lf 87421577519247) (lf 138551887888456) (lf 87421577519247) (lf 87421577519247)) (node (lf 8254873643) (lf 8855337980866691924032) (lf 8254873643) (lf 8254873643)) (node (lf 107598678076773038304280612) (lf 122056126218266) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304224686273))) (node (node (node (lf 1105927) (lf 3178813) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 6862999529118679597084) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 16577200160) (lf 1646665) (lf 1646665)) (node (lf 138554371768492) (lf 15972810832) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 83418980840614172431630340) (lf 3539321) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318390292645) (lf 6641602578033813061672) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571270) (lf 792718200033984524) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007157)) (node (node (lf 102815008776339) (lf 105564659515436) (lf 102815008776339) (lf 102815008776339)) (node (lf 417827) (lf 8486511174787770613804) (lf 417827) (lf 417827)) (node (lf 1576312652513853470) (lf 765690007347609614) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 1153060609606975708)) (node (node (lf 106113677910173) (lf 126459138850916) (lf 106113677910173) (lf 106113677910173)) (node (lf 8389091373) (lf 9371900862525073948744) (lf 8389091373) (lf 8389091373)) (node (lf 108203214755541699262988326) (lf 8191120068630932701216) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824393) (lf 8265042150715703230492) (lf 97318121824393) (lf 97318121824393)) (node (lf 118760746303624) (lf 140754065293392) (lf 118760746303624) (lf 118760746303624)) (node (lf 1144046262788341934) (lf 140753461313646) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5838725143) (lf 116558433779736) (lf 5838725143) (lf 5838725143)) (node (lf 105015240155307) (lf 8265042157312772997160) (lf 105015240155307) (lf 105015240155307)) (node (lf 48933972287513) (lf 972867685371379724) (lf 48933972287513) (lf 48933972287513)) (lf 16443547861)) (node (node (lf 51129505521685) (lf 138550143057966) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564857) (lf 9372026949020989390894) (lf 1564857) (lf 1564857)) (node (lf 53332555800657) (lf 738671708118220820) (lf 53332555800657) (lf 53332555800657)) (lf 9445881518900173848766)) (node (node (lf 2885984291) (lf 7896017195049270280216) (lf 2885984291) (lf 2885984291)) (node (lf 4362592303) (lf 9298194957620464107604) (lf 4362592303) (lf 4362592303)) (node (lf 62129454243913) (lf 792723699739787300) (lf 62129454243913) (lf 62129454243913)) (lf 3260687))) (node (node (node (lf 900812293645844612) (lf 3318163) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8560118005452542083208) (lf 9371909845535072895004) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130856783495310) (lf 666607517010395144) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129454063665) (lf 1071984262045827152) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48929945329673) (lf 125354795368476) (lf 48929945329673) (lf 48929945329673)) (node (lf 8781505959233624260750) (lf 9298167911833444024360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307448473) (lf 13288128524) (lf 119311307448473) (lf 119311307448473)) (lf 113643491687329514818043960)) (node (node (lf 18144022454287) (lf 138550948364346) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639529) (lf 9371981916323250487348) (lf 8120639529) (lf 8120639529)) (node (lf 123709890961569) (lf 1071938082557263892) (lf 123709890961569) (lf 123709890961569)) (lf 70926889525345)) (node (node (lf 88255274414894044227608580) (lf 6862945485923151052828) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 9150666050922397696102) (lf 1581121) (lf 1581121)) (node (lf 108807456308923179341512744) (lf 130853293113386) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440927)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 9150359765465805717532) (lf 3154452519) (lf 3154452519)) (node (lf 56630687899719) (lf 135805256138764) (lf 56630687899719) (lf 56630687899719)) (node (lf 9150666052578913616040) (lf 13288210502) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 14161191059) (lf 3309935) (lf 14161191059) (lf 14161191059)) (node (lf 24741897609229) (lf 9372062967922403770396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070630109332) (lf 891790796242665484) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 111830139851395718072385586)) (node (node (lf 7969714099905612644488) (lf 109962437656616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607919) (lf 7084387488397454164012) (lf 132504104607919) (lf 132504104607919)) (node (lf 139103053717661) (lf 1153040260453302284) (lf 139103053717661) (lf 139103053717661)) (lf 2072701)) (node (node (lf 8191210140627843104918) (lf 136353669906516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855786745484361882) (lf 9150593972437638709312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 134706081112293) (lf 999883785980477466) (lf 134706081112293) (lf 134706081112293)) (lf 141303419248833))) (node (node (node (lf 2617368583) (lf 3309885) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061861) (lf 9371756723147742019612) (lf 31339370061861) (lf 31339370061861)) (node (lf 57730333745223) (lf 1112507866625540138) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856897071) (lf 127557845188696) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 96768634470564) (lf 8264916056523206393896) (lf 96768634470564) (lf 96768634470564)) (node (lf 9076798001593970114710) (lf 990876586591076364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121131061)) (node (node (lf 102265051635858) (lf 123156845821996) (lf 102265051635858) (lf 102265051635858)) (node (lf 1466515) (lf 8486529189186280128556) (lf 1466515) (lf 1466515)) (node (lf 140202833862815) (lf 122055320911886) (lf 140202833862815) (lf 140202833862815)) (lf 2089087)) (node (node (lf 123708011454623) (lf 131956831289446) (lf 123708011454623) (lf 123708011454623)) (node (lf 8389140533) (lf 8412724213885960978504) (lf 8389140533) (lf 8389140533)) (node (lf 131407143297191) (lf 120957017227296) (lf 131407143297191) (lf 131407143297191)) (lf 3227913))) (node (node (node (lf 9740205143286557491204) (lf 3391829) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318121808009) (lf 9150485866255372320796) (lf 97318121808009) (lf 97318121808009)) (node (lf 127557845983368) (lf 1112516666074136668) (lf 127557845983368) (lf 127557845983368)) (node (lf 62129856946257) (lf 1071965570347958342) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429659287) (lf 138548666662936) (lf 14429659287) (lf 14429659287)) (node (lf 131403519221927) (lf 9150485872852442087464) (lf 131403519221927) (lf 131403519221927)) (node (lf 103971162662587912732344344) (lf 891806189405683724) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1040503)) (node (node (lf 1946329101) (lf 109963242962996) (lf 1946329101) (lf 1946329101)) (node (lf 1564851) (lf 7822284277342989189172) (lf 1564851) (lf 1564851)) (node (lf 70925010280529) (lf 8781442893991406600212) (lf 70925010280529) (lf 70925010280529)) (lf 70927023841393)) (node (node (lf 15235063971) (lf 6346391615862070296604) (lf 15235063971) (lf 15235063971)) (node (lf 8523341871) (lf 9298194964217533874272) (lf 8523341871) (lf 8523341871)) (node (lf 57731273269289) (lf 1062939679261327396) (lf 57731273269289) (lf 57731273269289)) (lf 3227925))) (node (node (node (lf 1206988891270258692) (lf 3440993) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 32438747504683) (lf 9150593952646429409308) (lf 32438747504683) (lf 32438747504683)) (node (lf 1513271053890756680) (lf 9127460872) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363565) (lf 8191345279398627213400) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88520954929301) (lf 138548935098396) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 9150611973642008690728) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930329) (lf 14898937868) (lf 136904298930329) (lf 136904298930329)) (lf 141303956185273)) (node (node (lf 52231030448159) (lf 126456722931776) (lf 52231030448159) (lf 52231030448159)) (node (lf 12416622745) (lf 8855301948771138011194) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564909216) (lf 87971265249306) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 70926620958785)) (node (node (lf 99517413531813) (lf 8412471988117571960860) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575969) (lf 9372081028500401651824) (lf 8657575969) (lf 8657575969)) (node (lf 132506789404873) (lf 1071950177185169450) (lf 132506789404873) (lf 132506789404873)) (lf 3326241))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 9371702679952213475356) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744801) (lf 135800021008396) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789388489) (lf 108863462883376) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1215997190170861574) (lf 3359079) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 102816082665643) (lf 9150611967044938924060) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 140746616209416) (lf 1744981) (lf 1744981)) (node (lf 132507057856689) (lf 8560289170271767347292) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 119307280507017) (lf 116558836432926) (lf 119307280507017) (lf 119307280507017)) (node (lf 62126769446957) (lf 9150666016837537234984) (lf 62126769446957) (lf 62126769446957)) (node (lf 9150562459341049888920) (lf 990900775847247884) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 9445854497302812229816)) (node (node (lf 88521357615255) (lf 116561655005256) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416524441) (lf 9298167921729048674362) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 8707583863400931000346) (lf 15504007331) (lf 15504007331)) (lf 141304359002305))) (node (node (node (lf 2483101701) (lf 3391797) (lf 2483101701) (lf 2483101701)) (node (lf 11342766215) (lf 7895990175650529263644) (lf 11342766215) (lf 11342766215)) (node (lf 15503794375) (lf 1112482576783982618) (lf 15503794375) (lf 15503794375)) (node (lf 139104396091621) (lf 130855172161606) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055082509) (lf 9371720695450234617886) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641372183) (lf 693635708220506124) (lf 52232641372183) (lf 52232641372183)) (lf 2056439)) (node (node (lf 1269787) (lf 131952670539816) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320616) (lf 8412616112101741101100) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1135030266232471708) (lf 1071978764487606284) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224768237)) (node (node (lf 53330676293657) (lf 139652339056726) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362559533) (lf 9372026958916594040896) (lf 4362559533) (lf 4362559533)) (node (lf 1099005867797004452) (lf 8191327230915257237530) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9482770504547611443392))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 8412553052910864777244) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 1466448) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648386740367253550) (lf 140752253354076) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 6641530511650192507012) (lf 3473791) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 61026184060971) (lf 8855247895680004816936) (lf 61026184060971) (lf 61026184060971)) (node (lf 53332287348809) (lf 87966299193356) (lf 53332287348809) (lf 53332287348809)) (lf 16980582645)) (node (node (lf 2214830107) (lf 139649520484396) (lf 2214830107) (lf 2214830107)) (node (lf 134702322458773) (lf 9150666019036560490540) (lf 134702322458773) (lf 134702322458773)) (node (lf 70925010329693) (lf 84672327663636) (lf 70925010329693) (lf 70925010329693)) (lf 141304358985967)) (node (node (lf 864779649745649816) (lf 138554572243056) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8388976669) (lf 9150611991234194735176) (lf 8388976669) (lf 8388976669)) (node (lf 9076870067985174806694) (lf 1153009474127659040) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195149))) (node (node (node (lf 92919001325703) (lf 3490135) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716705222793) (lf 8486457122796149047324) (lf 101716705222793) (lf 101716705222793)) (node (lf 892941) (lf 792708304429219848) (lf 892941) (lf 892941)) (node (lf 70926084202577) (lf 1153040260453302352) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 14429642887) (lf 98966515908636) (lf 14429642887) (lf 14429642887)) (node (lf 105015105904783) (lf 8265105207707556298792) (lf 105015105904783) (lf 105015105904783)) (node (lf 136904298930391) (lf 1071950177184858124) (lf 136904298930391) (lf 136904298930391)) (lf 2023655)) (node (node (lf 121506840682651) (lf 109963645616186) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023591) (lf 8855446060660679245876) (lf 2023591) (lf 2023591)) (node (lf 106390194929469984315408416) (lf 129752305074196) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 70927023808577)) (node (node (lf 55528357437477) (lf 8264852999531353325596) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 9372063005305799114848) (lf 17114341567) (lf 17114341567)) (node (lf 66527500738601) (lf 8191147095726255112234) (lf 66527500738601) (lf 66527500738601)) (lf 3490073)))) (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 7084324429206577840156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197630113) (lf 1466380) (lf 141300197630113) (lf 141300197630113)) (node (lf 136905372803241) (lf 130853695766576) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95668115988614) (lf 3309929) (lf 95668115988614) (lf 95668115988614)) (node (lf 102266125508770) (lf 9150620974244193681436) (lf 102266125508770) (lf 102266125508770)) (node (lf 12544308438262711230484) (lf 972852292208951304) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1085498367919587504) (lf 9445795937305731367006) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 101715094446217) (lf 136350046027806) (lf 101715094446217) (lf 101715094446217)) (node (lf 11216124835161333678124) (lf 8264925065921484406828) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 68725987057749) (lf 122052099571724) (lf 68725987057749) (lf 68725987057749)) (lf 8523849851)) (node (node (lf 88521357582479) (lf 126457259802696) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 9298194943326812946490) (lf 1531963) (lf 1531963)) (node (lf 59930430971941) (lf 8191147086930162090010) (lf 59930430971941) (lf 59930430971941)) (lf 141304358772929))) (node (node (node (lf 10000343173) (lf 3473719) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 9150368772665060474908) (lf 11745419399) (lf 11745419399)) (node (lf 15503909063) (lf 1112510064575086618) (lf 15503909063) (lf 15503909063)) (node (lf 138554573168868) (lf 14898937936) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 83417800140907063963435012) (lf 3449251) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3020201997) (lf 8855337962174994251806) (lf 3020201997) (lf 3020201997)) (node (lf 122610110881943) (lf 1044916484389896204) (lf 122610110881943) (lf 122610110881943)) (lf 2056371)) (node (node (lf 1270046982634954770) (lf 95669054717996) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1080969475564863656) (lf 8486457131592242069548) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 69825498701855) (lf 1153049056546455564) (lf 69825498701855) (lf 69825498701855)) (lf 141304224653533)) (node (node (lf 10625756967207516225560) (lf 136354475212896) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 3959857181) (lf 8265096218100487585864) (lf 3959857181) (lf 3959857181)) (node (lf 61029808365639) (lf 8781641055673546145818) (lf 61029808365639) (lf 61029808365639)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 89464347826477860678582280) (lf 9371783744745506291740) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147913) (lf 16577691740) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194343) (lf 130857453863016) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822230220957683957892) (lf 85772107743256) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 61026049810447) (lf 8855301938875533361192) (lf 61026049810447) (lf 61026049810447)) (node (lf 53332287332425) (lf 1153009474127265804) (lf 53332287332425) (lf 53332287332425)) (lf 16980549861)) (node (node (lf 6241361947) (lf 123156980039726) (lf 6241361947) (lf 6241361947)) (node (lf 1098977826827436180) (lf 8486313017503677579310) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 70925010329681) (lf 720657309608706068) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099734106334)) (node (node (lf 1008911880453079192) (lf 139654889193596) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11658900732827557789724) (lf 9298239987019668127816) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 57731273498697) (lf 8560054952304818077732) (lf 57731273498697) (lf 57731273498697)) (lf 3162383))) (node (node (node (lf 110512261243017) (lf 3244383) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 9371900838335818137628) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1958111) (lf 1152996279987568648) (lf 1958111) (lf 1958111)) (node (lf 62129722499121) (lf 1153042459476590672) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (node (lf 8781442908838841073806) (lf 8486511172588747358248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136903762043033) (lf 999895880608120844) (lf 136903762043033) (lf 136903762043033)) (lf 113643749955258445950943320)) (node (node (lf 120956816408724) (lf 126456320278586) (lf 120956816408724) (lf 120956816408724)) (node (lf 3825639449) (lf 8855473082258443518004) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490649) (lf 990873288056635412) (lf 141302345490649) (lf 141302345490649)) (lf 70926889590897)) (node (node (lf 88255274378863047984037892) (lf 9371657643955939688476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 9372026978707803340900) (lf 12819226783) (lf 12819226783)) (node (lf 62129453998121) (lf 122057199960106) (lf 62129453998121) (lf 62129453998121)) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 8412490002516081475612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231053472) (lf 135804182265868) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8855486620552901755048) (lf 8560280138883256778800) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5570207763) (lf 3244399) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 9298239962830412316700) (lf 3288703019) (lf 3288703019)) (node (lf 134705007239381) (lf 765690004797243404) (lf 134705007239381) (lf 134705007239381)) (lf 958547)) (node (node (lf 119309428072601) (lf 95668786282536) (lf 119309428072601) (lf 119309428072601)) (node (lf 106114751783085) (lf 7379508371979579588652) (lf 106114751783085) (lf 106114751783085)) (node (lf 139103322218709) (lf 990910671452045324) (lf 139103322218709) (lf 139103322218709)) (lf 16980598971)) (node (node (lf 105014032031887) (lf 139651399532616) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124557991190806554) (lf 9371900858127027437632) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 130307766132963) (lf 127553684439066) (lf 130307766132963) (lf 130307766132963)) (lf 141304224555201))) (node (node (node (lf 1006706695) (lf 3195197) (lf 1006706695) (lf 1006706695)) (node (lf 1384489) (lf 7084360458003596869660) (lf 1384489) (lf 1384489)) (node (lf 48933703852103) (lf 1112510064977739808) (lf 48933703852103) (lf 48933703852103)) (node (lf 1135039063399366828) (lf 17180917840) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130304007577771) (lf 6862963506918730334248) (lf 130304007577771) (lf 130304007577771)) (node (lf 9076798002144061571222) (lf 10334978060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389599349)) (node (node (lf 837756402579759250) (lf 109962706092076) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482931) (lf 8855446056262632734764) (lf 1482931) (lf 1482931)) (node (lf 1576329145255452702) (lf 96766553096206) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 1153060609606910172)) (node (node (lf 123705863954589) (lf 131956697071716) (lf 123705863954589) (lf 123705863954589)) (node (lf 8389091357) (lf 8486466154184659615816) (lf 8389091357) (lf 8389091357)) (node (lf 131407277777123) (lf 96767761055776) (lf 131407277777123) (lf 131407277777123)) (lf 3383707))) (node (node (node (lf 1122313) (lf 3260753) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 8412616103305648078876) (lf 128104984289447) (lf 128104984289447)) (node (lf 127556839325832) (lf 1112511168247480408) (lf 127556839325832) (lf 127556839325832)) (node (lf 1974385) (lf 972886377069412422) (lf 1974385) (lf 1974385))) (node (node (lf 84023517438318590189256710) (lf 117657945423896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524510351) (lf 8412616109902717845544) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526426865689) (lf 999889283538255884) (lf 66526426865689) (lf 66526426865689)) (lf 16443547829)) (node (node (lf 2214830093) (lf 139649654702126) (lf 2214830093) (lf 2214830093)) (node (lf 1515687) (lf 7084387492795500675124) (lf 1515687) (lf 1515687)) (node (lf 70925010313305) (lf 765693305882492948) (lf 70925010313305) (lf 70925010313305)) (lf 9408965512754617893054)) (node (node (lf 2886000675) (lf 8486313005409049673752) (lf 2886000675) (lf 2886000675)) (node (lf 4228341791) (lf 8855446079352376918102) (lf 4228341791) (lf 4228341791)) (node (lf 62129454243881) (lf 8707655926492527198244) (lf 62129454243881) (lf 62129454243881)) (lf 3293455))) (node (node (node (lf 7379454317793297612932) (lf 3342687) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118009301034123400) (lf 8412724189696705167388) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6510223433) (lf 738665111048454152) (lf 6510223433) (lf 6510223433)) (node (lf 70926083956785) (lf 1153049056546455632) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 48930482233353) (lf 126454307012636) (lf 48930482233353) (lf 48930482233353)) (node (lf 1450033) (lf 9371954888128416448552) (lf 1450033) (lf 1450033)) (node (lf 136903762026649) (lf 655372) (lf 136903762026649) (lf 136903762026649)) (lf 141303956283625)) (node (node (lf 52229017165851) (lf 139650460008506) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639513) (lf 9372026952319524274228) (lf 8120639513) (lf 8120639513)) (node (lf 141302345474209) (lf 1153002877057892372) (lf 141302345474209) (lf 141302345474209)) (lf 70926889525313)) (node (node (lf 99517145063587) (lf 7379454319987958022172) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356162593) (lf 9372026979807314968678) (lf 35738356162593) (lf 35738356162593)) (node (lf 108807751488355205487591464) (lf 891806190077001770) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178785)))) (node (node (node (node (lf 89070240841860) (lf 3211569) (lf 89070240841860) (lf 89070240841860)) (node (lf 6912548903) (lf 9297933718055750565916) (lf 6912548903) (lf 6912548903)) (node (lf 1468229559387750471) (lf 135805524606988) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1941613) (lf 118760544075846) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 3342703) (lf 10403111059) (lf 10403111059)) (node (lf 59926403964965) (lf 9372080982320913285148) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098999269653364884) (lf 990869989521211404) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2023669)) (node (node (lf 7969822190145161576596) (lf 117659019165736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751766697) (lf 8855274919476792344620) (lf 106114751766697) (lf 106114751766697)) (node (lf 138553499295956) (lf 999920069864292364) (lf 138553499295956) (lf 138553499295956)) (lf 8658067565)) (node (node (lf 8191210140627843072142) (lf 138552693194836) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1126004372998078634) (lf 9298167925027583557696) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 130307766132901) (lf 1044919782925271066) (lf 130307766132901) (lf 130307766132901)) (lf 9482770506747171700960))) (node (node (node (lf 4764852231) (lf 3350935) (lf 4764852231) (lf 4764852231)) (node (lf 26940786647049) (lf 7084387479601361141788) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964745) (lf 1112511165160472618) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826572574767) (lf 129756868477016) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339658901) (lf 3359103) (lf 99516339658901) (lf 99516339658901)) (node (lf 129754184655018) (lf 8412490009113151242280) (lf 129754184655018) (lf 129754184655018)) (node (lf 1777753) (lf 999883785980035084) (lf 1777753) (lf 1777753)) (lf 8389566565)) (node (node (lf 102265185853586) (lf 125355869110316) (lf 102265185853586) (lf 102265185853586)) (node (lf 1482805) (lf 9150611975841031946284) (lf 1482805) (lf 1482805)) (node (lf 1144037465621446814) (lf 127552879132686) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70927023726687)) (node (node (lf 106113677893785) (lf 136354877866086) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362444829) (lf 8486511190180933402696) (lf 4362444829) (lf 4362444829)) (node (lf 9076870068535266394310) (lf 122056528871456) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260681))) (node (node (node (lf 9740205152082650513412) (lf 3424597) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128104984289445) (lf 9298059818845317169180) (lf 128104984289445) (lf 128104984289445)) (node (lf 761937) (lf 1112516666208354398) (lf 761937) (lf 761937)) (node (lf 62129856946225) (lf 8191345269503022563398) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 86871887822876) (lf 10671546515) (lf 10671546515)) (node (lf 105015240155279) (lf 7896161319033439420456) (lf 105015240155279) (lf 105015240155279)) (node (lf 103972048137830297584074776) (lf 972870983906312204) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 974951)) (node (node (lf 51129237020685) (lf 123157382692916) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564839) (lf 8265006135112823734324) (lf 1564839) (lf 1564839)) (node (lf 53332287299617) (lf 9932767252) (lf 53332287299617) (lf 53332287299617)) (lf 70927023841377)) (node (node (lf 11476983971) (lf 6420178592157042720796) (lf 11476983971) (lf 11476983971)) (node (lf 8523341855) (lf 9150666047623862812768) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642341) (lf 1153011673150914596) (lf 66528037642341) (lf 66528037642341)) (lf 3277077))) (node (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 10994520702001000833058) (lf 9298167905236374257692) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5839167571) (lf 118756383326216) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 8707854113463434182744) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84122774184073) (lf 139648446742556) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695688745) (lf 8855473075661373751336) (lf 62125695688745) (lf 62125695688745)) (node (lf 136903761928345) (lf 15570108428) (lf 136903761928345) (lf 136903761928345)) (lf 141303956054201)) (node (node (lf 17044242358287) (lf 131954281152576) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711622837) (lf 8486403096093294919738) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214430691488) (lf 720660608143589402) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 70926084087873)) (node (node (lf 125905692598437) (lf 8486258964412544385052) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862469153) (lf 9372081032898448162936) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789404841) (lf 9445705836725881471018) (lf 132506789404841) (lf 132506789404841)) (lf 3178789))))) (node (node (node (node (node (lf 286725) (lf 3375401) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 6420241642551826022428) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115288670369) (lf 135800423710732) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835899593) (lf 11811815472) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96217938911367) (lf 3408231) (lf 96217938911367) (lf 96217938911367)) (node (lf 837765199746654370) (lf 9298185919634883772444) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12544308438262711230546) (lf 891787498379329544) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 141303419347121) (lf 9445732885811436437596) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 88520954912905) (lf 117658348077086) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446953) (lf 9372026945722454507560) (lf 62126769446953) (lf 62126769446953)) (node (lf 9150593986187843141784) (lf 999907975236206604) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 9187586568371679461560)) (node (node (lf 88521357615247) (lf 117661166649416) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622825) (lf 8486529196882861523002) (lf 16711622825) (lf 16711622825)) (node (lf 126459139874978) (lf 765696604417376282) (lf 126459139874978) (lf 126459139874978)) (lf 141304358969585))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 15503532199) (lf 8264925057125391384604) (lf 15503532199) (lf 15503532199)) (node (lf 13490512007) (lf 1112485875318915098) (lf 13490512007) (lf 13490512007)) (node (lf 132507057823917) (lf 140750776959046) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46731190542357) (lf 3375481) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926672416805) (lf 7379535385880762466334) (lf 59926672416805) (lf 59926672416805)) (node (lf 103367511432038939215151126) (lf 9932275724) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023651)) (node (node (lf 32437673631771) (lf 136350717116456) (lf 32437673631771) (lf 32437673631771)) (node (lf 1080961229026328744) (lf 8486403088396713525292) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1826911) (lf 1153043558988234764) (lf 1826911) (lf 1826911)) (lf 141304224768221)) (node (node (lf 10625612834976808796184) (lf 125359358771296) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362559517) (lf 9298276011418640646208) (lf 4362559517) (lf 4362559517)) (node (lf 1099008067021611172) (lf 9445705827929788448794) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 9482761497348356702400))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 8855274910680699322396) (lf 57727649128457) (lf 57727649128457)) (node (lf 57730333745161) (lf 974928) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503584177088541540398) (lf 127558247841886) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7822122132367603810436) (lf 3506559) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 61026184060967) (lf 7379535391378320605224) (lf 61026184060967) (lf 61026184060967)) (node (lf 66526963769431) (lf 990879885126008844) (lf 66526963769431) (lf 66526963769431)) (lf 16712114405)) (node (node (lf 15944730714125) (lf 102266258800686) (lf 15944730714125) (lf 15944730714125)) (node (lf 828761849185206420) (lf 9372026947921477763116) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332690018385) (lf 693635711844433940) (lf 53332690018385) (lf 53332690018385)) (lf 141304358985951)) (node (node (lf 1008894837821505688) (lf 139654083887216) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 11658630516849915559964) (lf 8855473093253559795784) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1908841) (lf 8560280130087163756576) (lf 1908841) (lf 1908841)) (lf 3244301))) (node (node (node (lf 110511187370119) (lf 3227993) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521225897) (lf 8855392004271011168284) (lf 128105521225897) (lf 128105521225897)) (node (lf 1827015) (lf 9126903816) (lf 1827015) (lf 1827015)) (node (lf 70926084202545) (lf 999920069864292432) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7895918115861830975622) (lf 102265050841116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131404458746027) (lf 8486466136592473571368) (lf 131404458746027) (lf 131404458746027)) (node (lf 123709622509721) (lf 1153014971685486604) (lf 123709622509721) (lf 123709622509721)) (lf 2023639)) (node (node (lf 121506572230805) (lf 116560715481146) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023575) (lf 9298167918430513791028) (lf 2023575) (lf 2023575)) (node (lf 123710025212121) (lf 130851816718356) (lf 123710025212121) (lf 123710025212121)) (lf 70927023743073)) (node (node (lf 55528894308389) (lf 8412426952121298173980) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 8855473108646722584676) (lf 12819325103) (lf 12819325103)) (node (lf 57731139051561) (lf 8560081977201117233194) (lf 57731139051561) (lf 57731139051561)) (lf 3162395)))) (node (node (node (node (lf 1161947396767268868) (lf 3162411) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 8412526040113757855906) (lf 7379472334386467536924) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194036617376) (lf 974860) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132506789159081) (lf 140749300564016) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 102266259726498) (lf 9298194926834138529820) (lf 102266259726498) (lf 102266259726498)) (node (lf 121510599237843) (lf 1044909887320621064) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153054011731804336) (lf 9445804950002544263272) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 119307280490633) (lf 138549069316126) (lf 119307280490633) (lf 119307280490633)) (node (lf 11216124835161333678120) (lf 9371729710346070769708) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332555767837) (lf 127550328799244) (lf 53332555767837) (lf 53332555767837)) (lf 8389615675)) (node (node (lf 105014166282383) (lf 131954818023496) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341803) (lf 7822320312737077985344) (lf 4228341803) (lf 4228341803)) (node (lf 64328477483045) (lf 10335420442) (lf 64328477483045) (lf 64328477483045)) (lf 141304224751841))) (node (node (node (lf 11074084997) (lf 3522871) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 9297942725255005323292) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 1112511164086730778) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957302001836) (lf 15570108496) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 83418980732527781374738436) (lf 3473785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234853) (lf 8855473070163815612446) (lf 7315234853) (lf 7315234853)) (node (lf 119311441649815) (lf 1153002877057400844) (lf 119311441649815) (lf 119311441649815)) (lf 1859795)) (node (node (lf 1270046982769172498) (lf 98967589650476) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 434227) (lf 8265105209906579554348) (lf 434227) (lf 434227)) (node (lf 69825364418591) (lf 1153052355081388044) (lf 69825364418591) (lf 69825364418591)) (lf 139104664527069)) (node (node (lf 10625756967207516209176) (lf 138553498501216) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8389091381) (lf 8855392028460266979400) (lf 8389091381) (lf 8389091381)) (node (lf 61029808136231) (lf 9445777885523826507802) (lf 61029808136231) (lf 61029808136231)) (lf 3227907))) (node (node (node (lf 13355901063) (lf 3178833) (lf 13355901063) (lf 13355901063)) (node (lf 97318121824421) (lf 7822320292945868685340) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906121) (lf 16577790056) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194287) (lf 140753058660456) (lf 16175194287) (lf 16175194287))) (node (node (lf 7822230220957885309060) (lf 105563317338136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 61026049777679) (lf 9150449844055423057960) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526963769429) (lf 11006148620) (lf 66526963769429) (lf 66526963769429)) (lf 16980549845)) (node (node (lf 18143888187405) (lf 131953073193006) (lf 18143888187405) (lf 18143888187405)) (node (lf 93696104730989123072213014) (lf 8855301942174068244526) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332689952801) (lf 8560009907512451268628) (lf 53332689952801) (lf 53332689952801)) (lf 9445881521099734106302)) (node (node (lf 1008911880453062808) (lf 7379400274593406222360) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 11658900736126092673052) (lf 9372026963314640552008) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 57731273498665) (lf 8707628904894762926116) (lf 57731273498665) (lf 57731273498665)) (lf 3211535))) (node (node (node (lf 756688309476966532) (lf 3277151) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8560118009301034123428) (lf 8265105201110486532124) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1826959) (lf 8781289765007005958152) (lf 1826959) (lf 1826959)) (node (lf 70926084153425) (lf 1153043558988234832) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 18143619751945) (lf 117658213859356) (lf 18143619751945) (lf 18143619751945)) (node (lf 8781505959783715651726) (lf 8855446054063609479208) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136904298930389) (lf 1062946276330831884) (lf 136904298930389) (lf 136904298930389)) (lf 113643749955258445950943288)) (node (node (lf 120957017759892) (lf 131953878499386) (lf 120957017759892) (lf 120957017759892)) (node (lf 4362543145) (lf 9150620987438333214772) (lf 4362543145) (lf 4362543145)) (node (lf 141302345490593) (lf 999880487445594132) (lf 141302345490593) (lf 141302345490593)) (lf 70926889590881)) (node (node (lf 88255274414891845003001860) (lf 6346436651858344083484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 9298276031209849946212) (lf 17114325167) (lf 17114325167)) (node (lf 66527500509225) (lf 127554758180906) (lf 66527500509225) (lf 66527500509225)) (lf 3293467)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 8486276978811053899804) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1153027619828400288) (lf 135804450734092) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9150634525732254580904) (lf 8781641067768174051376) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10134659219) (lf 3260783) (lf 10134659219) (lf 10134659219)) (node (lf 26941055131661) (lf 9372026939125384740892) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510599237781) (lf 792711602964119564) (lf 121510599237781) (lf 121510599237781)) (lf 1007715)) (node (node (lf 119309428007049) (lf 102265856147496) (lf 119309428007049) (lf 119309428007049)) (node (lf 106114751783081) (lf 8264952087519248678956) (lf 106114751783081) (lf 106114751783081)) (node (lf 123709890928797) (lf 999917870841004044) (lf 123709890928797) (lf 123709890928797)) (lf 17114816699)) (node (node (lf 122606218076303) (lf 117661971955796) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015911211163) (lf 9371909865326282195008) (lf 105015911211163) (lf 105015911211163)) (node (lf 128108474425509) (lf 129752707727386) (lf 128108474425509) (lf 128108474425509)) (lf 141303956250817))) (node (node (node (lf 4764803079) (lf 3244349) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 7379508363183486566428) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 98417297195044) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 120960775323736) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371656237060) (lf 3219847) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 130303739125925) (lf 7084324435803647606824) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076770979996205891734) (lf 84667764260876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8121131109)) (node (node (lf 86871888846994) (lf 116559775957036) (lf 86871888846994) (lf 86871888846994)) (node (lf 1532083) (lf 9150593961442522431532) (lf 1532083) (lf 1532083)) (node (lf 12913288357932668993566) (lf 792711605111881742) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 1139548161054703836)) (node (node (lf 106113677910169) (lf 136354743648356) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362510381) (lf 8855401035659521736776) (lf 4362510381) (lf 4362510381)) (node (lf 128108608643271) (lf 792721500716531744) (lf 128108608643271) (lf 128108608643271)) (lf 3178761))) (node (node (node (lf 22541666164743) (lf 3293521) (lf 22541666164743) (lf 22541666164743)) (node (lf 128104447402121) (lf 8486403079600620503068) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296258696) (lf 1112516665805701208) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129856946281) (lf 1044943972181082182) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893331) (lf 131951596797976) (lf 10268893331) (lf 10268893331)) (node (lf 131403519221931) (lf 8486403086197690269736) (lf 131403519221931) (lf 131403519221931)) (node (lf 66526963769417) (lf 792726996127137804) (lf 66526963769417) (lf 66526963769417)) (lf 16443416757)) (node (node (lf 51129505521677) (lf 102266661453876) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515671) (lf 8264979113515059462196) (lf 1515671) (lf 1515671)) (node (lf 70925010313297) (lf 792714903646765076) (lf 70925010313297) (lf 70925010313297)) (lf 2105473)) (node (node (lf 11208532131) (lf 8265042148516679974936) (lf 11208532131) (lf 11208532131)) (node (lf 8523341883) (lf 8855464093750886432854) (lf 8523341883) (lf 8523341883)) (node (lf 66527500755017) (lf 11006509092) (lf 66527500755017) (lf 66527500755017)) (lf 3326223))) (node (node (node (lf 900812294652502150) (lf 3375457) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 8560118009301034107016) (lf 8486511165991677591580) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7583965257) (lf 96766150443016) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991999184944) (lf 1071986461069115472) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 84628054252200188107210772) (lf 131951865233436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 26941189365801) (lf 8486529186987256873000) (lf 26941189365801) (lf 26941189365801)) (node (lf 136904298930377) (lf 14496235532) (lf 136904298930377) (lf 136904298930377)) (lf 136905641238745)) (node (node (lf 52229017165847) (lf 109964048269376) (lf 52229017165847) (lf 52229017165847)) (node (lf 12953526453) (lf 9372062981116543303732) (lf 12953526453) (lf 12953526453)) (node (lf 141302345441441) (lf 8560280123490093989908) (lf 141302345441441) (lf 141302345441441)) (lf 70926621089889)) (node (node (lf 99517413499043) (lf 7822176177757792567324) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362477601) (lf 9298276037806919712880) (lf 4362477601) (lf 4362477601)) (node (lf 128108608659657) (lf 999892582073499690) (lf 128108608659657) (lf 128108608659657)) (lf 3211553)))) (node (node (node (node (lf 1089541) (lf 3260721) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 9371720694350722990108) (lf 6912598055) (lf 6912598055)) (node (lf 1468220762355195910) (lf 140754065293324) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 68727060930661) (lf 120959567364166) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (node (lf 3020251149) (lf 6420241643651337650206) (lf 3020251149) (lf 3020251149)) (node (lf 1761367) (lf 1044913185854963724) (lf 1761367) (lf 1761367)) (lf 2056437)) (node (node (lf 7969822186296669536392) (lf 123156577386536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607917) (lf 9150422824656682041388) (lf 132504104607917) (lf 132504104607917)) (node (lf 123160135106716) (lf 1044956066809085964) (lf 123160135106716) (lf 123160135106716)) (lf 8658067549)) (node (node (lf 8191210140077751713934) (lf 123159664394326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1126004372998078618) (lf 9371954901322555981888) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 134706081079461) (lf 1071941381092147226) (lf 134706081079461) (lf 134706081079461)) (lf 9482770506747171700928))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 57727649128485) (lf 7379535384781250838556) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259986953) (lf 1112516662718693418) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438291503) (lf 122060555403356) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (node (lf 129754184655012) (lf 8486276985408123666472) (lf 129754184655012) (lf 129754184655012)) (node (lf 53332287348821) (lf 1044919782924828684) (lf 53332287348821) (lf 53332287348821)) (lf 8389566549)) (node (node (lf 1286173) (lf 131952938975276) (lf 1286173) (lf 1286173)) (node (lf 3557072917) (lf 9150620983040286703660) (lf 3557072917) (lf 3557072917)) (node (lf 1843297) (lf 130851414065166) (lf 1843297) (lf 1843297)) (lf 115457138711704186634747966)) (node (node (lf 123705863938201) (lf 138553901154406) (lf 123705863938201) (lf 123705863938201)) (node (lf 8389140509) (lf 8855446071655795523656) (lf 8389140509) (lf 8389140509)) (node (lf 9076870068535266394278) (lf 127554087092256) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3293449))) (node (node (node (lf 79791760605869319544422404) (lf 3539285) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 9371846795140289593372) (lf 101716168319113) (lf 101716168319113)) (node (lf 893009) (lf 1153057309863182440) (lf 893009) (lf 893009)) (node (lf 70926084202601) (lf 990910671452045392) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429642899) (lf 92369446043676) (lf 14429642899) (lf 14429642899)) (node (lf 131404458762415) (lf 8265096200508301541416) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441764553) (lf 990885382684229644) (lf 119311441764553) (lf 119311441764553)) (lf 974935)) (node (node (lf 6241361941) (lf 131953475846196) (lf 6241361941) (lf 6241361941)) (node (lf 1564823) (lf 8855301945472603127860) (lf 1564823) (lf 1564823)) (node (lf 70925010214945) (lf 118757188632596) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841345)) (node (node (lf 15235113123) (lf 6862900449926877265948) (lf 15235113123) (lf 15235113123)) (node (lf 12953575611) (lf 9298240000213807661152) (lf 12953575611) (lf 12953575611)) (node (lf 62129454227529) (lf 96768432144426) (lf 62129454227529) (lf 62129454227529)) (lf 3293461))) (node (node (node (lf 148436083138566) (lf 3514795) (lf 148436083138566) (lf 148436083138566)) (node (lf 1342097980676988962) (lf 9371954881531346681884) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 14430150867) (lf 122054918258696) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 9445723876413158424664) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 119307280507029) (lf 94568603549726) (lf 119307280507029) (lf 119307280507029)) (node (lf 62126769446959) (lf 9150620980841263448104) (lf 62126769446959) (lf 62126769446959)) (node (lf 9150593986187843240136) (lf 15838576652) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 136904835801273)) (node (node (lf 52228882915351) (lf 136352327729216) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526441) (lf 8855337977568157040698) (lf 12953526441) (lf 12953526441)) (node (lf 1859683) (lf 8117288053041151606810) (lf 1859683) (lf 1859683)) (lf 116061638510497148659695712)) (node (node (lf 99517145063557) (lf 8855193845887406506012) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788228421268019740704) (lf 1112473779482869768) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915977) (lf 8560289142783976652842) (lf 136904835915977) (lf 136904835915977)) (lf 3195173))))) (node (node (node (node (node (lf 155655) (lf 3408169) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 6641602571436743295004) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197695665) (lf 135801497583628) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899561) (lf 122057602613296) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11745222791) (lf 3424615) (lf 11745222791) (lf 11745222791)) (node (lf 95669055742114) (lf 9371972895929856196636) (lf 95669055742114) (lf 95669055742114)) (node (lf 12544200349672429731860) (lf 7969885227341442498568) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 141303419314353) (lf 8781695135152958406748) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101715631349909) (lf 123155906297886) (lf 101715631349909) (lf 101715631349909)) (node (lf 11215908654132681343016) (lf 9298275998224501112872) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9150593986187708924056) (lf 1153030364848504844) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 9445854497302006923448)) (node (node (lf 105014166282395) (lf 123158724870216) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622809) (lf 9150611983537613340730) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 792718202181648410) (lf 1876069) (lf 1876069)) (lf 141304358969537))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 11745419427) (lf 8412499009715336232988) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 135800021450778) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091565) (lf 14496235600) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801155093) (lf 3408249) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288702989) (lf 8855301933377975222302) (lf 3288702989) (lf 3288702989)) (node (lf 122610110882003) (lf 81369229328396) (lf 122610110882003) (lf 122610110882003)) (lf 2056419)) (node (node (lf 1270031589472165906) (lf 138549740404776) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1080969475564880044) (lf 8855337969871575646252) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825498701911) (lf 1062977062656868364) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180253)) (node (node (lf 10625756950164884652056) (lf 126458870415456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8389140539) (lf 9372062987713613070400) (lf 8389140539) (lf 8389140539)) (node (lf 1892455) (lf 8191345245313766752282) (lf 1892455) (lf 1892455)) (lf 3162371))) (node (node (node (lf 13355786375) (lf 3260743) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860678582308) (lf 9150422815860589019164) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128107668906183) (lf 2023504) (lf 128107668906183) (lf 128107668906183)) (node (lf 1648386740300070958) (lf 140752387571806) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 7822230220957885309074) (lf 3178881) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 61026184060943) (lf 9297996775047603634216) (lf 61026184060943) (lf 61026184060943)) (node (lf 66526426882121) (lf 1044923081459761164) (lf 66526426882121) (lf 66526426882121)) (lf 16712114389)) (node (node (lf 1946378261) (lf 105564793733166) (lf 1946378261) (lf 1946378261)) (node (lf 1098979476296319140) (lf 9298276000423524368428) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 70925010329689) (lf 8117261028144852451348) (lf 70925010329689) (lf 70925010329689)) (lf 141304358887615)) (node (node (lf 8265006124671624773784) (lf 138555109113976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11658900736126495391772) (lf 9150620998433449492552) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 62129454243941) (lf 93469494558756) (lf 62129454243941) (lf 62129454243941)) (lf 3260685))) (node (node (node (lf 92919001325701) (lf 3162463) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289417) (lf 9150539909450900865052) (lf 128104984289417) (lf 128104984289417)) (node (lf 1958087) (lf 999873890375270408) (lf 1958087) (lf 1958087)) (node (lf 62129856716849) (lf 1044956066809086032) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253401) (lf 105563585773596) (lf 1253401) (lf 1253401)) (node (lf 7010555477762724118670) (lf 9150548923247225389096) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 136903762043081) (lf 11811553292) (lf 136903762043081) (lf 136903762043081)) (lf 2039929)) (node (node (lf 121506840682645) (lf 123157785346106) (lf 121506840682645) (lf 121506840682645)) (node (lf 9076653869361316282518) (lf 9371954894725486215220) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 141302345490653) (lf 891794095449096212) (lf 141302345490653) (lf 141302345490653)) (lf 70927023743041)) (node (node (lf 88253503491431971867082756) (lf 9150296715071022415900) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819325087) (lf 9150621013826612281444) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642313) (lf 8707655929791062081578) (lf 66528037642313) (lf 66528037642313)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 7822194192156302082076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231119024) (lf 2023436) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835670185) (lf 1044931877553176624) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 9371981903129110954012) (lf 1417261) (lf 1417261)) (node (lf 119311307530389) (lf 8191345235418162102280) (lf 119311307530389) (lf 119311307530389)) (lf 1153054011597586608)) (node (node (lf 101715631349897) (lf 139648580960286) (lf 101715631349897) (lf 101715631349897)) (node (lf 11216124835161333661736) (lf 6862999537914772619308) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 68725987057693) (lf 130849266335756) (lf 68725987057693) (lf 68725987057693)) (lf 8523833403)) (node (node (lf 122608365609119) (lf 136352864600136) (lf 122608365609119) (lf 122608365609119)) (node (lf 3959775259) (lf 8412616123096857378880) (lf 3959775259) (lf 3959775259)) (node (lf 13134604257418583777378) (lf 120956614574106) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304224751809))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 15503515783) (lf 9371729701549977747484) (lf 15503515783) (lf 15503515783)) (node (lf 1035945575462789254) (lf 1112516661644951578) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 138554573168812) (lf 15838576720) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 83418980840616371656237074) (lf 3506553) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7315234829) (lf 9372026940224896368670) (lf 7315234829) (lf 7315234829)) (node (lf 122609976631495) (lf 720660604922314764) (lf 122609976631495) (lf 122609976631495)) (lf 9224480056518695862450)) (node (node (lf 102815008792731) (lf 102266124582956) (lf 102815008792731) (lf 102815008792731)) (node (lf 483379) (lf 9371909854331165917228) (lf 483379) (lf 483379)) (node (lf 1576329145255452758) (lf 93468018163726) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 1153060609606975724)) (node (node (lf 88521357631641) (lf 139653010145376) (lf 88521357631641) (lf 88521357631641)) (node (lf 3959791645) (lf 9150539933640156676168) (lf 3959791645) (lf 3959791645)) (node (lf 108203214782563847118798886) (lf 738678305187987488) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 3211601) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 7896107269240841109532) (lf 92919941079177) (lf 92919941079177)) (node (lf 127557845983430) (lf 17181892736) (lf 127557845983430) (lf 127557845983430)) (node (lf 17114718383) (lf 140753327095916) (lf 17114718383) (lf 17114718383))) (node (node (lf 2080579607) (lf 109961363914776) (lf 2080579607) (lf 2080579607)) (node (lf 97318524510375) (lf 9371810772940340330536) (lf 97318524510375) (lf 97318524510375)) (node (lf 66526426865737) (lf 90165322481676) (lf 66526426865737) (lf 66526426865737)) (lf 16980549813)) (node (node (lf 2214830101) (lf 136351119769646) (lf 2214830101) (lf 2214830101)) (node (lf 1515699) (lf 9150666020136072118318) (lf 1515699) (lf 1515699)) (node (lf 70925010329633) (lf 90169885884436) (lf 70925010329633) (lf 70925010329633)) (lf 9445881521099733975230)) (node (node (lf 1335331) (lf 7379508360984463310872) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 8486511196778003169364) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 96768029491236) (lf 66528037642343) (lf 66528037642343)) (lf 3244303))) (node (node (node (lf 900803497552822404) (lf 3293535) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8560081976655523119240) (lf 9150548916650155622428) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1958031) (lf 81372987424776) (lf 1958031) (lf 1958031)) (node (lf 70926084153393) (lf 1062977062656868432) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 48930482233365) (lf 123155772080156) (lf 48930482233365) (lf 48930482233365)) (node (lf 8781505959783715618958) (lf 9150593959243499175976) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136903762026697) (lf 1071953475719790604) (lf 136903762026697) (lf 136903762026697)) (lf 113643749955258445950812216)) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 9298194940028278063156) (lf 3825541145) (lf 3825541145)) (node (lf 141302345474265) (lf 1044916484390387732) (lf 141302345474265) (lf 141302345474265)) (lf 70926889590849)) (node (node (lf 88255274414894044026257412) (lf 6641584557038233780252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 9372081021903331885156) (lf 17114325151) (lf 17114325151)) (node (lf 108807751488355205487820872) (lf 129753781469226) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326235)))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 135804584968204) (lf 1630279) (lf 1630279)) (node (lf 9150666052579047833768) (lf 8781695110963702595632) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 9298275991627431346204) (lf 3020251173) (lf 3020251173)) (node (lf 134705007206549) (lf 9529573388) (lf 134705007206549) (lf 134705007206549)) (lf 1007699)) (node (node (lf 6789122479188201341064) (lf 105564391079976) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849705) (lf 8486313016404165951532) (lf 132503030849705) (lf 132503030849705)) (node (lf 139103322218653) (lf 1044953867785797644) (lf 139103322218653) (lf 139103322218653)) (lf 139654890217658)) (node (node (lf 7010483411371519295630) (lf 123159530176596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138001260044443) (lf 8855446067257749012544) (lf 138001260044443) (lf 138001260044443)) (node (lf 130307497681061) (lf 990876586591518746) (lf 130307497681061) (lf 130307497681061)) (lf 141303956119745))) (node (node (node (lf 1543626759) (lf 3277117) (lf 1543626759) (lf 1543626759)) (node (lf 57727112241189) (lf 8486313007608072929308) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 135800692539428) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 122060286967896) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190675) (lf 3391869) (lf 99516071190675) (lf 99516071190675)) (node (lf 130304007577765) (lf 7379472340983537303592) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798002144061472918) (lf 972862187813158924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8121131093)) (node (node (lf 102265185861787) (lf 117659287601196) (lf 102265185861787) (lf 102265185861787)) (node (lf 1466531) (lf 9371954890327439704108) (lf 1466531) (lf 1466531)) (node (lf 15101321375) (lf 9530114062) (lf 15101321375) (lf 15101321375)) (lf 1153060609204256988)) (node (node (lf 123705863954585) (lf 139653278580836) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362510365) (lf 9150548940839411433544) (lf 4362510365) (lf 4362510365)) (node (lf 128108608413863) (lf 10738073632) (lf 128108608413863) (lf 128108608413863)) (lf 3211529))) (node (node (node (lf 9740061028098481635332) (lf 3342673) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716705222821) (lf 8855337961075482624028) (lf 101716705222821) (lf 101716705222821)) (node (lf 1044953874296258696) (lf 1112511168515915868) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 70926084202605) (lf 1062958370958999622) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671562903) (lf 136349643374616) (lf 10671562903) (lf 10671562903)) (node (lf 97318524477583) (lf 8855337967672552390696) (lf 97318524477583) (lf 97318524477583)) (node (lf 66526426767385) (lf 11408850956) (lf 66526426767385) (lf 66526426767385)) (lf 991351)) (node (node (lf 6241394717) (lf 105565196386356) (lf 6241394717) (lf 6241394717)) (node (lf 2023609) (lf 7379562419573154644020) (lf 2023609) (lf 2023609)) (node (lf 70925010313249) (lf 8117360107336654782484) (lf 70925010313249) (lf 70925010313249)) (lf 70927023841401)) (node (node (lf 11476967587) (lf 9372026936926361485336) (lf 11476967587) (lf 11476967587)) (node (lf 4228243487) (lf 8855473106447699329120) (lf 4228243487) (lf 4228243487)) (node (lf 66527500754985) (lf 127554355527716) (lf 66527500754985) (lf 66527500754985)) (lf 3195157))) (node (node (node (lf 900812294652502148) (lf 3408225) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1400875) (lf 8855446047466539712540) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 108860778528776) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 1153052355081388112) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84628054252196339615170568) (lf 136349911810076) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62125695688749) (lf 8855464068462118993960) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709622395033) (lf 14764703756) (lf 123709622395033) (lf 123709622395033)) (lf 141303956185305)) (node (node (lf 52229017165839) (lf 123158187999296) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622761) (lf 8265006138411358617658) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564942040) (lf 6493974574551758274586) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 70926621089857)) (node (node (lf 125906229436579) (lf 8264898035527627112476) (lf 125906229436579) (lf 125906229436579)) (node (lf 8657575985) (lf 9372063014101892137072) (lf 8657575985) (lf 8657575985)) (node (lf 128108608659625) (lf 1044928579018293290) (lf 128108608659625) (lf 128108608659625)) (lf 3277089)))) (node (node (node (node (lf 872488965) (lf 3309873) (lf 872488965) (lf 872488965)) (node (lf 11342766243) (lf 6862972507520915324956) (lf 11342766243) (lf 11342766243)) (node (lf 1468229558448218118) (lf 98416223453204) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 62129722662957) (lf 122059079008326) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234859) (lf 7895981169550786134046) (lf 7315234859) (lf 7315234859)) (node (lf 52232775721031) (lf 1071934784021839884) (lf 52232775721031) (lf 52232775721031)) (lf 2007267)) (node (node (lf 7969822190145161576584) (lf 125355600674856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607913) (lf 8855301941074556616748) (lf 132504104607913) (lf 132504104607913)) (node (lf 138553499295900) (lf 1044957166320730124) (lf 138553499295900) (lf 138553499295900)) (lf 8389501021)) (node (node (lf 1318945) (lf 125358687682646) (lf 1318945) (lf 1318945)) (node (lf 1126002723126591642) (lf 9150666030031676768320) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1099008067021611234) (lf 1153006175592775706) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 9482770506747171569856))) (node (node (node (lf 4765048839) (lf 3547567) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 7822257242551085383708) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333810761) (lf 16577511494) (lf 57730333810761) (lf 57730333810761)) (node (lf 1648386740367253606) (lf 127558113624156) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 117110136316053) (lf 3408255) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 8486285992607378423848) (lf 1433647) (lf 1433647)) (node (lf 66526426882133) (lf 1062934181702746124) (lf 66526426882133) (lf 66526426882133)) (lf 7852564565)) (node (node (lf 18143888236565) (lf 136350985551916) (lf 18143888236565) (lf 18143888236565)) (node (lf 93091568007182266614972436) (lf 9298194935630231552044) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332690051161) (lf 140747018862606) (lf 53332690051161) (lf 53332690051161)) (lf 115457138711704186634616894)) (node (node (lf 123708011454621) (lf 139653412798566) (lf 123708011454621) (lf 123708011454621)) (node (lf 3557138461) (lf 8486529204579442917448) (lf 3557138461) (lf 3557138461)) (node (lf 9076843046387410583718) (lf 999887084515360800) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326217))) (node (node (node (lf 9740205152083657170950) (lf 3408215) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 128105521160357) (lf 8265096193911231774748) (lf 128105521160357) (lf 128105521160357)) (node (lf 663565) (lf 639585914816921608) (lf 663565) (lf 663565)) (node (lf 62129856913489) (lf 999917870841004112) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546503) (lf 94568469331996) (lf 10671546503) (lf 10671546503)) (node (lf 96218744414351) (lf 8486457129393218813992) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441764505) (lf 999892582073188364) (lf 119311441764505) (lf 119311441764505)) (lf 2040055)) (node (node (lf 6241361933) (lf 138550545711156) (lf 6241361933) (lf 6241361933)) (node (lf 2023615) (lf 8486403092794760036404) (lf 2023615) (lf 2023615)) (node (lf 106390194929471084095537184) (lf 120956211920916) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 70927023808625)) (node (node (lf 8338730055520019054755) (lf 7822131141761518780444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575599) (lf 9372026976508780085344) (lf 12953575599) (lf 12953575599)) (node (lf 62129454227497) (lf 792726998274670634) (lf 62129454227497) (lf 62129454227497)) (lf 3227927))) (node (node (node (lf 148437156880390) (lf 3539297) (lf 148437156880390) (lf 148437156880390)) (node (lf 1342104577880981547) (lf 8486529180390187106332) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14430134419) (lf 127552476479496) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 9445732883612413182040) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520954929289) (lf 102265185058846) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416605737) (lf 9298194933431208296488) (lf 35737416605737) (lf 35737416605737)) (node (lf 8265118743802991411352) (lf 15972810764) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 9445854497302812360920)) (node (node (lf 52228882915343) (lf 138551351017536) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526425) (lf 9371900854828492554298) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 8191075029336124031002) (lf 6913040483) (lf 6913040483)) (lf 116061638510497148122693696)) (node (node (lf 125906229469349) (lf 9150341751067296202780) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115691323553) (lf 1112511162878771208) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608430249) (lf 8707863095373921501226) (lf 128108608430249) (lf 128108608430249)) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p27540 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d23a5c6e10e951d4e37087528e9b1b843a6439b866a0e6a382c6df0e091c0636f87008dff1b7c37f47518dc21d4204fc339013d1c0e36f870286930ccc1a445bf8dc616fa2e1c6e30b8516ee37185ba9d271b8c74a45bd8dc616f22e0c6e30b81077e19b81de8bff1b942ff48978dca3a4a258c6e5096112e637284b889671b9425944b78dca12da303c2b515c1169630385a4912b14cc44a886d912e21b27bfc2b115c1041e1b381070682030a7bec20b0da63bda7bdc02d03ae006a7bcc26304a2061c0c183669edf04147ab826304a23c947b781c29ee70ac47b94f7785ae2b3a7bac185026a072400a809b07fe101404582d706cd226643888989ee70b4c5704f718e76190a7b7cf2507fe0c541b380490115201608288049edb10147ad4f6b805e083a7adc0431eb50b761ff82dd06513d6e0228366900b3d6c062436f9e5a01641b788049ed3008407880589eb7005403647bf90761efa75dc11100ef099c03ac075001e01da413c0351e591a6601a8f5a842b0d3434c8ebb104d083610a801304193d9e0c883669ecb11340374f4584d20d9a6bdcd7b02a63d126bdccc3029235ea43fc8150fd920fe43f882d869a20fc4164f638dee141a3f3c8b50fcd3d8630c86170b02170a379c6f30f493d7e3db87c3916a1f0a7aec3fb12f53d6e079843b00b13d3600f8f4c9d3b0cd474e4da780a2006a584cb091a36052c65d4b098292057c6d34b07830a3cc2578cb0715e21d845844f5985c60d9a7abc0411afb00ac036439d866a0f9c1ce4cc581e60162657ccaf02a6050c0ab8cb8995f33140af814b195d331666281491af913764c089770ec225f225ac6e508fa137425a4f55866a0e727a9c6e509693d461fa830a9e9f075c14548879156221a410c83b10413d361228eda9143228434c4f4b802e083a7a4c01704153d1e3cc8a169e8b050c65a47d78a9203cc0d34061916a1f5a02fc0610002017a7a1c35d0819222e06b888a8fb3228c3ec4f41915221e2430c8ab10c119f633e86f70f351fe641d87f89e7f0fd40d44f3d82ce147279dc1dd05193ce6389839a9e6f075c1054833916a20ca79acf2903953cce082806e906f225c41b47f7912e1fda406c80d11662062798c09702693cbe19d82109e5b007c02d47eb912e1faa795ccc10ab633d2794c40308120d9a736c339066e006a40fc3f10f3d154e438881e8a7f154c29f85450aa23a1229fc5531cd614fc73645538a8e15642a98e649e4f09a408580729e4b062c0c683669e470374259483d8dc20fa441e474f8dc21d3a790c09700353c7e38586d90eb218ec39e4f1d866602ec1bc83489e3701643e5c7cb11661ed278cc35506a2067278bc5690a3d3be61f1840e8f73228c3dc48bb9df222ea760c6df1d813c561c38ec08c171b1c3058f12917b22f445d4f138dbe0e143804f1182fe049a787c03b083e01f4786c84511461f3a785c10d00dd20be45e882e9e1305fc6bc4f0786ba045a1a3c6cb06fa0ccc0ff83469a93352465281411a853c162c986ae9de31b7c1c28ef09e071b7c30387009e031b7c7784eff891a1aba75cc11100dd36c63658db0900b091c1a68eb910093bf60ae8cb89df71b84388874a90b3229c3d8c8b910b103de3d880f6904b0d3437888251df322f4452489f86e21b5c44f48a9915622a2456c6cf1ded1ec63d888ae86970ccc1a5489f84961bc4405c80b113e22b277bc33306ea0d226d8c6230e5d35fe6bf838f1b613bd62c0859e9113227c44448238dbe1b241bd87008fc3208c3f04ef38b0216fa644c5d908323222411c8b9104520f638a874e8f671ecc412834c901320f44558808910722f44414ef18d861c0244ec89f11393bbe35583668fc7044403947b18f621f8a776c333068d3bae086807285db1c443a642eb85d60d6c1764ee98ae20424773c16703992b860eb8286959f075411847db912e1f6a39bc33507361a8c1b3434586660d12399c7370d3a1cca1cfc3350e260e7a2d2c6df0d8a2b9a1ccc3350731168636f8ae0882b1b8c11485830b7904862d0869f0b49046609083550231104e20a835108252b365678ac90ec22b325facb9f17ea1d745fb4ee5870609ca445c37f036a047a203c40708020d9a3d7c7af11153b8e1be827315df0d6c20747078dbe0e143834275844a1702137c26f06a609d2573c3850e092b8e1c3870695c30e1c3824add95b62b9c57784bd15c12b6e56d8ae3097e2b7256dc4c5099a2b6a770c22d0b0216f276fc6c50dfd3b763e188b510353b6e21e8ec4901f22cc40647ab8f56203c13e4ed982e23b5e01d807c9dab118473e4ed38046090c02d48158f5e2052768c1050185200e43888029d9f22d44074ecd806601fa765c03b1d930b1c03f4ec780fe3a96752880e9d8b00d402d4ec3858609f2760c6c30e053afe00b80131d7b099c0384ebb91722282420c8b310813ae645e88249d6f0f7c1784eb584b201c2759c80d11661f02758c03b00fd3abe13080709d5b1f04755c8b30f953aa607f83668fcb22cc3f24ea78fce3a9645a87cc9d471f143ffc8a30ffd21ee43e887a9d4311ec2524e9f8dc608941b34e9d87d21c541ce4e9b86fe06ec08d4e999d322fc42ef8afc9d33171c2e68b029d2f171c2e58bc89d2b08942de45ff844a17fc21385be9d2703642594e9184ca094c1b34e8f8afe16ba375c6d70dd5) (q (ReplayFast.packedGroup 6 0x1baa404c22d0b790ff61b085be844f006c736822706cd092e125880907f9436e1c384eb023d43661ec873ca1af0b0c13f50d58f461e843618ae6a1a70f747aa50d18e161cf2867c6cf0e263d541cf835107ca181c77650cd899a1bba07ac0a701e9432e097839ca193432456c8ad50b922b4a864d0c90bc6175c5df50c9978e17345e1488d8fde2232863c713051543161f78752a18715bc85450c184623c92841d0831e6142fe1f3885a9eeb058c7ba50bb8d0615c485d50bd82c6147285dc40b0dee42e639587a4900f219c403502f804240ba089c11302020d9a7d5cfab0f6942de0b081891e6142d636f8610a167096c80ac2b706553cbe395901481633cbc05850b183a20032857c40b065542b63ea8856a1571efc42b50a98e56146a853c1d103d542964158850a1470c2404090a19d56206284fc1770101427600a8072832b0654798508f8da6423a7b2c10d1ec9426e2c387190c6142663898f549f3310ec7cc509784660c9284ac44900dd424e2268074a1231f5481d508f840a3bb2846c2c70101422e1c58280a1130b2c75850878f9a1f9c0935085815a001c02c47158122414a1f4c71507d21d32841c3e702714206165907f9d8e3e1283ec035004210f479c8fb5205d41ee320907991321f4a7f3c7e71fcd41de41587e8a0eb159428d50738466079a838c2d3011641be0c88193116641b61b3810b1ead41ae07084b69e8b09547a24103822a040c1b3506985a63f92833c14102e614c4434886b0fce20ac0938007083941961bc8348a0c7075c15a820ea0c30434227505f80823aea82ec5650a393d6616f8f58a0b700b40208eb4a0b311fc7a9505782ca025c09c4f998d3200d424f8f98a0ab07dc00d505382e6049a828c56f0a353d9e0c98f6690bf025c79885210272064c42d44a588f6129424487b110bd413e1f48715073541360858f5aa097076c1b35049802e0842823c2cb200641167528080a0871fdc3e84eeb80563baa45cc16511714106016806ea07f013c1b3503d812202b281dc17700f940e604b90378056125408680c4894f129c240503583ae0ac410744978e5a125c290458583ba16127fbcff70d5d40ce1218edaa06303cc0198058a05f03b402c502d850e0a2c110902b87ca0bba814c2c100fd409e3958ec0a04b1b241bd87029f6700b47d95023893e404a810c5a91765407e1678286a03b005c805501b82fe020280cc1f30035405e389839ca02b15cc28f50138b52106a808c0c3018a1b54776500f8da60d2a806c091028a3c42805c20b041e16741a450098d0a401e395862ea00b0fc4187500385323e12800c49f08393e160e88f849fff17844ff4ffd8c5a18c4395868c9ff73e443e580569ff307642da85849fef02642404ff584de24627b5c019041d03367b58348818f033400880c69fe70acc1434fef8b3a165c7f74885910a219c2c84ff18b32164c7f7c51f0a3a1c9c77f4fa9828a3ea27f6c2b71f953fae3dc80589fd305fc03e47dd902a1f727f3c8690a613f9615982670d060c927cac16f1f29261624f89849fc7002420f4fe1808206bc0c6818b1fbf22cc0364fdd8e5618aa7edc02703a201e47598ec285b30adc16c4fb185823f3c3e687c31d9e3ec403c4fd98f8201e27ebc7190c553f5600f8fcd1d5b3ab403c4fd387d21c543a94f058b323c127e8c5810b793f3e1608eb09f9b0b2c7664fcb8cf618b27e4c6770c593a3e169860685b300b433d8259064a0b7419582d91d1e3aa60878ea89f8f0b441b34fc5895a03927e1c6831f83166c3164fbf8e260ffc2058f5502c61cc27dec3e51ea93eee2988fb990da211a7dbc1dd0d5d3ed642087b49f6709840364fb1800a09f27b1c5751ec53ebe1b38fad81b6037c00d4fab9d5601f27d4c091024d3e9e0c381390736216c3548fa58d3a147c290857109313e8e00a806e9f43074413e4f9f87160a2a7cec2870512073c1c587ad0fd204aa7cdc38b05193e663da884108393e5e08880749f2b0afc0454f939eb601b27c8c0331d912c1e0ec8b069f1f15d42824f8d8816072a7c5c1611e613e263548f529f0f099c1944f85859609f27c1c1d500353e0607f88b2820f00bc0834f7b8852006a7b6c09102553ce62d4841e9e4f107c791c6411e3f22644244ebb805a09640364ea187fe3db26bec1051af93a5e019807c9d1f3db40364b078b2a23262d985849173025c06248b784c201ca45ac17f1e22001c03e48b384a2098c1b348ab808e3dea1b7c01f06dd228e2268eba914300ac793488f8db63a3a2d8c6db0b6116be36d85ae87270cbc1c944a58dba129239fc6dd1d411bbe36b86ee8ddb1b5c37646f18dae1bc236cc6d90e7d1d0636c87408e7b1b6439e433f8b923a5a196c32d067d21f60b08b0690b70cd479c47a991561ea241dc8ab10b5205e41d88168fdf20ec3f747d590761f52006c8b500191ff645a87fc90c721f4431488191722282438c8b9116d219e45c888090cb21c4464483990e220e2069c8a301a51eb645187ac908b228c432482b914621123d3c8b30f4d20a6459888e8fbf22cc433434d90560d323d4c8290699034e3ef80d2801b1ea400647ad8f5a00323d3c7a700193c5636f8f149e070f6478f4ef388fe3c8a176c6e105d90e161c28f029dc31b8c7794ae38dbe2b8a76fc6df1dbd2b9e36f8ae69d2b1b8c77042758dc6) (ReplayFast.packedGroup 6 0x442a56cd10115b142ce34190b2a19b1adc86651db856e3f0a8dcc2b523e945ce1f091da8e7f12f439f421d8b8e0872064c02b0191436e016917287ab0f548dc45b18b9a16c2588c0d921b51e363c68b109de71b3c78e46c58dca3bca1c2c6c5070948464e489810ede272a066c0cd0419483e1658177208948361978331053a0a0281cc1652071482e0b1851e836f06dc874520987f60c2a903c3df05dd471e01691c6a40b061c1ff81c8a40716042fb8e92a40315a428e51ff88923baa8fec1651e6147ee21b90a89f0347ec0378f8100e147ee02280431d5222cc03a41af835e293a8fcc549093e14c2799c02b1e6547de0828eba9d6b00b475a4f65805601047b251f5805a09840eb859b041d3ae60208eb8a3e706347a251f18222113a8f7c02b100947b62d489b8a3d703bc0d351e9812243de16390f6a3cf1ffc4084f5f9ebe017a4e7c0b700351c5609f8714815302a44e7503d81da04fc81e46c78d8e1bfa8f2c00903d5425e15f9096a3c711f425851e1887a3ce28efc2a300f1477627084b6a3b706d48a551d988ca11ac2dd51d787ca216a8eac09702653e0e0278f82911f0b547bf473f8a521cfa05fc6d5017e419210ec21d0c72223a8e9c3710dd9474635985e90dd9473e1ba91cd8d9e3bb28e5c78f07023b028e4c0bb02d1471e12c820ea38b1b0c37f43ed87da1d428e1c70b0db147062cd862aa37f203c13f51bd90e2229a822d0451f0946ee2b481c6a3731c3c36c51b78cf6310a3d4c45f1c4d1c163648704807300dc01c87a8a36b0f84208437b86f60d22382c37b0e0946ce1bd86c91dd920de0a4838f00f20f2c41b87c69d473a8c0f34fb18daa030477b4ef9852a3ec23c3c3810f0e3be276ec30b1dba01e2785c02b1e1546c6765803b1e1a3ce28d7c7d510e546b604090a1a1420c2a8d5c2a719f93d461508f508c1b01bc306806ca353074476151a784760a8c18751a59d3a14ea8d1c1d10501459e1509166a3433e44163919fa1420c228cec5a905863c8a8cdc37906891eae0e883090f56206a8c6d18d00fd46660238070a32f00ec79c519588ca114a8c9c46908a546460868074a31f1cec4c94f4b801e3d2a8c6c7d31132190a8c5c43d0b5242a48c4c849113218fa819c02320653c8e79190a8a30f17b44905185805a40d28c1c6412303205c44d517f8b0216ea8bec6e9131d45ee7da805c9db700d421e8edb1f6a3ce28bcc04104c60944792808aa2ef1fb440a82808307026c0c18134a2eb0ddc1a25173849e075410540c9812a03ec064517184b20caa8b7c59d0b2e1aba416c2cb1e350f4e19783d3105916c610d857f0b6145b60bb8b28a2d719c423c51698222072a7a7c2b51e9d459e1fa830ea123439c01d90911095107621d8035093e3eec20e516582a601e28b1cf25039542a601a841e850b075c14246938b3618ca245c5672151121e2458693090d03d61b580f48e7f034439f4f8f8dee3e3a81fc04d207d45861c18116a2bf22d43e0515d8e7618fa458c8b10de1456e23585c2a2b3156423c51578032004c0645155848e454e40586f0891311ec2445151a22238ba8a7d0ab08f145363398478a2970dfc208514981b23d4a8a3c35d06a2047a8a2c0352001450e47b88eb097e23b28a0c00f20913c1e1bf8f07082144fe47b84cd11dd44f609c813507ce0e6a89dc01904213eae1d1895691c7232c47180a711d53c560bf8e969b9b05645a9c2ab00f12c4627c8f148a7314e41f7c3ef0ea112ce7a984650965282e4ae897b074225b21ddc3bb077e0ebc5a943b7876e0e9450383a114150e961db83a507562c425e3c2af1b992b665e38ad90b9e2b52621c2b70c5d2ca60198fab00b52c9e5938b230bb62ca2552c17f071e2a92587c45f18850ede5048b0f076e2c626e9c29d054e0abc6f347299ba633b2379c7290de5373614e82ab1b9944e6220843b1c31386e70d9137886e389a89acf5b00353c6e0198f1b00fd44ce48f85e913650b9617082e506cd44c68928cfca25f05fc88d48b58fca3aac45a48538fd6214a896c23d067a07c2895c6790c5d44a680d90f70f9a000c893c7c300f1446e012911aa24b1174679512381ba006a890c45f1c55447e231911d88be38ba865d0cb21a6072a88dcfa9028a1fac3e380789ba70a9c1558dd2a23324e449b84c5127d0f4622f8e2c84970f4417c8219049521d645e8874a22f117c6785115a21e444e22e911188be33f2887ce2f221b118c6795109a21231e4885c43d1c31442621a844318ed441e5dc8ad10bbe2ef2882c919178e2632879ce2b02fe34da5e4d0f31791440e2eb8a88978f17a42e98bc6a20317442f385eb15f943fe71690fd88be33ea87dc4350872389a87cc0231ca700cc02d4c87805e030a642cc87190a10e421e8c8a990b321c72984451909321e21a8443087e321a555cb7d14ae049455550f7a03643d67538f10a1e743cc87a85eb0bba2be287ad0f3160617945f450f38bce17b42f08af6979343cc87a8bc10bc62f2287ac5df0bd22f0a879cad715b2176c5694e4988c63922878c40b02220732877c03b083d43b609c90bf026943ae39d8532a1d3058c09a50e7893e439601d841c9fbf3aa47ef50e3820a00ac1ff840520223d6c04a8fde9f4f3e9c09a50e1806a10721b6c06f00e2035c459424b86da092a86fc20b041e180441150dd8d6a))) (q (q (ReplayFast.packedGroup 6 0x8c40cc84110bea18ac42d872b02da04e22d1c5a30da61b448ab4ae7a50206140e58577262604ec34e87131fa62b9c3ce5313873604ea988c65f24b903ee07d806ea61f010404582b324460a1c1f3801306d93bbe3518eee81af0104045832901ae0dfc08d530d8922026406248e791ea239c3b388faa5974b2c03a51ff808e47fa6d4c14902be36a26c1c14902a6360a0c3c167030d3df612c802d03ae3df48c24a6393ea298c2eb8a66a6171234240530984ae09341b3530791ba17344795235856e48d2982c00720014c0e113822b06cd01560f3800700aa02aa91ac68304b6166c91a8692a6030c8c97fc35325fd431e499831d12e93ef68638fbca5ff0d441784ff7892e14843938ff6a5fb04ac0058280a5f70d8c178520182ce480297cd05723fa0f9c97bcd4d10b618aa967c72b0ae61e82871c105259e438a402c02b10094bd60ed828ca5e73d3c0eb838b0c5e082c38c833b078d05861ef84108187025c0b080c2a5e303ec7c952ef8e461aba579c6830c592bb60bf90ea95932bb4579876715914bb60bb8ed6a26b0ac412c802d25c646140eb820b24921b4c2cf86a50d4e3ef4143809705a244d2826c02b00e2413403a52eba5c60c9419583df080e452a939c5a724e54ba615882d1064946462269190a5cf3a9413f52e58dc61b7c30b43d7889a0f5a830c46920c14b8e199833704154b8616982b1064943be758863921dd4b7e04e86aea5bb296c30e8a52a17f47f482b90bf25794a661999298a4d71a1c93551f18d0e0f5a26ec73909ba1d8c3b489aa8cb3102c020808b03160614234922d08de48a437d8013051a0e7435186a70cb216ec11846fb80da47c403846598cb20d9c754807500da113c00986fb051a0e241ce92db8d3a0d2a32cc335066e0a3232bc6590cad041e0b08106a2ab0dc48aa46578caa195c73952d9867a24b296bc017002601ba832c6d320c94b5612c8f96a5a7226415f8f70a5a3011c21745b58b6a16128c2c25923091bc600b8eba89a7134c37852cf9d423aea966c15f1ae94b2e023844ea4f704240b3849524f64aa2083c097020d4b26158828a900b059c40252c7820a01da0c3c18302ce00bc7c58097030d1e8e36f86e10f450b367368ea880fb00cc3e087c51d561ee403e807f059a0162962c7cf1056439a8ccc44b23313b9e0828ee6a5873aa47c943d78dee1862166c0cf07ae0b341b752c18456089a77fc4931dfd4afe0a081732499217e0b2885ea57b059429040c9a4b212c4350847d1dda032295dc28301154ae62d38614a4c3152493040b18016073c05852b78a923cfa95ac0411d5d4ace1c791be832b05940ca52b1889a3aba957c5750f414ab60b18136a5570f9414182e8a55315c424a8522a54f059c29152a5821215c40b38523038e473c063522f82c648ba951c09509714a26084849525114a861228edaa53f076400d4c35986a30dc7a2529d845a170294dc571038921d636c88750abd4a661ba8366a52f07540ec85c2a52b157423c4eaf805a3aba949c163038d3ae60168eb8a5230e3c86b4f358aea3cd2947c6e50dc214ea946c1f9018d4a2e7a28ea900e917c62d485f0a513059c0625287871e2822942c1d705194a0e3c182eca5030614874521d817e0d243678522821f00b4087921ca4ff0f7c207527d8dbe141293dd1cd018d370e1fb8dc2a4f305bc8fe4d6981e603b46b452778f32104a925c0ef249520763fb881ca4eb25ec4e2926d87c61d42247c48f24d949ce15f8650a4e3050c912c38f244949be37b856f0a0149b604c84a6a4d71bdc3085269871e04a2931c3f524c5499e24a856f0a3949961fd873b0efd498e1618293061522162bf88850b5d321e1c7827e8217042c64348b7805a113445b520986ba0d84174409b8136006a8f6c4f709e2146a281c56f1351128e2d4924087e7197c8f6425d805603ec04a80c4835719cc90441798dee140a074c3f302f206a405281aa81a709741278366807b023c01e80e90946034a775c44d1dd5498624f9244a4bf035c1b34c878682321a92ec5a91789496e00d80951eb1496607d809501c948fe236801b051a022c06dc0db247d494e0b99252a4af156c23c5249805a097492452558032082a929c1431e7d49461618642a49f002c059524d87f6153c0d4524b829e06b2924c3410415491e1498143071e435c43f9224a48b05cc29852438ade147a920c2c30c8148fe1f38131033148f60a981a8a4770fe40d4523982a605646a55237808200b473650558412415291ac20d115a0caa7b5c0111ed548ce12b8341041926c64d889b30b9e26d2918c29d05563722917c185026d36ae0a4815f1b553e960c2887d02c604d409b8015013a48b41cd885b1f4948b616d818d011548ae2028265065548a60828f569a9b0acc316415b9b8a056c6a65061808200ac7ab906100e1489e0b785348d271a0c349522582e604a2911c2d305113af6020802b1d79488619c83350271487e06d80d7190d487612e806ca43701047994fbd85163ef41434187830e3e0c08352198da63bb290bc69d0d4e168a85ac6e321692d0639d8b40a42b452c19552138b52197439d8bf2a3eb03ec7ab51d18cba44b639d89c4906f0a7441b5045805244b21ddc2cb20890e961dd83a49fb70a547ed51398ed6474289bc01f22c9386e89c8e1aa21710ec89b51018886) (ReplayFast.packedGroup 6 0x105c0d782d322f2113c03a8659261e1a2408a41af835e12842d4846d00822b9c32f845f19a217d46694ae79baa06be250821508da03540208ae708be06bc6ad4ae78b5233e46798cf50cbe17d62a2849f07222124423889910da19047ca8530835f105c22785f521f611b4020845f15ce38ac6c68e27011645e40a2849f20d606bc03a4ae78b52105c020922d08de0b5c75485c100ea0c4418b8b25178a0a6432f8de88beb01049168f81002211b4237818501160b5c7548075062a0c5c57344a181aa43fa10ac4a1199a11a42508cf109420854147889f01aa33cc67d85a90bea330467e8a8f8082022c0b7846d0cbe116c67b90091a0233e444ac54d1129274621a8fb88beb085425082d3052e335a2c4c46d19f113ce3f788728943117c6ea82ab04290e4621c9022842b0854120cccd08be375210ac469042a227c06a804108de090467d8cc119e233f432f84350b520e44045846d02de33e42a6845b1f7233dc67a84a1112a3402250c6850e5615bc315917f17ad0e4615f91830be9090622f8214846f460c7d0421588d233cc6db8d5b029a0354716889f1c5e4914020846f1c3216a44e8808b08da05bc71582150ca61974719833d08c238a45a0872b1bd218ac0e8858722fe485c0f790c50ff6203c3ef8fa123f218ec7138b71151e430c7d89314842b01042368e2b011605bc71685a91b8e11847148b411bd23ee471390690b52310462282150c7e13cc8ae87391c661a1439590c30ade13bc3cd4215867a074444888930ffa3b3c415803d03de079c7d08281202616342c48241046e0b241c884a104293ee624f91f91f72404a5a0c46d1c5611bc1599223265240247e98415168238ca6e3c04108da38ac045816f0b5210c487d930f1bd211847148dc720d340249928e32912b1cec44a915c9b8f0744218833d09e622443fe81ef0bca079a279c63f22ba1ce471986850e56430c2b793150f360c6c279807493a338b470c85a919e611bc15f82d305ae37a42e08fa110223b3c3ff882b1122118432086471c52194c32e8e3313a2404c6e3902788da38aa6e3c739093e149c713856f262a0c4c59849d18bba17ac85345f1886a17c244fc45d221921ae014814f067a02aa072c0d9096d035606a80e5224917d615f82d31f42335a072c46301ab03548a888a304ce41a4341811501ca17d46598ca5199a335c1c4c147071e074414b83888beb099c34181151146039483480d708be37546ad8de91b1a074423ac15908e70e3c1c4d1771ed90456020922d1d520b5c1c440d785560a746e340d5a2a201041338683262617d4679845b19ee0354226807100ea0454081889f05ae11cc23a808b065226a42b7917281ab17d46798cf5265e01042fa8ca5198241a466b8ccd0d064914133932b233201b406b82d7260a099c34180410bea4cac03680d7233233c46798cc119ea156c989924508da426408d8cf90b0e035497b808910d632ca2fac2670d064c4c8348041248a117c2308db71baa356c6f48e29053207440a685f5089a01d4073810305ae022c194917321860f5c241833d0b0e4c822facdb71ab605348348de903a20a64341826708de274423485f50862485415f82d71f423d8440890270ffe18ac2c38f77867a07ba4e8cd5b1b6e389c07790691bd20744133868326260d541a9833d13a20afc7d088110fb21ffc05581ef0122161c6c692f7011a02224e8cd5b1b6e389c077826708d211b470c84b71c56127c4e845f58082389c8348de91ab636dc1338683262611b42348e2b1c32152424f90671b1a3ddc2c385f525ee01b406b811b01aa0222982c355029e0cf414b846d26094cbe219932d88d233c2995d06919ae33cc6608ccd194a1a0c922889f06aa0d4c0a7833d052e11b4234930599e232946608cf501de099c67c84b7093e274415f8fa110221f6441593050155274698980d706524a644e852459a9e32940148ccc9a9f009c0128d4e913f099c34193130082171402982f3248a12ec22680750206085c16b808b064a0ca48b986f707ae18a448c898f13221acc44f5245803a11b423490990b0e17d422f8cf9198233d46788cb30a9a21aa2fac013002211b41338683262641a4020862b10b6022409d9215065217d47b3509988d211b4834845f19f232946668cc119ae33d4678854d093e3dde0e8833d052e07bc3fd880f10821f7c13e841b0c7a14ba32ac5a90caa1902435c49f02e649140a1886910d61f9c4159305024d300e12c905f20b601047bb82d70bf20e222d1c2d705b6040a0eec2b324464ca40ee85a3213130066018c0106cd4ca61698ff281cb01040c2808b01ca01da971c02d25c54c9e32e8f70a64b1cec2a788950c7d4c8e3958410a1334264318532183de02d498fc7db10014856133868301ae01d2278d05b20be13c427b82b704b214748f690c31de60834311931324294c5e91a931720b54c768cd8074a637050c663531380820b6c04583e106512aee59c8abb0bae2cea6e5c2ab053a372a7c6c1110aea3e32166c06905990e26020808b036a0ca2072c2d704ce010403680110d0641a42259235245a11b40c280892626216c354869d0c5e18ac258834b0626181407283891ddd4c6620585730399351e0a4815f1a8d41b68fa906ca62f11a422753158ade1cac3d04089811204ea8abc495218517d61f0836106a6)) (q (ReplayFast.packedGroup 6 0x32a669c25b056e166c349820d0c321cb41bd4c0388823312587cc7b087e31fa42fc443088238e2156c2ad199916b61c78de8871b054467b436f895222520d2c16f0742069214dc29b00b2224a14dc0591b6d08d60448c6480b308d422f808900b2319211ac059011231e2047c27522fe10541074059811e444c02c845f086e33ec423823f1056116c666885119ee0adc32c90091a010166047829b2226117c02c81ef88b633da02cc059046a335a02cc43703de3334011829700b233d42ad86990f6e1ed43dc8ecf108221447d091fb0c7211e202cc297004609dc21b8035092a217c659838f2346204440a87b91056215402c90e10cb2039c24e926f1a0107be34182b70d26096c2cd87190e56083497c8d01067632cc1fc8659071e050c0f7884e81d7117467e408f81d6023c88742c98b52211c32e873b2311023e0478e8f1bd103ae14d910f011e18d417981e1005e33cc07582b7082e10c421e8e2d04b61a0c2cd820f252e184a075c035003e0a7489b87c90f821f1440a88410f72483442390a900b21b6c2d680eb06de0b241c6827e951f074414b827c84cb0744132408f811e375244ac09d2615168e1bc921c853722546798895011231e414d88951b6e356c83e8e2c853722540448c79151e22542d18b0f053610c412d82b70b361a0c349820d0c321cb41a486fd22152c3e44a8092951f22546ad8a8f003e00d42d18895029a118c81787b70f8601e41478fc31c5d2a3e44a8db693ab1a1442e49d18d0a3f7244ac08908be224c44a8c6519f641f4652489588be0224632889308be168c8988437006a0adc3498ca5205e1ee4428845b0cb233dc3958d009127117c660485d8e5618ca423c03523c1168e1209245011244542d18035011e10dc22f8ca5198203b41b6805919f61eec3dc86830fee214422d8cf70cb2340439588470ade1bdc3d283f1029e06b42a68588908f330465280ed086e105c08c845119ea156c7cc89d50ace33e232cc55d0cc611e22d1c08909e331e423ac45f18c911ce24f91450e76211c436852e84cb02441c787ad1022468a0f7c833078d023e0448c791b6e227c7178cf3047e38b4341808f04ca389c0498495011231e40f782ab02a6064c1599137071618bc3e487190e5620e41e483f91c6509960448c7900461a647cc87b71c561f0c2308e29032a36340a08b52811f227c717808918f236dc67980351ab60994047809284cb36dc63c80231c4e3e64813423f804611ca0f7cde9053207bc7599136846b1a0c169819305660c9c1ee83250c5e099499141ef9bd242fc8d1838f1b19024e2308e28811f142425d814d01da008c62282ab226e0cf43e487c50f8e200c41c87b90fb21fdc02b886b016a08d411f800b0126023c24181ef21861afc719848507f221740d283d3078911ce1218eda86db10f401a824322f63ce2123c371048d0b5e8858c7881130b5c044846f05b7117c67f42d7811211bc71842518c8222444498ecf10563f8c13e4089811207760ee8c0e8113022412892370112417c2348041245a09640168ea918061bea128c251198209441b6847305b6022482d8cf105ae33f2239c08904b241841f3d1db19f90b6e1b6808904a2302c16d905f19fa0adc91a931719f616a42d18a8e86db117416dc25119e50b5e224931684a3117c12881ae8537118c717425188c611840448251053638bc2788e288537171420b8089089e416a128c0891c5a476c71740898112303c04481dd88be311a0c8cfe71f510226237808919fe11bc044845f1c61022604480d5961e302a064c73b0a8e127c29a408981aa03240448469032233c20c9c2b32445064606a80c9011211a408ac45f1c310326236802b08d2010491681051e6648a47b788b304c645e47f083150192496427081ca81f7117c2308e668113077466080d508d211bc0448cb301f63d94236906119f633e413a8cf30a9a05cc32f85a9112a340444f845b19fa33dc342856f17ad03ee6798cc1008233d407d8115011611b40b78cf913a233ec13393130d06444a044cccd01aa01040c88f6520c209448388088832301042368cf9012e33cc0158cf501f6022c0b78193032241bc00d89d11166073c0ed8cfb19ae0a6c22d91f919ee21a482b8ecf21150a6e147829b064a1a0c67e41dd81aa00ac02082d705a6022c91f81db20de227c22f8e2f1b6e363416d810d1eca0104169808b0566488c1f381dc85af035444f845f08c238bc6db8dd51bd238a40e8829905ae36340a082db1eca11b487f8e2b0b52455c71992250cba457444c87ec85b7117c713846d1c56127c2a49067086210e475e90fe85af025c23691fd20ae0594715816f071640dc1408e271026085643691f881130944131802b0082025c7b3808b01120b6c00d81df0d4e0e6a08ac04101f611b4045802b08d20db40cc844f04ce47d207dc02b08d2010416b82db20da099c459844f01f5035606a821508d211cc08a8b4088e70104916846f05a6022c8bc81850cb21bec0099329051a1a247aa83290d4e10142dd90c0822b085408a847519e6333466b845b03a233dc2b88f7519660a5c0a3847288eb117c2308dd51bd238a40e882990ae23dd423a8d8c90ff21fc7b64cd1a22e38625a0cd5b08be3292573c45f1999045608a85f5835e117c99644a18d0a4b3a0d7c4691c31045610a80d508de) (ReplayFast.packedGroup 6 0x29b453889e11936305c94c4c9b817e07040da91eb03760f7479890d307321c4c68d8c9b2352467a64dca7b139e1c7c11586071a41323e1ee928f191e3e0c94c4a71836a45ec0dd837907ba29c4777915c94e327ac41a80bf038206d48bd91eb021202dc05e81bb06f20f7439b8f831e62434c1cc871323120ad4141919114e2326c6898d031a3632e40bf849f120929c60a591a3197d20d605f81c1036a45ec8f58109016e02f40dd8a711b523e0c64788351e622c22647d0b7234a3e248694835a2f602f405b80bf038206d40dd8109020a47ac5388da91f060e2c1f880e7067647e423083c51cb6323c73c8835087600d400f8feaa34b42dc8d251f986f202fc0e081b5037645ec08491eb14e236a41ee8737051e3cc41cc9189850e45de11589ce9b530f7494c86e50dbe4a3c62b8c5302be450a538c0bf038206d48bd91eb03760de41ee87370a4a27ac53689e102be052453892991e6230aa538c9e106860f744e7822b23ea29c454f83c3135a243429589ca94e30f747988399056a118c6d44a6d9d3a46244e749eba2f606ec0da83dd0dca45dc94c49e193c227ac536852d14f927ae295852914e127864f189e10a4e27aa8fac85b0e26181c39a51eba3fa4a9c8f0c71321a515462a8891d12960bec4d488ef132e1e44288919ea357467c47791a98a1623aa8d1c71f233f23e44cd850d135945ee1ee837906921a741cd917b056a44528cec66b0cb638c28c8c04b0115462600a8134884f109c7a9517b87ba0de41a4869d07361a6c94c86d322f63dac1108ae0a3070aa48d5517b836a06ec1bc83490d3a04d486951799422286c2858a0ea2ef02f405b8f8309721aa48aecf3121a535d61bc8349022e1b4c8e340db87ba1cdc0da819b01b610340258089003600bc08b473783aa075c39b48b3a0aa4862111c37906660d9c4598d75043f088c10f89cf817a273a3a0c2230e81451637b8616a27304448494bb3882e16a424f84390b8203945d95095808e044484a4179893a05e2892c49d0b4e4b42480c72b0af105ce0b98900a21b125490050f98dfe3b7c361862aa11b05dc84650d5907a1942867c2d50511430638990cf0e5d429e0fc8b2e8e83087c00d46ed8c761d7c1ec86ed11761d02852ca61099e2a0a84cc26123210f5e34083d6a1071a04841508b84420bba842c5730e56148a841c62d0c5e16642c992ee83e3008c02b41e983e200140f4507d9bda0e3c6c94b6596ca0e845cd5071a1aa0ca2837c5d315f141b6836906f15ee172457d506f8bc6175c5f2506d8bd2173c2ed8af4a0d322744614dad9b5a0e3c70045838452160c0ef506786b60d4413550618cc24672753c8230a0d28d61f0840e939b40347538f148153429423c40a5939a029405449cd939a029c51a4ec582224a6a73dc49320e92fe603a8071008a040a59bc6a70d5212e41b085c2965f0ddc8e64b2d8bf609d2551c33306ee0d9a2d0c4eb0b412a8638d871d1cf51e2e3c587508a831d8c3b38b028a7f149429f8540953f2a7c5968aa10a5a2cda54fcb2f153e149c5514b2f8a5214ac5974bf5961e2fd45fc8ba2974b008c11d8ec4898708ec1228dd6897b12f42614b0f8e722e9242fc85f161d01660cf8058a0bf1254952403d82ea00f282dc29123510dae1c0836a8d83025c841432d8d820cb2049c45f012541660eb92c8a093059c954503780864962349c2b70d2540be1b8913881bb037482c502780424212811c43b2289408621c91b086db008c1b64fe7893e10e48104fe382fe151426b4f0b88923c2a757c40b255d1fc60238eae80b7008c11d805a83031fc40c04fe1847643e2184c66106113eee0e281c906fe04727d1c0111f453ee649e8931060a24425d7ceb11e1a4392262c17f09ad130e26184c5175d3ed6008801500e13ec61ef83eb03953ea65fc8bf517f72fe45fd4ba5974a2fd45fc8fa8974b1d7c3b3875917492fee3b98bfa97f31ddc3b18bf89f531d7c3ab8ba097f31dbc5fc4b3b99e200ec64b4b39a2a2162c6664b2396722c8c2ea8b3a9f43467c03f4f698a9247aa73fc43b006a45147da8f6887df153c39d890707de26ba731c1650a39397e21990909b9f3ba40b38f77239e4aa25f1d2170c552e762a9830a80fb1f047558f9100f929de0c490e89477007c03c48b18452160c2df460183ae496a26bc49f1f7643921e9c0cf09ae0f4c458436b8f2a180438040d989d20364213811f20b216fc03280690452006a196c36b014e0cb2518c6011dbd0ede15382ab1b9d0e9654a8a910ec229da1d1c3b7074a28ec51883a3146528ee1da83a91475150e2a18b9d17321d9c5f14b9d8eca1dec5d345438eee1dd43af8b9c8a83150c73e85411cc539763ab897e8a87150c2a58e5c8aab14fc73f8e5f0aaa39e26bac36106a60472663c6671d92056e856847882a305440ad8cc682a3054468e814d1ae905460a8815519553e66016904900e53e56395912a922f05241538078902f248c48b82fd12251fbe3f7881725f93dde0b381091edf12540634ed180563b427b3c1632441256e4b3895b075a26b2490c5cf0bd2248202ac00900a920362218ed286133b0c161880d06113d963a9879a92af255c4b083ad12fd3af60e88eb380523dda19bc2b71d650cd619b833505660a2a759c25925c538e622f8c0a9c5f13dc08d4dc789ee047a062c0c506f2)))) (q (q (ReplayFast.packedGroup 6 0x1e642bc815788ca113a06cc2710b0e083c0ea8f6b15d6192c06d815722e6452c1af83e325d6036405d8a15827605a206cc5871e963dac94f820f206a02fc1bc8133157e171420a80d90cf614ec50a8af519f20a7c54f4b1d997e050c664429fa2a20a7c66b4af58a76360c57a82af153d2bd60a98dba942b14ec4f08e471bd628546c84abf8a3a32bc9834a15871e2b7a0abc64b0b0e036c05f8333080e1b8c34d880b1e3a1e442918157157e2852575caf515d52c0657e8aff1946052c6544aff828e3bf257ec1591a8d293e1bc83330692047434d8ea903aa471a325c5870c96293a563cac715f327c450083b113d92b1e29d8b09153e0f0c1d78ac695ef28641d88a4695eb17942f0892495d7263c2f18918957727cc2f18a588c9709c418e8f4b07fe17143258109020a273c22c81d525321b8c538caeb2191192e138831d1e960c6420583ff0b8a0de41a488ad0d3618c494c8acf0c961a22527c1bb036a0ffc2c3827101b60de440586e3253208b40ea822f064a080c129801b026e160e1a486a1013d09c61bc8eed0d3e466c05d91cf236648642e280db14e22aec147827115ea16fc2de90cf0b06273c2148bc90cf62f1c59c8a4e95eb2afc4cb8b85075e29fa4cbc99713692bae57585cb0bca178457e4aeb95d617542ec8af895d72bd42f68be684e30de4776869f236648642e2831f04e22bac035833f15ee2bfc5f285e717cd2bfe2ea85d117d12bde5e18bbf0b9e2f0219fc33f131617742f08bf095770de4776869f236648642e28abb063e0c6c138806b164e2bac591833f0bc22cf2575ce9308ce16fa55dd19b01760de4776869f239e46cc90c85c515762b962df8abd88ce16f255dc80b063a2af455d4a159432172450a4a71a33602f405d8379243246cc05b80db239e1d04129880b063a29c455f8abd95ca17242f18abc95cb2d1c50c83b316392b7e5208a470ec2292a55fcabf07620f0c4f885e3148d2afe55f83af1402178c54b4abf971617345634a7190160c7455d8a4f8e6e284e1e183af1711265e2eb891e906b32bc39bca8514860ec4509425384521b6206dc37907ba036c8cd92191dda46cc34d869d2532434c1cd82530e6e0b3c0ed80b7017a273c3a0822f10160c74143480ba0da3a645f4906f17cd1cde8cd837901761cda129c3dd01b6466c1bc8eed0d3a434c05d82530e6f1cdc20643d986f20ccc81f89ce84a70f741bc80db1dda1a6c34e839b21a6466c129929903b602ec1ec8737836a3cc21ecc3790666047c7ad89ce84a70f741bc80db1dda1a6c94c869d07360b3c869919b017602f4084825307b2066c79843d983b6012c91f425387ba036c8cd810922960de4776869b25321a741cd81db236648641ec82530d0e184436cc22f139d15ae22f8e2887b3466c05d91cf017e15ac2918e3f0ad6466c0ed82cf0176473c05f83d8897b118467d43d99fe60f648cf871f08be39ba1ecc45b1a19036e1ee80bf06f20ccc39b8835229610346028a71097a216c827839b07321a8c34e86a70e123bbc09893090692085c05e8f83149e31247ad822f01b6222c235856b0a462bdc1ec86d9132e1e6c37b880a932f148c343880ba33e399c22f8d1c8db302fc2b5852309760bcc3aa81e10d661b6440589970f36299c54c8a7914561a1c31e850b1d0d265e37b90fe901715ac291880b0dee38fc287c5110a1e265a405c79b063a2f5236cc0bf0ad6148c36c89ba8d67091c359880a8db315ac37b8e3f11e614442878bce87b32bdc2b584bb0a4a0de41a480a10eaa02fc6268abf13f62bfc5808aeb15be0f6428686bd0db222fc46087b1115212243758ae516222bf2626c37903c231341928205124e247c48989291246221635d861d0c7a2212626c31d0d0e313257bc3790b8a2bdc18e8c4d8d0a167c0664abd93f62af41e18afe97ab0f0c49f4af78b8a15ac3cd85a109f60c941028ad315ee2f1457d85cb15ad2f162e685e517892bde56985c517aa2bdc5e08be522023222569cc4d15a6174c2f58bbe95a7313456985d115e931362e385df0bba2b52624c37907ba12f41cd869d06921cdc4e7480b90161baa376c3710dd9293e1bc83dd097a0e6c777869d06921cdc8bb44bd86f20f7441a840d0e6e0ac425e901f1ddd12f61bc83dd106a103439b82b11aea0d0c6028a712296315c0ff8a4f097a1e6462492e1033531261ee88352296293c25e879906f202fc39b840d180a0ac46ba834318ae07fc2b58567023e055c6248065139d312636f86e30dca185c624914318a9312656c89fd22062a42527c37907ba20d42069299059e3dfa25ec0bf07ba20d41bc840d180a29c428e86df06c61b8c3728737056235d41a18c5703fe452c0ab8c8f0d0a4ca42cd819b08ca273c028810d00ca31245288a4f220a12f462a4c499892311c21f8c4c991f02fc1ee883506f21034602851d0e6e0ac46ba834318ae452c36f82b11aea1b8435283430e6a1e6c343859e98af103415880cd062a3dfa619c89f183530161bc8f1d01761a743698117230a0e6a538c37907ba29c41cd83990d3a3cc41a44a7194e20de41ee8835081a1cdc158901e94e30de41ee92991dde1a6c86983491e3a3cc2536c2af0e3e286a4f5cc1708c2315a0abc9eb180a055c60a49eb82be054c619483586f20f7439b81c1036a06ec8bd80bd016e042441a8c8f13d6) (q (ReplayFast.packedGroup 6 0x295438e871b1c8129565498a970ebe2a6a525c7331c86393c5368d008eb30e9452587710eb229f2525ca970eea29ea509c29d055e37ba4f5c0db1e3a17248a5837906920f8c1ef89b715ea047c8b98eed162213e44f0853b13d6283615b832493d71ccc4f58e3c93f7293452d850b14a127ae6dd8e470e3a155c53d49dd86f21c044db914b07c6036c1a48f1d22e6475477680d915ea27744f592e920f927ae5228a470ebe292a4eece8908c234aa4dbd14b07be036c1bc83491e3a45cc8ea8eed01b20c6c12d828515ea17422eeca57147a296452e875f1b5917261bc8eed01b20ccc20085c904b6177498445c981b2172497285dd98b2118460c45c986f20ccc2008349209a0de41a480b71e3a172477680bd0666101c7c180d9023e177410291f111d21a9663f8e21086e38b22eec1d5064a083c11588b28baf05c44ee45d19bda33ec83e829d141117261bc8349016e3c7406d85d084e3364c0a58e3e81b3036c05f83790666171413880d90dbe1c14364882309f613e41a48f1d0802102c20387950f1e148c05b93090b92174609c8cae8b93172452b89f30ba6094c52a45c98b9227f412985d9151117262f585d104a627ea2dcca5b147a0ec4506459f8b92441456c85d50bda2bea214c4290b3e27ec2e789fc8b3f17a4881442993fe2a442e98a8a867f0f8459340d9867e171406d80bf06f210a459c831d01b21b4c1a48f1d0b7217742cf91730d4a14742eb86231242452c1f18a1306f21b4c1a480b708b2019445949699cfa37ec68c829d22f12486084810508b1175e05f8b3901b21b4c78e85b90bba167c28e84290d4a45cc13883790692036c490831d067e0ccc4f586490e66298c4b48af5136e4a642eb86e515b5298e8ea873314c629c408484e9195e14ec4f08e851a4a29b47454a719d0239f468c8da5029629b2531ca1315422bc42eb8a8d167e0ebc5c54a13a3aa04242748caf158e175c47949eb8b8a0d8c1ad8acf22963d6c81f810908a926de4db84cd16560f0c5e849b797b20ecc5c0496994c6133453a85d713ed1a9636983790692171437186a507fe094c94c46a58b0225a48a5459f81b21b4c59c85c50d0a3bd406c86d31e3a16e405f8b390f22148c3c4840b080217741388379069202dc490833f01b6167c08f808900ca04e45678caf032e4a64372928f13c227aa2cfc27101b21b4c59c85dd0d0a10041bc834912420cfc2e28333021a167c22986a5207e2b3c94c49a5934a17542f689fa92d30d6c4b485bc8bbb16e413880d90da63c741bc834903ee036c59c831d08520cfc2e280bf0bba160421689ce92d319ec2cf442d8dc608bc94c85bf07fe011c21684fd228d17762ee85d5230d17762ee8969075e26964f985d714a925a65bd85d71589177655b85d7164916e613880d90da63c741bc8349016e036c59c80bf066617742dc471780ca26222eec7990382452c1f1835b06be17142ee811f008e1c5c7a986a91b6224ea38bc3e306be171438b87990d4e165c397893b8a4215ea2eec10d09ca1c5c2cb868908ce177238bc59f0c46120438b86ae8b730de43698349016e415413840d981b609c44908b39063a10a419f80d90b8a02fc2dc80bd0176083c0ea8649136e24ec0e08abf0b8a29c44588467082924ee4d289690ec21714387893b13f2289c53083710bae1adc26686ef14fe229420a88bd0c6a436249dc31d075e24ea324c6e107c64a622dccb39063a09c419f8f6b1e96036c21480d906f20d24456869d132e16e45388eb5022e07041ff81bb081604cc2d188f114262bf457486490e992bf657e8aff19592ba63b0876d17dd284e57485ed1771265e1bc83490d360ccc8b981b5080e07546ba45b986f20d2434e869b115a2ce418e8271067e3dac7a580db124203642e28333132e045c08e898907fe06ec205811309d204cc2d18acf11e2114c50985b90e99284e29d8b0914262a7a4cbc37906921a6c59c831d04e20cfc7b580d90b8a036c8e381d525320ffc08d84f7089222c450a8133132e168c6578a7e967b1db47424b39924209c419f832501b208148998428924310a419f8319045a24842f48b038bae26e2490c921124508b61ef86e3045a4a624d8c5d3137517268828ad917e21764581442981b625bc21485c9136224fa593c139032d2bd61f083ff23aa32ba575ca5913fe176454549b188520ebc47b49898382371a2e4c33f01b209c42e281f5040a0c745418bc910162bd42e445dd88de01422e4c0d901b62e1c45683b317d910a606c8f1d0da626d219fc0d904e207fc4da827104b20cfc0ff831f03e603642e489b306f2045c2e285e7131210a44e745c984e207fc18f80d913610cfe13881ff063e03641bc833307fe3a7c4d840d984e20de419980d9063e096412685c907fe3a7c551833f0d360d2408485c508b1172606c831b01b609c40f9824d03fa096418f8379022e02dc05d8aeb0bba172447b8b23927e0ebc4b745c98b92176c7bd89b88bbb17742f085db131917764c785dd13812bae1bc8117016e0c7c2e28453067e09d42378da68c9702ec0b640d995d6161c13885c501b207d418e880b0c962bd64e78065085310a4229464b8c960de406c811b15d622b413882b723da024c89840d98c9609c406c8013005e35d206cc58704e22bac32585c501b22afc10781d510161b8c9754abf89ee) (ReplayFast.packedGroup 6 0x1a0c34384d50d4602f405b860303820ffc08281090a46114436791cd0e5e3e0c777460384e21a1c09e829f01b61c6c0d0860322e604cc3418d7b08ba241a351c3790b4607047174133a3aa04cc7b5919a89ab036c13886870d060a7c39983c2841f075410742718e3604f40d080db06f21354369921903ee18142cd834911fa1a8c3708271126a1cd43cd917323aa25064a0815f189525061b1835f182a052c600493586f21c6c26a921903ee1b4c1a488fd04e21a8c2cd813d017e148c397840b1866054c61849079b062c7247ec71b06f2135490c81f70da60d2414f832507be45dc94c471b827a068406d80bf06f20ccc12d8b2f04ce466c77689890d36148c57a8e9089ab0a7c0d08379066642d426a86110d9246cc27d80cd204a075420344d594c60a7e09e80bf053e070428e8379211e036c06c831d053e0ffc0da840b09aa0c6c5808109204a1c6c47e814b182a241c68e48fd86f232f447e8c00920f4a6447ec2530c211c6e230829f01b606d426a81491b1d135609e8136853f04f405f829f09aa18662908cae89ab04f405f8521098f068406c8379098e045c08d844d02a1131e09e80db016e04e214fc13d01b622b405b8139027a0de48e681f5053e02fc1b5c51d195d0a7e456827183420de438b89ce8343036417980db017e0de4138831d06320c7c14f8eed06923c740f0836b034207042058109204a1c6c27c8b23120e133426a898286d7078418f8319063a0bcc1f8810d1d6a3d2c023836b0e3613e41e18b230f2236c43549149126a133c263899489f323a447584cf11ed068606d8271063a0c641bc829f1dda0a1478e81e106920c7c06c82f3017e047c25d86190d0e45cc8a591d507c61c6c58884f90a76068446f88e513c237ac13c88e08343241c0d088fc926b431c1d7896291fb23f41d788fe920f24e41d789668e37139438d89071646091c49a83af12c9241e4a283af12551c6e48883af1229195e10c91548c3302fc21684e5078628343c8917323a9139646e88eb11c223dc123c219048e0dc435b9152885b1e5441142ad8c924a64372928f187a316c60c829d153d0a7e138869b0d921b4c216829f063a02ec1a180b7063e0c6406c80db055a2bd494c813909ca094c30a44e584e21a6c369842d053e0d0c06c80db01760c7418c89dd055b237c15686830512372c67d429f863e0c6418e80d901b60de4199919b0e36265c1428f6b02662c0446f85d1246a284c14f448794a229643b68a5a885b1b4c34d8271063e0c7406d8379066610b48cd871b0b463d2c0e08eb5022d10b636986cf04e20c7406d80bb068618c41e188df055b454415782ac84e3036406d80bf09ca1ac436786c90da609c48cd80a1017610b428490570a46070430c86571522295c5328a93099e121c3d888a70dd61d543ab914b07c62a5232bc6570636237c47283b111f121665078a3f076229a232bc5090142195c46e88eb11ee23e481784cf10b2121a32bc9f314b228f452d92dd205e1dac38691bd0e41186629181c1141a186418d83c3878625c41d7894087870f0c1d9892e8c2f217c71644bd9cce052c6cd442d89ca1b4c138919b01761b24367869b01b60ccc216861906363a4431983e308022bd4525442d81b212f471f427189ca1b4c364869b01b2036c1bc83330686241c30b871b04e207044fd427189ca1a6c36486d306860ccc1bc80db0e36185c48386a101b228540da8271026e027a138c33306f2036c06c84e50d361b243698343120e185c50a81b507fe4a64984871b026610b432b8313059e09c42e8465783aa0c942e4c203003510b6199837901b6139434d86d306861b3c364871b017e03644838617142a06d409983ff25324c24205869f001e0114115842d1e960adc32b85c8942b1c6c4fdc11702a2022412c8fb5230a0cfc09985d6920f036406d83790666185c38d85a30382045c04482591f6a461419f813514b91c6e0dd8e9b022e09640168bf91f6a0f8450a46578c92195c0498e3f197a052c4fd45c98e66185c32885c90cae4a6462e8c59185e052c3ac46579f061a922e4c0930b9113961bc8eed09ca0d24084840b204a185c06c90fe8b9332f46938d290cae2aaa272c3791dda1724272811f0e36185c27c89068c2f096c30c8617040a298a483c0bf1e3a1472296c9af133a14b448341a1834233040a48d7894db0ac4142471b9e3a17241bc84e50692036c82b80b71dda036482c871b0d4a11a4506833f0bad1c6e82b8a0d11d1139627283790692172406d9057016e3c7477680d9017e022419f871b226a297650685d79b2636f469d907d0bad1c6e1bc810d14ba096438d861714c708b41924a5d8e06472c3cb85228e3709649728333040a413430c84010e0513961bc834901b6172478e8eed017e0ccc15b84e50e36047a506ca0d263632f2506c14902a636024eecd93029233ea272c62d0b2e499c8a5835f1fde13947fb49b78dbe1b843cd471b86f23bb47a782b7011209641928eb507be08ac8a58f9505e117261bc8eed0b92452c1ef89b713ba283438d49eb8b36186238dc0db1e3a452c1bc83491dda2bd40869025136e0f8c06c871b1496393410286188e371ccc38d49dd8b9226dc8a583df06f23bb44ee89eb0c32081419246b394ba0ec45238a1f0d6627c252ec9ed140a2864359c2190d65292e3998a4b0e37))) (q (q (ReplayFast.packedGroup 6 0x148c33f86831dda1a748d98133023e0ffc3a682310d46091c3b682538ec22a6a123c859099a29c2118ca4114f608a61d88a1083bf0de4776869f016e02f4032810522960d6c00d828903bd027e3ab8a7c810b0de40258eed0d3601a490c91b3016e0a7c09981510342036406d8333010a102c203809f023e02240358065067e089c08b86110452273a113c2cf25e9045e04485d6813f0de40258eed010a100434e8069239e46cc0d084f7021a1e6c04f81170ea6088e2338452822f01a404f81a1021a465204fc08500960de4776869b0666101c200921900d23a44129926a810b01a402591cf23660a7c0a881a122e6021427b84e90212452c1f18759044502168b9837900963bb43508069017e473c8d980bd053e05440d080d9010a045c04f822707fe451c0358e4d2332452449d8222844f054414f804b2366473c04281a1022e027c8b983791dda1a8434d8069243202dc05e914b253207040828223084e11643a086108447278429d8e46822f0de40258eed0d3a0f8c3a6846b0e9d027e52a876b0eae2a52042c04b236611ea025c151053e012c25d8085204a045c04f88f6822f0a7c0a880bf11d5027e02584cd013e054414f88ee81a328fc52384cd1481027e02584bb010a40941bc80bf02a20a7c0348343017a06840e089890e2e01ac4e781f501a22afc2bd91991f86148439786a91ea6450a042c37902a20a7c034804b097602dc05e81a10816047c0358065010a027c3cc801b01a302f405f81f503aa4bac3729142813f01a4025837902a20a7c0d084bb0816047c032825b01b602dc044833f00d6100406c8333139e22cc0fa81d50c92101c372928f13c20ab434380d0810b0ccc36f87050c0a101c2fe81d50462083a025c069016e0a7c09980db013e042402583e1067e11b40cc404b810a01a404f81a109d213dc02586e703c202dc14f813302a2036417980db017e0de4199811704b6088c11389cf116607d40ea82470c92278429d8455053a0abc5798dfe88ab32ec66f8c17071e101c56f8d24844f0c6411690550c21088e03480850342027c12d84f7044e088a12dc1d7139d089e1ef831300d202dc05e80d906f20ab41ef8363044d088e05f82f301b2054414f81e10096036c0d0813300d2027c042811709d213dc53689cf03ea0754123864913c214ec68f829d1bf9021614f813302a2036406d8085022f0c5418d825b14da1742042c04b0dce078414f815101b20bcc05f8085098e3d2a068d0b518b50216034809f021a04240d084e909ee012c37380b7017a0a7c099815101b60de419d908f01a20f7c18c822b22964bac324879b0e32021482c8116810b021419f4117a51e27845ff8c17185a30ec00f883681a302fc06c8151053e078402586e705e6139204fc04b0dce078403480b7017a0a7c0a881a101b20bcc05f8379013e07dc84781ff00361c5c032811f11160ffc27280b7017a0c6411582230c921b9494789e118a5027e02586e703c201a405e829f026605440d080d905e6036c05f83790666045c0688455013e0f7c272424793da283c1238a04813f083c81a9299013e30a49438c3888ab07cc4e740d180ca3d2c08f83ff01a1045e37380b7017a0de418d831d03ea045c00d8065023e11541ff929888ab02dc05e8f8304a6184422a404b80d20d0c05e81a106f20ccc025847b0dbe1c14302860f0e0617f42058407023e0754107806504630c4c118447b853e054447b4117a16a3152068c25b18aa4c2204fd035041e4a64609829d1871012e034829f02a2068406c80db017e0de427b84e9021213ec53c8a6f14ce291c02586491532149c04f86910d7e1af45418a97211e07fc50c89ff01a2452c94c87550f221b8c1ea8a911516230431b821b110e16ba068ca8314f229bc54c8527148e0f841ef853b14da28ac13c8dfd19be166c509409f853e05440d084fb09ee29e42748a6f0096192454c852701b6291c05f8a6702120284099809f07c20f7c4f3853b14da034439f8d7f094a218c2ab88c507a9027e0a880db053e068427d8a470096192454c870f09ee29e42748a6f0a4e0cbc05f8a6708f61b7408480b701420de48a592990eaa1b8c1ea8a8b117e23043d8888110c212242bf873f0a162a0c4f38a97211e22cc0ff833f010a1e44192404b82a2036c14f81a109f6291c05f8a6709d229bc27b8a79021202dc050835b03aa452c4e7875500960cfc4f380d10e7e14a443188c507aa2a643c18a970d7a142c2524069853e054406c82f301b602fc1bc833323360d2445681e10d361ac43648069022e04741ff84bb02264c2410b85a3013e1a8e57b8a96813f455457c406982660de41a486a1013e1b4c0d0829f2336054406c80db00d201948c286a307fe044452781f500351a8e044811b067e11342eb429f826605b60dd91c88267036c09980b7017604e2099c1a1017e0de4456829f023613dc099851b02d904ce1bc829f0236068408b806b097602fc1a486d30d92466c0a880d901b6168c4cb81328b47078417984c78626139214fc0db04e306d40dd813682a3068406c80db06f20ccc09e829f04e2168c263919b0692265c35181510d361b4c1ff93090265131e2d1813d01b6475482b81b5098d088e1bc929904464b041924603997a052c68e45a381b209c44ee44d5827a168c5804271827a068405f837904e2) (ReplayFast.packedGroup 6 0x396c73c89cf00ca23a42198e6484a7381c71585511c6d087637b84eb0a760ab210cca2113b6287c5178a2d144e289435f870d0a561d6c28591c3055222fc4608a2b10e22184390873f0c3a288c51484eb0f2a4092035c23104b605b4028811707c2021c324804b01b6070418e84130eaa1e5c4708379017e0f3c84782530432290c4f28a8714c22a045418f030a1a23040be88a913f21bac0fc90a520ce01ac5294219843a23d20bec70d065e1b5c10c837123a6229441788bd0f66470c868817502fa35dc1618392843b0de405f83cf211e094c05f88fb0c3a1aec31d8f03117e23044618867110e22a444e821d0cea0bec47b88eb21ba12fc2c7857d11da237447985ff09f1094e5248a9b145a29a45428a93152e1c3c35f863b0e7a230445490dd23a612ec2678a01023e01ac52d423184b605b4028811707c2021c324804b01b6094c2c384f7091208c40e0831d082618cc3aa84cb1492286c54982790c3e379c14287288997132c3108ced0e520a146e944cb943a285c31d8f030c3a41a433a4231817e216435f84f70b0e148c11884cb0a1633a46c4850f13b22874504852b071e0aa46f08a19050a46ca287c29d05123782265c37914922a6c2138a1b055209e454b86c923660a1466a8de31bca374c29d86330d0213ac381448981b6021c028825b02da012c27b80bf10b2122414982a705ee0ec418e85230462132c28588f8855313343b082a889970a2466e43b195260ec4522448980a2096c0b688de88ab23e447d875711ed0f5620981090e05094e12d816d00a2045c043864901b602fc1bc873710b21b4c90c8349050a0f540e08403254e042411890250d461334244825312d10f5606d837924321b4c1a481ff03ee02fc028825b02da216408b83e10c92012c20983d50f2e148c11884cb08aa1bdc275853b13c2347c2308e8288ab02fc291837924321c142cd845511f1139627d86050e09132e25d84cb0e0a18142dc43d58096104c0f080bf01b6014412d816d10b2045c1f083cf010e19241bc850d07aa12ec08f89cf0d46019426785b887ab1d5427b83d50a1e2a5c50084e51435143e3aa86b30a1e276450e89ed0a560bec7a38a108a1f0ec417a89f089ef287c51683b114090f5627b83d5143e0ec4516450d8d6e1af454b43d589ee0f5452383b1152d0f5637584e5114a27c450188bd07a913de50d8a1d1432470c45d86ea89cb0bd432b44d586e24332263c8e111f60c6447a88dd11e2176c37644a591d612ec812913e8913142c73e847b8eda1d6c54c44559c6a1c7c71d442794f627a42958a9a880f27e452985eb15010f0e4d28aea86d723c447b85e311b90cfe19f85e51ffd0cfe54185ed13f1096e05f825b03763bcc19f851b0c950d0e14982c1153a2c342958b0a867f012c12d8379017606ec08d84130ade192a18ec1c124ed0c6647788db0a5623ea173ca79148229f4154c6eb11760f5214fcabb14a5096e06d811707c204da028c11707c2036c09e8137017e012c02881c108261e4c09e861880a304f408b83e101b602fc028825b23aa0daa12dc11707c2036c09e824680a304f408b83e101b60144123c13709a908a609e850f233d089e6ab81471b11077e6ab815919d106860a48ce88297057c0a58cb080a3036c324811707c2100c0d08109204a041405f81df08da01420f1c13d12e2266c8cf89c7024a13346d040518a7602dc05e837908ca01448a4801b0d421aa4776873103ea0f0a0efc109027a47545848133112e1a84354873103be259c1d989ac83bf077c29589730766272a0efc9031216243c266850d0ec239f2099c52d0266243c2938904834304f405f851c82a334540a48da2826714a429589a2822f021c06d837925321a6c776928506f2012c20692990d360d24082810901b606d40dd91d50382103c0438649017e045c34d8eed251e1b7c3728133185230b45fe8c23184a0a4c54f908f03f22b741228c2f216a1e4461385230aa230aa099d28f0292305c4a086e50a461cac60d8c0705760aa454f4117a51e1b7c3728150810f012c06d80bf06f20f7c2069299038206d40dd869b0692042408b80170266021c173415193c2314c6168c3b071e0342099c3df25321a6c1a491d51dda1b7c93f822d0c9204cc4a085231f7a1e4484781f90c22202c4ee4133a51e1b7c37289e12286314a08bc37900960f7c94c869b06923bb412d82e708de0ba206cc3df04564a62042c379016e160a034c53f0aa9012e14f81a1017e012c8e7808500d2070427b8799127501a60ef8085063e0c6418e837900963bb4358869b00d202fc90c91cf23660a7c09981510342036417980db0666045c0f18229080d045e0ef837900963bb434d8069016e0a7c099815101b2036c19982470816101c08f8089067e089c08b424783be021418c831d00d20a7c099815101b2036c8b98247020a0a2408b42ad93c23912123c1df010a0c741bc804b1dda1a6c14f813302a2036406d811f07fe4a64114c2270ba1077e042831f06320c741bc804b1dda1ac48e791b3243201a414f813302a2068406c82f301b602fc34381df1312091c0f1c52322e612ec274810922960f8c41a8859158e078c15682291481078e54b8a1b145a078c32b42ad8a76278457b850b1679091e14f804b239e02fc1bc81a101b605440348085063a0c6434381df1312)) (q (ReplayFast.packedGroup 6 0x1e0c0ea80bd016e4754084808700d6036404f804f003503666c5814919d501ae8ea920102960684035408786b610340848105036a06ec8ea81d5081e1e443c7878303820d8c043801b207e08bc328809f01b214ec7a992010d521cd422889eb0b3e1a9425e8603131a199c6d540d981b204248ea80e5075e054458491190e5609e204fc52501ca04ca043c22b0035019e0318379009601441ad840f01b6019c36491b30f0e1e541a48087013e045c0ea9176822f0ecc06cc91512da0bec4a2409f86f2012c028835b081a07540dd81c1017e148c1b180db0766273c06c822f0ca208a44b9896d128a18ec70a408786f2012c028835b081a036c0da81bb038202fc291806312e2021c8cf809e810f0de4025805106b6019c3648349236607542078795010e249a04fc06b024a2432043c0b7017a01441b189c300360bec06c895080cf0de4025805106b610340dd81c1017e148c06d8067010e25c406d896f00c6036c04f891481a31c2c29583db10e9027e1bc804b00a20d6c20681c101b6259c06d804b06f201441ad840f081a067c0da851111fe1af43aa81bb099a135445288a7115e220c438887b0ac6157c295809f00d638440918109044d027e1bc804b00a20d6c2078755042e036c4b9878912da17a433582fb0cce1c844a28695045a16bc4b5408780c60ecc1bc804b00a20d6c20681c1135a0de4025805106b610340da890d00c6036c025837900a20d6c20681b50376070405f8523010e475408481e2810f036c025837900a20d6c20681b503760704123406b9b1247540ef4067817e266c03180db017e0ecc4b2406386f2012c028835b081a06ec05f88eb06f2012c028835b081a06ec0e080bf00d61c64291806700c6103c3aa81b5033e036c28680870f1223bc04f88f70a16133437588a7115e21c443d856311ca23d446d870d08ee14a439088e911da19ac2748e10813f1c642868755033e142c47b84cd0dd63d042af408791de23dc38c850d017e046a035c06700c6012c02880db06f20d6c20681b5081e06ec0e080bf11f21e0c47782310431019e0318379009601441ad840f081a06ec10b836301b61b248d987870f2a1e3c1a481e103aa0414084870500ce0f644e780d900d6139447c88f511c223ec478888511e501ae309908f0b3616e470d8c752306237a033c1d50db1018e1bc804b00a20d6c20685c500c61b2438281090691018e0318379009601441ad840d03760daa031c5c506f2012c028835b081a06ec369921903ee08241a480b7020a04243828f83139e08bc22b83c280a3012c06d80bf06f21924043811707c2014412d816d00d6171403186c92366208c38285a1085a0d243cb878f09f60434291827300ce423c2dc8ac70bd60ec450b40678b8a09cc0338ae51e760764066862b0575019e2038ad3178a27f2031c06b04b60214025809f0b8a0de41368ee500ce018c80c409f80d6096c0b6805106d6096c03585c5010a027c0688065084a114a068c3791165027e1bc86d30692423c02580d1063a027c03585c504b605b402883c31dea3f448958413020a042408f848711ee17b446e40d180d6096c0b6805106f2034410e921881a3014412d816d00d62f2421485c506f203441a4869f15c9034604f806b0b8a1924025837901a21c5c4e78423116103463cd89210825027e025806b06f24734456809f0b8a07cc7728063139d027e043811700a2096c0b6806b06f2473402580d1013e087412983e10c92131c47b421d8b8a07fc2148ee10b022af204fc04b01a222b4035825b02da014405f87910826027c311851d0e65027e08485c506f20414139833f08b20a7a035c379009601ac36788ad043a027c129c25b02da014405f823191d61adc47b421d8f1e0f52101c041011505f62cd8610813f012c03580d1013e096c0b68051022e0f8432480db017e23bc08dc31911ca05f447540d183821e4c209409f80a2096c0b688f680d702fc06d8649022e0f84028825b02da0de4118908f00d6080c04f8a4313ca2a1c5308a8314e614ac28682a8813f080c035825b02da014408b83e10c92036c05f821d01a22b7c129847b013e29e2068c0bf00a2096c0b68203043a046c068421d8d6a1afc533411b817e036c324811707c2014412d816d00d6080c08d821991ca0c6447588f702fb0aa447d411b8976297c35f831905cd034610180bf01b619240438117079e0f84028825b02da0de4118908f00d60864025811f023608740828eed057a104c358879b0d0209b40688d1708be3982068c52301a2094c156828513be29ac533817d13e90ab64f18a7913ee05f453e42858a1637142ad8e6684a72a6c1428a688237096c0b680bf00d6148c028811706f2046c20184a504a50a162138a7b05522a5a129ced51a31047e12d816d017e148c028811706f2047c2018253235639f210ec1f5139e0414023821d0825094e12d816d017e014408b8379023e100c252421d8f3607e40fa816d06f2423c1f0821d04a614ec722868104f30a3415d425387c2452407286ad08da11ac4e785c300ca4a1430a85d6843b149407289e0840701ac1bc8231211e096c0b68051022e0f841af80870c92012c05f83330d9246cc1a4820303ea07e41ea8f290f2a0874382811f233209e407289e104a509e61f0853b139e452403286ad22b6184a129c52304a6) (ReplayFast.packedGroup 6 0x83c111c45f1c65083e0ea854b1c6106861538e0c822f166c87f400f805a166c8c986230c52166c01680d50e4e1cac100801108b2045c111800f0a2615c4270848122de0d5c1af836308220cac177400f8b3600b41118597022e202422c84bb001e004431186cb0c5200bc10480d5041e10c4393872b06b2080400981e1034245bc77f84a70902127425482ff1c4a387c71091d11c450bfe15f82ff0686212c3ea83a51d9a31f4641921319010e9669c8d3f242634f21a1d01321c2439463642ff857e2ebc69d41a186ae0d7c1b182f105de0a2c19584111f7e303c0d08c2118ba056421441a183420bfc1d283bf12b906860d083430eca1dd45ba83bf15310d0e1a1875f13550d0e5b383bf14f906861a18b3115722cd458a821b0ba61ae48aa41178c4618a410083250c0e1cac104802d0022166c22c81170a2e15c48768413073e0e8a08bc59b005a088c007872b0c4618a410083251c1a181c00880d5041e0d6408b81a106b70bfc49c83438eca1dd45a442ff96862d143b08b32822f181c64a8cd519de0b2c08b41a1853a3772007c0110c461b2c314859b005a0354107872b06b20804179800f23260d0c30390ed0a2e058c20982ff03410d0e1a1859b005a003c111845905e6004431186cb0c52035410784310e4e1cac1ac8201003a165c177836306a645bc77f840f112a129c27090bd05fe0d6c6658c6b1a4a3284695824522d90d6e1538fb88687166c016800f08b20354393835f22de0dbc22941a1894a31ac2448d2a801f0bcc00886230c52166c01680d5041e10c4393872b06b20804009801d001e165c7de8343073e0d7c1ad835108f645bc209927f07c2116411185711dfe129c2de81a10901083e393872b0b36188c36f820f21f245bc273848086871c9c7aa862900263ef417986230b3600b406a84310e560d64100801d001e00442cb847b0826103c1ab835306fe45bc22c82230ae23bfc25385bd05d23fbc28081b1034312a404584a5095e0d0c243829319c233640d08ce28687319c1a18c60895f317c64e8c931932418464f44a5854e121e49e891105f624aa23dc62900263ef4311859b005a082439583590402121a17fc54308f6129417f8b9f172e1d845d144a596862c7c3bc8b3288f7150c23d8acc890f0e8c28b8223090e0a9c1498ce319ca3384630866107ee09145654487890e320c2528dad048a2ac41d08ab4894b2c6c55983051631121e2a183f7163d0d661ac8209005a166c31491950446121a244c245102d121e388802f002212f21acc711041200bc0088629090e0d643958783091243147e984b28913121c104802d0b3618a43658489095d0d6624387110dc2082401685970b3618a436586230e9e0d648b784a5095d121e23587110dc20824016800f0b2e166c31484cb05da0d641f1916f090e131a265c783041200b42cd862908ca01ac263c93312b20ed44ba44af8e2200bc00884af097b3bec8628fd30e561e0c259c13b02d60e8a257c4b30e561d1c32791f5095d12ce41e84af92b2258c1d48932894b003c24381df0913119c035448788620d6c3a485bd00d612bc217447b87e22c142a087690dfe13d4564442d8b8a441c770842c88ef04e41c1c01905190b9e16982e6842f0e0c10b447387e2194c182881681370d441a9834f06ae0d547ef40438086026a07bc37301ee1adc269437d86fa0c6c207413f9a920564660813f196503e607c804a885b2ef456885d31775109e5c88bcb074e2df202ec03501e20172206c68110b9101e34087230c550f66395868518850f56151829119ad0f0e16082c71be10ec627f860b0a090ebe372927c842f088410b4393847a0daa1c6c2c31ee10e065ed8bdd0ede2e5a1bdc5730d0e1e921bcc7530f3d062e0c591f286d70a8c16087aa867f19ec317433386aa0d440cd432f86ea0df4108432d83b60b7c14342518522094218ec23b004608ba18cc35b06a209ca05dc0bb23350b9e9408185002a022a16ec3f705420c2a038c67f04ce0b7403842bd82ca47f4360819a8577011c2258072854b0acc804422d854a08ec11642ad9f7a18ba154d0f51e290a7e78a817f0122421a142c1f3206d09e622f8db684e3198412291a084b70b1c39d864484a716a4128c2c3046d091e161825084631a04803422f8066394c3e58ec8845b196c8d04229808e112475a4227887e11e210fc02f0c0108761c0870084330fac7d7421787d6497a107c4ef0d8d07f627686c681eb0cb43f080f483ef1b241bd41f381c6448a0f1c47d0965077e77d862e83ab171431a87550cba1cec77d8bcd17e617542ec8bf71e262c12038c071008a010c945407180de01c412a8ea8836b151c21d8472834316a476d89bb0bd226e20b6c40b262905463fd81e682972c3c7d48ba8823f400c7528fcc8237007c95041179296253c3b0895281b70ccc19c8ed081b30b1c7d040bf9d620fdc85040bd92be0e844b840b79606270204fc09f13fe29642f58a90813f027c4f985e713f9027e2f685e914ad021e0358918810b1d5c494406780ce33041c68ca480a300b4028406ba2121a92033c15f1abe05346dc406387c20f7c1014051849e083a025c05100c6087c8cd81fd009602143a0404b81b6012c1bc805106b609c4206406386f2012c028835b081a06ec0da81c1081e036c05f833300c6019c36791cd115a))))) (q (q (q (ReplayFast.packedGroup 6 0x104c30540a799f231942268bad17561a04680873b07f62ec42678b8c807b0a6c6738cf519f6199c241829b03de224c67c854d08f22154428885710ca1ee43fc850b18ca0104226803d0b32430c680873b24ca0fec38c87810a4204f492681ad02ea03dc05080a7069616fa01ec4830cce224c67c854d08f221443dc850b18ca113442b87f910aa21942a98c09181a07bc2af86371a020ff42148413194a1cec93281ab22ce1e045c780e9007a1aec1628239104918de33388930c6e34542a69253196e4af44808e628c6f3bac11991668c4311b464b461f8cee1cac2b789b71fba19f42c987431dfe430a30ec38f12c50efe21b903121560efa2e9c6670ba5186627a84708c230fd4925460f87ea0fe4706460b86960cf45ab419786ca0d7c0cb928e8c0700a41324601a3023dc22ffc05b0cce453a2ebc5d700b517f63968e7a89eb1594395848b0d021bdc4db879b091a13d47ee43839dae3ac40b782bf070604ea2fbc3750689144601482a10a2117c60058eb28bcf1b6c36e841a8a23053c28843bf886e0efa2f2c01121390efe2ad869908f20efc3da45e3a12217762358cf88baf42ac8a645d39d960b1c2e8c7d30b93154c7a845c38aa6459a2dfc41316ad16f6159862e8b5f00ec2d745b9889a4512253c4a705e20d8402590da894f096401681d71e6e273c25345af85963c9a123c293048d014612c8089056e1a0c8dc859b21660c940288eb68b5b01040eb82b50c0e492410f45a3852e3e122d0c2672125163e8ba931c8b07034c7c94581a1ea3fa2172d2430e4a3bfc28e427b886615140549000825b0e3c0bf901b0f9a1f9c767827b025902ee1a591b30176124c28342e19f9e1f3476782c1151d0a161fb877e8433181c0eb924905c20b9410c82848aff0b04149838f25ce3f3a13dc00b04f515f619e895c8af713841c7887e8abf1a047ee4557852e42022aac52921c1154614b8ebc8a8700d4755884100fe49cc8fd454187ee0c3a29fc4d30b6a0ae2112c2250bee3b8229bc66d252914b636a8ef68a230cf49278eb287df1d743b189c6816b14940bb83ee815f02d400180ae8a1f42b484643ab92da23d41d5895c86ef0fa4235883c83ff0ddc0ff92188a1b167c74a8bc88a1710dc5d244fd888645aa27dc9b30bc6270227cc1591ab10c4e18992aa89ef10dc63244f58e8a3c12276c3551e8513ae1ab835f081d101e2cd840687371c4c1cd41b3836646cc3d2439b87ba0e6a274c6df0dc21e72273c4e7058e0b0c69844e79a6a0b2c6ef427386aa0d84139437386e61bba272c2eb07ca3d3a271c221240d036e06d90e289c30a4c94844d5887a4182259c7670965134e2ca8ff8899f0f8c3c541358d8604d2266c3e325050b3615a92f280fb007c03e405580020152132c29704c9019603282cc89971a0c66944c784c230d225ed2e51ec112ce3298bfa895f197c2f844a785623df20c3cf67030d0cde150904485b30cdc16c44a59ece3dd2244c3dd06ea103a208c37507ba104207ac0f502b2051c65940f59a86052465240cf819e03d21efc3df05d112062d68d8c88f7117c702442d84f23302215ce050787117c673413f827e10ac1e182cb1bb910ae69782c31a6510a61fb83f91b65108e1a98aee87fb0edc67382a119990f8670d8c7718f610cc63c43bf9d56210487743a5803e3c6a1d1c00b03cd0d6633886671d190d3e806907721cd07d60fa85c8868715a4773433985fe44f2060c51b0182147a17fc339013a45ba107ccf708b633ca104c4230b75045e2cd8cfa814b19b4706400f822e116c08b800f0149045e08b800f1c5108060498cf2826b1e3c10e411788c233ca052c45f19ed003e016859b022e0824007809f90be31e42228e26801f166c311800f014a080409a81170b3e00b4104806b0dc600bc1078fef013e38e46088159183d083e28c842b09f90826311800f040204d408b81d59232083c4c64135814a003c393872b005a08042cb859b0c461b7c78090f9069e0d4c1c3916f1dfe13fc25485bf026a43fa09fce0b078634f209ac06b026904e622f8d00826b262c48c85d313190296393872b0022166c3118513014a1b7c78090f909c60d3c240916e814b188c2cd859704021cac00780a5026a144c28b81d50e4e00bc008859f013e08242b88139027d083e2f4898e84131b8c00885970b36082424080d522dd082621583fd096d04d62b291d91dbe167a052c517001e1cac1ac802d002600442cd86290c4602942b285370ad23b7c30b813505fd0296289851703aa003c3958209005e00b4009859b0c52083c7de839f074602947838a0d11c63582052c3a30ae2185c1a181c1014a327468f8cbd154a3382052cd6102b20294526434383720e8a107c51703aa003c104802d0022166c3148135027215c40dc8617098d04e6314851721da2b8409c83e5026a144c107819b01c2120217fcfbd073e28342ee420f8a2e1c9c314922121da04e409a916f15c20f941b2819a83ab1cac2cd81d51dbe003c100862308de11a48bf820e83ab188c00787270402165c2cd846f08d245fc06a81d51dfe1b7c107c59f21fd0756237859b08d245fc311800f005a01ac23687270e56080400886cb022e167c36f8f0122de0d4c24084e3085a083c0ea8d111a0e4c4469641d583aa342c6828d230cda49720eac1d50a96343a107c6cb2242) (q (ReplayFast.packedGroup 6 0x17f666b83d50f550b1622f803d058a17ce32f867119dd0b1622f85f31126325c6738589007a08f421a854d058a11e22f9d11308be33fc64b846d19f2117c6738cf5007a16a411e845f086a171467b85711b9e491465283fd067a192c2a988990f5e0c3c31f85fd0be60fc439c8d010dce1cac3cf464b847a16a421a884910aa404c79c916b0012149c0f3863f10521fea2fec7550a961cec3468645138a26a415f8539040513a60448c96815310d42a280a90721135e33d82d505660a1c7ca88b1053d0f4e24a8e6307a510762ba90f0853f0b54867846b21a900f601e90fc81930b4c1598f9c807b00f457340a78122051c059403d814e117c327829f014e135c064841708be00f420e911303de1a0c01a843700a6105c2b484e919e915f6428915889d311442ab8cd7054a15f4680441d88be07bc20b845f007a029c06480d522261a0c2fe84f5221a0d2c6808ca5067a198c4ae429f814e117c31040a78b66117c67c84e9014e135c064841708be00f4889829f086e33d473f85451fc61074652927919650a7e03d8cff181e175c65983d3194a03d414f45d78d0603542b88163217a3fc428f848d092635342eb4543806a3aac2a18ed71fd220f40b792ad1965187676b8fe902de4a4c65945559d5621042aa8ed689d3029c03d84170c6a11c2053c45f014e07ba206c75f1325029e889845f192e192c20b845f007a032426b8cf9082e014c21b8635081a1a0c01a80a71a0233d4331827a814f15c40538d00881b1a0c395840b217610342b984e90f420acc2528fd319ae32cc228861c8c9711bc67f44d788be135c66646199f6e3ef22f1c2b30bc5029e2a580a689af032422f823508be33ec22f8c6508be07bc064841708be00f422e86190c96325c59d8cd709ae155c327c46b19fd135e2198c9719f2335c8738fe30a8a07444218cb3052e135c767816302de0a041c581368c97192c2b48cfd0d0611ac1528cff1a021564053464b882e33f47f282d508e1186663288a319e917fe0b380db0685178e0c9932905a6005c045862f030a405a2bec5590cc62ef2206c68308161cac2b9840d215e16943d2450b87722562064c3c308be032212ad03924360f4a064c5e3082e00f466681ef19fe33ec333825519ea10cc22e8cfd0a1615f4632846d19f2127c2a284790c9221544268d0111321f7c7b880c9057e05bc101457d806a09ec2c4450b8866199c20b8c9716763b2c1638cc70fa614f42ac8553231a34041fe830b0e721cac34083f10f41095667f8667181e302c2b8845d19fa142c6328111089a17fc90d9139194a09a412a8f2504063b140e58fb10176103c340857c8bff33fc3338c0b082e325c76582c70fa6154c30c82dd1a01142e2b88667086e00d42ff823b0a160c743de8c970aa611b467c854b1a021bdc395868104621e9414790048c9315cc395899d0c7b478c28d42e385c606360c682028bc7117c2f1863b88de325a2f1c45f19f6117c2f185b3082e00f467a8ce708ba33f431bc5dd086600ec13d8fe30ce632cc68081631e5d178e22f85b3082e00f46058ce708ba33f430f86771a0219cc2f1860b8a9617722f1c57113510a360e7828c8b67117c0f745858b6616120add03b0a9a056a2ebc72721da1abc00c88c88ba729dc23845c38a9611e22dfc7d305822e722ccc7cd0ffa3af22c0c29b1ac9133e13784ce8a67153429987148ab716a42d7453390a645aa296c029216114460eb82ac899f114c48c44298076160220cd30d25450f4e88683bfa0be3c6493d42c58b8621520d5c105251a47ba0a1c6630cce3832058c005016103a63409024807b224c01e80e908de050a0d4ccf91cbe325a0a1c4330bc6325a074c89303de00f422e8ccd08de33ec67e8e39192e11ac67a86770c3e340467c855d02ee4bb43e887f701d231941fc81a90286053c6599039194903a697687d110da1f3c41587cd1d9e05dc2ae803b086e175c8fd8ce70b4e14cc39c8651057e0b545478cd6807b11740f78893007a03a467e8cff199a33ec0d5855b007610cc6638ce718ca1a0c13382c50cb23404152855719ad0b1642688571d561fe476c8ed71d624224659816f057e335c8fe82b3194a0c8c1f8924a8357008c1df40e999fa07bc67f803d112638e46668cfb0ba6339c67a817509ea03a42ae8d0082eb01ec23840e98d06159427a8d01014f198c4d4403d83de224c6668621007a33fc0538ce70536325a053c4330cce495c42b87f9109a1f7c42088550aa6156c67c849f24c2106c65986111ea2329431e8165244e3cc201ec621199a33f464b81ef19fe224c14d8ce70cce00f421b8cf519f603a467c8c650a9a01040538495092632940ba856f0dee1cac34087a50a5a0cf45b141759a020fec65284130696053c19e8a330a2a2d6a053ccf90cce029c8618cf91a021cec1fd8ca508260cf45c98b5925b61d2a074c483086e33e4632804101d2430c68040e987f61cec2a6843718ca303433383fd014e32940a7833d01ee20643f98831118e03a207bc7df105214bc20c863e81d30f141e681ab22ce1e0492681ad0d7a0b1411c83d2814f153481c8eeb196608cc929881d22cd00f60f78cff0536339c449803d19fe33d467d80a70a9a33e2053c66708f2213c42880610ffa1ee428580a7092a124c6528c65089a03a42c3851081d332942af8d010852) (ReplayFast.packedGroup 6 0x45c7f6837103ea339c3398d0083eb07bc01f819f007a066c08b8fed06e2183c209897b0cee43fa0cdc1ef007a066c33681f5056e3e5468041f58c9e066e01f84350c7600ec33540df805e05948fe809708de1b040cd80df1f5a487c0eb81f520aa43b43184219981e16b466b403f88ba0a1410c803f112600f41c681ef04f633f410c803f112600f433d82b71f2a476c6808cfb08d633e42a1884d083909ee01e8893007e09ec10c438d886e09ee67e8c0f05b2319210ccce708ba33f410c828503de00fc31b8892843338e41d8843703de00fc142803d19ea0864755884d04f6166c2af8d010c16453213dc285086e08643e7882b21ca12743dc8417112607bc2b8805319f6114c338824504f6263402f838d12310ec614281ef007e224c01e8cf518ca0b140688cfb0ce20864755884d08f209ec3058d0084f7224c0f78571181e0a1401f803d1f2a0dc415a8fef19ae058c13d4219843200f21c6c0e707610dc633c8fdc858b0444016859b04c219dc22689eb0bca3e6437e86f525120d22142c63b007d09262b890491eee1254395872d06821c0428042199f9e092475841a9805a0ad410c403f81d600fc67f40cd856a18b201fc03d0352476c449803f035207bc1628437007a166c64b828503ae0ad43038f4f0c620f9439682ef21160d4c06642c5807a476c01e859b192e00ec632802d04c246e414284310866339c66b8cf50cce3b2408887d31f32179444c9289248207dc95c42858076339c66b813f0cce3b2466387cf0a7a4634415873921ca12742938cf90a76062413dc57f196506a601f889303de06a487f8035086e00f42d4865f192e3c9c2d78249857e08463038cd6835333ec0d4803d082e10d42d48211056e113c632802d011e262a0d4c03d04920adc0d4811718d2471c08886f08353092413d865f0b5210d401e82b7082e15c471c8c650352303c016811104b2465c2d783d9011e0fcc75d88490cae005c75088990c7e437c26e427b8b5200f415b84170ae23194016808f07e6269c342854b1a01092667d821199ce10d48d88c9681a310d467d403f99fe07bc01e80d123b600fc2368cf9007a166c2af843719ce3404333854b229a050c42a41b3802244ea0a1c8651132339c680873b0a96050c1c68cd682870ad431887190509034601f90ff03de1624054ccff006a10dc01e85a90cbe462c793873b057e340430383d919ae1354673403f80f6186c20b803d0152045c0f78c6508da02240208cfb04c246e495a844d1f6610c407380e50abe06a467f814301a200fc67340d188f2151467a403f807a078442a884d10a22264420884501a2127c13d854509b2136c48d899f083600fc35f83710b561644403824881a334641c68cda815338e420b8893007a171421a81ef0a120844632846d011202a46918c1707e616a4346898b0eaa15cc39589a7137a06cc4df844f0082043c01684bb022203440368909049e3c92108c1ef086a171420b8893007a319404480a90be608442d48cfe8423149428488931372262c34687550ae61cac4d389bd0a8a06cc4df852701a2268448480e120d612d482841b39fa61e244b583a712f102a6020810f005a45fc2dd841504ea1a7c1089229069100f622f8ccd007a117c2ee81b2807b0b1401e80a920661ed4755857d1d620afc76b816f0f6e10d442090a90f7221443fe845d0046090c22f845b1e2a4bb420e8555112611e42e38cfd1a02170c79781631965170e65c8f8b19520cf40f681cf03a23fcc66e45998cda45622bec64b0365107633685c2858b117422f8cfd0366117c2ee80a900a600f42e2826f036640cc3dc88510486117c21a841708a6339c33884fd15ae152c33c8d00836700f4054823f05b502a622d80a88353162464b40a988be3194889845f015206cc67b82c5007a107433684bb00f6117c20b8d0108d606a467c88930a8a127c324441d858a00ec22f827b0bb90b1622f803d058a197c67f42c5858a117c01e843519fe16a48cb85af105615f432b42c588be00f4327803b08be09ec2ee845f007a339c8108cfe8367117c67b9113015206cc162841d112600f4336865f08be33fc20b803d0b8a135c22f8d0119ae274423581d1052e161c67c92ed0f9a1f9c3fe8ecf050249c4759838b1966415c652441d88be33dc22f803d0366197c054866d22261714162803b082e33fc67a8d0109ae04442b88dcf13a211ac7ca840b19ae32942c38cf9051e166430e42c5807a19c41e141b38152444c16281b3112600ec01e843502b6117c2ee41b38cb6117c67b845f08d633e433d845f19ea15c46e789a9194a152c19e8d0112ba1cac7c6841d081606ca32dc03d0076117c21a865b112619ae0ad85dc8cb7117c6738cf708be177422f8cf5022215c401e823d0076117c21a865b1a02152c23c8855109a154c755861d07e20ff4187465b8ae219e43958fdd2092147c2c38ca5027a058c19b8cb3116a1fea162c03d0152444c22f843519fe16a48cb91b10b5e210c424884b1056339c3f388990faa21443208ed7057e05bc16288930a6e33dc32bccd7054a3402162ccf719ea335c762905f05660a2409e8163194a0e2c7b68cb281530b14054808909d102a622f803d0c9e192c274846d015113a622f8c968153117c01e8cff015233e2162c45f09d2192c162464f8ce2339a325c45f0c75))) (q (q (ReplayFast.packedGroup 6 0x6a2038c25508de00f401f80d5082e089491880710f820b140ac8d37007a48c414fc03d1ab637a46ea91fd20ae07440b7838b1dae3a94140407188de00f469b803b02c63cbc01f80d50cf600f475588411dae3ac40b782bf255a43a41bb80110ca2169c371841f0bae10c403882d6844b058c79781830cf60b54159862d1fe611dc0ed8395053e1b8c1128367080a0c8a12ac25508690e0e3e082c4867f3aa403b42c580f2009c6ea425588d600f42378d371b1a00fc01e867b082e0c9c162828f24623f2c19f8f9504a90b1601e81491c56000e21488b500063f6212ad0cf053e0b548f08225064508561a586d50e5a148201fc03f064d06669388de882fb05dc784403f807a105c01f8541099e0664235821504aa0b147b3816303063cbc25b817d054e00f420b844f1c4e38ac7168e33093e10e433786e916422ed45db86270d8e14820bec1e10cee46e4583859b0c5605f41b8c72d0e4e4b7c87642c588de09ec01f84cf08de11ac10a8255010e00f48dc837084ab11bc01e8d37082e00fc2a0819908d608540168111058a0e0c2b884cf007a09547b3816305c20f4c2be8d5a87a70ad4303864d0c590e0e0b392890832092212ac21508d6133c01e8383054e0952170cc471fdd095612a82e087073be419bcd8d028a356a170cdf51b0a44bc6a9425583ae0ad4303864d05590856237803d1a6e00fc2a084cf033211bc235821504aa105c0438163030612dc0d44087807a389c6c680871c5600ec27b4255807a105c7158dd51c4e34dc24f803b05c203547138e2b188e0a9c12a8d5b005604140b3930d1e5e38cc2a383371b1a415c24b83970d5e3c142c243379a6e38ac8798fe9235e14c212ac2551b1a058c0c184b702b223b212ad0f3223508562378199099e150401e82551c5a375411e82a3004e15c41e98d5b02b201e43e4855310060f9c19b82151c65095601f81990a8211ac23784cf007a113412a8d4f087a0a9c7158dd51a6e03546ad861f1c660fdc0ac833d00f21f243e088391d5622d41e28d8d07160e0a21ec46f099e00f46ea82e11a6d0dc669b8d8d1bd2052477c42158b0e0dc20d4c03d082e389c2278e2b1c5a10e44c24199807e1504267846f033207840d48214883700f47138e2d096a38aa0d4c03d1b6e34dc2358e2b007605dc81d87cd0fa21f9c3fb81a91b1a40e46ad814d09ba49341478f951c6506a662380d502821c5477c81a91ab50856237803d1b6e389c69b803b08d638ac2a18177042a1f420ccc46f099e00f46db8dd51a6e009c151803b08d6150c0a98eac810f10e4716403f899e00f463c803f03c2105c11d841b006a021c23084db007a066406a8db708de187c69b8e3307f611ac2a18e2b0fa205dc2a787f72479021e01e8c79010e06621b2c43b087a39820ccc03f007a0d942c48e26810f00fc23084db007a066401f81e1010d09ce2298172833315c411d82a303c219dc06a846f0c3e0f4c71983f71ab60cf40ac8a3b0f92200c41c81e9079a161c7eb403f807a00fc63c41738ae241247bb8109092a1cac753403f88a2118426d803d082e14cc01f8db700d638b42298d5b048a03b448c88cf04e6458201fcdd5007e36dc0358e2d08a63634122891908d60c64139819902e638aa299c5331baa36dc7e4846f056a34dc6f484d582a63be2228c55508a200f47138d5b1cfe1352228c55508c2136c01e841708a20b5c713857f1c5a3d342c4c7b51082408c26a457f9baa00bc62380d502ce19dc2998b0708de3cbc7e4862b1a6e38cc15a872d0e4e0fdc6f486af12ea0b04986837f24fe25222aac46109b600f42b884c70afe00f420b806b1c5a114c7a687b508de34dc4c3855509a915fe2998dd51ab63f2423782b51a6e15f60ac8ef91bd1131e2b884951e790d9611d803522163cb20bec6e306ca0d7c36f8c37098e05f22a1cdb7207638aa0d4cdd5035237a22a0c46109b514ce2cd8dd485c30b846f444f7a58a3fa226ec025029a3ab481d44db807a38a226cc03b007a40ec76c8d9889ab11ac71544cf807a381225ac4392121128e15182951b9110d60498326886737a41708dd4810f00f4043441b80d6133a1f9c5bf20510f9e3378540816f02dc2f489b0810f0e34137841708a6021a1eac60f1b8636d21d8c923123e176c492438d98f2130c70782431ba10c9e01e8cf2850b11bc13dc03d1a6d086667383d51999085e001812a83eb07240e68217064d066e3398e8882874acc3e040f7820a201403a8495089d034615b8259005a0b6437d8357203900f622f803c81530564966403f88d6037a01ec45d007e034401e403f88ba066c27b80a901ee050c01d81ef007e00f467e859b0abe339c680855d198d066e22e803d033603461f38cfd01a243fc07b80a9007607bc01f85a90cbe3ce42d7882b0cae214429b419b815201ec0cd81ef007e067c01e8cfd0286166c8dc855f05d6104c307813f128d050e0688cfb01ee02a48d88ce681ef066c67f40a9992e1174310819b007e067c67e8cff19f20a6c054803d0b36066c67f8ce70cce00fc2a681ef0abe34040a1873b10aa11e421b8c6501ee46e440c926319ad02a60cd8cff007e067c14d8ce70cce153460781ef1c7200f40688cfb08f202a442a8c65113200b402084a319ae08640eb8f4f056a329400d8ffd0a6632cc1cb82fe833703ac0f7803d0336) (ReplayFast.packedGroup 6 0x106c2b885130a2e06e40e08459018e4ab421a8370840b081c716820503a9081e15b803f0862106c192857108fe185a054c3ff04b202a497d8324833704d401f819b040e2634102c20508b1081e42f82058ae2106a0fcc04b056e00fc77d81f9074507f6393839f10b6058c1af833881530ffc20280a883f723dc47a875f11f507e677893011e0106fe716865d1c61066e33686631c95012e8e0804a82bf024c10741079c0a02f601e8e02810b205c042847305f502164bd82f91299012e01f8471017a310c01f926d0096033c0af862f020e021409c4107808e00b4083806d0376070428f40858846481c77182d9010a15c422c83d30c2e17b42f5813f169d033e15a862e817b04e41f7804b0c5e0ad431588230b3a3b7c3808571241602f2061cf49021d02de4b689c3075a2572054c259083d012e02580a8814b19cc05286631c2d02a601f847080d31394845404b819e02a4023802d0c5e0adc84a810f00d215dc207835d07ba012c0fc895a809700b4036804b12b502a601f80cf02be18bc14782b5056e3b8c05480b7074102a693683f1015238347398e8d1a823804648866700660fca054c41b037e11540dc89dd1f1602a205bc0cf007e49b40af862f056e3b8c102820708463f441c1841b010a06fc22a81c1016e02a406189dc82bf08742ce862a819f033c36f86e102961062067c62b007e18bc067815f005a014c15b82b505d6067c0fd843d00d215dc1c0894b12ee2474180824a82bf18ac01681fb087a3b7a067c62f019e041e0fd862a819f18ac31782b7007e0ad41758597040a033c1f78e0d06ee205c2288209016e3932067c62f040a167415b82b503c200fc37f8701070e0d541a88751017a041c0678382817b0d441cc80bc819f135c06783a911ce02a40af80a50772270a067c4bb033e072c0fe80cf0e3a0ee41f3819b1c090ee64bd83b912b906fe0df82d8883f107c7c9441b8a16106c4e087611389142e4d789ab0ebe26a2206c98d081a263a271c2b50a2111fe2e2850c852348dc2d642538522094a008c01108fd10fe76f843e809b01347e24365886e0d9221dc0411f65017621d805c862b0c5427144fb8d9e430227bc6351765094e330825289bb00fc7fe437b88160dea02ec02100b9096e332825a837b06f403a44db9c3631da17dc2fb128d13663bd87651301135e580816b11cd133e8128ec104be083225bc1c30f1a072225ac02d10463c048a0838700d912ce4c6898f0b9e262a24dd141021d121e088850482bb0fdc0ae447f88fe07ca23bc45f066d0f4e1e9899088d7042483244519322142c4ba41f383e612e209cc1391c65033e486895f11b2033c4cd419d833a072a21fc8230e0e083221ec04708921f8a20fc0ff0096436c75443e78cde0f9a1f7c3ef083e1dcc3bb89c6883f25f43b5897e85ef208c789820c85eb121c17b892305ea253216cc41f05b110d642f8d5b1a6e33cc63c8e2b139a3632214c97713521d9c4d7441f883627143ad89c288371dd43b289c8860326a44d585e912390bde18082f712250b6616c89ac8833314422f8c1c817302e4008925487470e8c20c87770ece272220cc9c10ec627121f7c9c313821dbc4bd43e78ce638b21d4c12f01790c8e1d4832282bb2de45ae83ad174102a60548cab02ba34721c0c38107ce2f843bb8b9a87cf1dcc3b8876b17310dde71983771c990ed690883ef1cba25f20e2c1c5146a0732042c927010a24920d0ce0d03420ed21c1c5b307050f4e4c787571325041e01780971f06041a1dac29319c90ea61da83a91f550ed64aa83b512c10ec61d88b6517050ec61d883b9075a2dda1d8cb55074e2d6a1d1c97b12fa1d7c4c043a1876213ec2f485df136902f64ab80bd074e0ee44aa421383ae0ad4109415f82be34240ae8ca682bf057c0ac8d6a8707024c6884225844a33ca1bbc4431905052e587814b17ea12cc3b58ba686e324cc4ac83c10752264442d8962864f35540a38d8680ab200c3ec8054833702940cd8e12864724b449783a112610b866c68d371c0a38ac0a4915f122d06a60bb815303510b664d4876b135501c6038836685af011c78542d580563c8214fc33323690a161fa923c84f70b040bb91ac807f119c01f4255887e1662052c6710149037e19e815901bd00fe01f8e19007e445a041c7d50105042e0b38105005a025c0c186c10216160a124c1631f4d066698f80b282fb1ba424f8bb681bf0e8c05940d188fa126a043c16306e218aa038c02b25e100fe01e8cf3050a11ac01e803f00e2034404391db083636da043c03d007e223c12484351fda46dc393808702c6311c19c40d1807600f401f8071111e034421a817d01be36dc7158de91ab60a7426e417d807a05f43e687e71b6e36340cc8e2a8493476c01f4225853a37a2068c03f23b600fc06a803d082e10d42b88fed01a209cc112816305c108966c68c791c5627346ad40d185b2044406886e5049105f676b817d007a13646df4071864e024c01e807119e506a62a7923a80e30a14038803d0352054c6db41a9807a06a41558dd4835300ec038846b007a0b143e08eab0a8501c612a846f007a00fc20b807109ae48c413d8417007e135c0d48159053d06a601e83830076058c797818308d600fc33d84171d56210476b8eb102de0afc95690e906ee027432884b90b4e107c20b806b1d8a)) (q (ReplayFast.packedGroup 6 0x77e6ea8de90586030a0aec2f304ee0b0c1ef8b5082971a74776815c81f3029470280a5007e077c02585e3011203e40de873b0eaa37a463c8225038e0adc2348e19036a052c71341df814a08020ecc45300d62f347e9926d1df6109a0eac57122720444134818b038a072a07cc0a5037a012c01f8e05037e178c04491db1bd2080423480f90297022463c8dd50046311c2b88dcf094a356c02a8d8c81f3386463c81b51c4d029607c81bd0cc61d5401f80a50ea23f4c9368efb03be0d44315908f02b9029605281bc81f3076407c804b08d202f207cc03f009606f42a5866303aa117c0f0875502be03e40a58fd324da3bec1f683290c5611a43048cf1086e109a0a5c1e10e76052c6e78cf5036a4cb20eac1d503b3117c0de86630e76012c3aa803f046a318c0c689c483ab117c666845f19ce014c0de86630a961cec3aa803f056e476c0af81df17be15c422c885f1799071e0ef8b44831b1d441f6818c838b018c20741bd807e38c4054c03f05b5015619e829704ca0e3c0a38f6d0fda01543f4404b8152012c715413596a249b45a640c38186416a025c1bd0096199439d80a90eaa035469b800f058e375409a8642809702a40258e0483830cf451c41bd815206ee01f8e3083730bac4a641b3858e00cc8c641ab859618042d140a98152068622f8cf8820f1da43ad83cc815300fc16d80a9020e117c0cd8c96833b2f7c9368b9683370b1c3318f71026b226c41082dc820f012c1e140a98eaa38e40078ae68097041c6798107007e057c3aa80d5001e04d43aa8cf919fe303c2a586630e7603e40cd82670152052c082816701b635f47c3832b038608ac1f5804a8297329419e8b7306960d148d9872d06ea052a0cdccf919fe1cec3318c970eaa3194019855719ae0acc0ef89c481f333e467f873b0eaa33ec07c8bdf0ae233d43748bf723661c1c76f8b73160a07945f54135820e1d5406a800f199904c60b182151471041e01f845f0eaa03540078dd51c5634dc71882ab0e76041c09888a31c4e151c0548135089611c209ac2671baa01dc963919b1ab60cf40ac8b67037a28e2098c75501aa003c22f8d37007e37541558e2b1c621cec63c811f1bd20acc0ef8942820f38ac01f8e310e7637543aa80f9037e2d1406882b31bd103e63a58efb17c5034616590030187460432140a9a4da0fb47c340a58cc644b204ccf15010f46bc576404b85660bc2007c04b007e02a4007802d010e3d3c15a860707ca422c1778f3720c60d4c02286d320aa13ec04b8348810f04e4007802d015200fc0258efb0132021c08280c30e4e1cb40b3930d014a1abc8b781d90c5a06ac2898ee7065e0712052c4eb0745021e007802d007e021c130919908e1021e02580c3001e0264054803f1df60294456839b007e106c28b80870755030e025800f013200fc77d80c30aee106a061c00f005a00fc84a8470814b012c0078099007e3bec1d140998132029413091391d82409424d40a59de212d204cc02d0b3618a41c28f011046030a043c0a5037d021628380d1090d003e054803f009602140eb8f4f056a181c38983e505de0d841b183530c5a0ab400782ff2605021609c815f01f200bc025872d0e4e02a401f82eb1df6021c0838085013213ac35784d308e1021677483a3010a097c7604107805e1cb43938131026a02642758ee3083645bc0ce408782be03e4017804b0e5a1c9c054819b010e026427586af09a6041a043c04b0152057c07c819b0b3600fc77d8ee90746409404384ce833700bc0b3872d0e4e00fc77d8131026a0e6c04c84eb1dc607ec82b916f07422772098cee90dfe0e8a07cc0a9007e0bac07c8e0d1c663944333894d0586117c67240f98262166c025815f015200fc77d819b034222b41cd84eb01f2472c20d8517037207ec95681b3075619cc33283371a1d06ce19383ab0cc613e467740f98e5a1c9c01f84710ae214fc22386af1dfe12a407c851c8343066c098804b02be02a401f82eb1df60e8c0fb8087010a097c76083f70ae225ec26c8976810f00fc0258efb01520e8c36f859b02be041c29f8087073e282c26c84290ae2145c7608f19096d066e7e081318096057c054803f05d63bec0988629033638347198359034204d4456839b1dc625b41d583a102c636b20d0c085214e0c6442d8a0a833700fc77d819b026a3b8c20d819d874215c430b84590819066e1d18ef11e02208c87c81b306aa0d441c3857104920672098c1311c1a068417a893d12563b8c17e893082631cb409882f7074622b4771820c82631c9c01f81fd026204d421184eb1dc63f440fc82f50b3e3822098c3a310460c8a07cc1bb09fd02660b3930d0132124407c80ca81530adc7e082b70c5a012c0af819b056e00fc00780a91e9e181c16782d109c607040b1818308e204c42028c4f06cd04c60b1818305a245c47268131189e4c22098cf37026211fa054c04b001e057c0cd8727056e00fc0e3813501520ddc7268c4f03f2075490184b283f345bc2cb845908a615c477f8fef095206ec28041c78096057c0fe82b7202a07fc191419b8096057c15b803f1df6066c0eb86070c5a138c00781c10746101418a900b083606e48fe413182c61164212857108d6415409881c683833bc44118f3683370adc316804b03f204d41ff839b02be0adc01f8efb001e02a40cd8205068e) (ReplayFast.packedGroup 6 0xb8c0a481d51c4e113c87d83912436210c6ad8061067a024405580e703f507562b9872b241638647188e2d0b521d546ea861b0a12067c25d81112092356c19e81d503f608d41108b2d13a62d845b78a37162e158c312887910ee2da4454883b10e216341b9872116da1c2434b870b0e1a1e1427790cb090a2dfa11ac34b23660d141ba869d06f1088656089ef0b764a7435390cb1e7507ee2c78075165a2d7a0eac7550c3610c42c78075165a2d845b78b170ac6189443b8b6910e217842c68b6d0e421e143858b70833704442b881d5089a0eba042c003041207ec07180850442333464b8cff222a11943408cf903363402112c33d02b202aa042c00302be08240fd80e30ca606e434585730e56119490583fd08be333464b8cff196633ec67c82c70109088622f81fb82be000c6ea8cf31a6e082471891150ca60a8c11286811c6608d423282c7004e311c06a82e107ee07ec0f482211ab508d669b8e31058e02fe05f8e18844b34dc1638653037238b42b9872b047a482c06c90a31b1a00ec87984651c3106de03a8fb5036d08862258047005604140b388a103e640442fd86c525a107ee2b881630a3a0dbc9058ff109261c9c0fd421d807e444a104c03f22290676020860d089e0672100c041005604143064087810e406a0f9c02b020a0aea0dcc68f007e1a3205ecf250406482479a4003817a44540018465009502f60dc80bd037238120f4c2a7004a056476e41b981c6000c88a804b08da34dc001911507ee06ec3328e19058e3b2c3e9855306160a9c67941b188de06320d7c6e90b162fa20b9c13f0371000e001846502e600f4678845f02e73814679910f0006057c719846d0e5615a49058f2f02ce11940b94199a37e1f0448b41739b1a356c012803f122e1f047558172831715b40c48a7702c6482c06e81c90f0614ea0b9ce3104123862080c3bd0615018e284815e8007018c67380630006445401f810102be340467f8cf919ea3cbc2b9872b0cce151409e816702c63294659809102e611a4678849f0c7a2f4a0b9d0f7192d0406679806388be018a037c6670ce2392a031ce05222a000c080806f02be018c7198f2f0ae61cac09e81631b1a05cc6ad8091054e00946ea833d0a36120c05987db0f8e0b120b9c59b0abd018e020802b020a486c7ab8167261a39b422584b11e5e31440c581c3206e018c7a2406f9c56445400181010376010401f815f1c5a389c71986610ae605cc2348e271c5a113c70c85a9093e01bc8358bb482e738b421c81ae820344547198e0502be34dc0dd8e2b058e15cc395920b1b1a3cbc09e82a72251021611e817f2145000e09c80030892011c88a803f02e604040cc8f330109066637b81110aea0ebc395879b03e61d4c3558f4500e905ce00191150362339c2248575007e06643958173241611a467f8cf9194a325c07a91e9196506660f7819883634454001845f033338146798e2b0aea1124153815f0e5605cc90584691ab636348978d368007000c071c45f03c901be04582bf253a2f5c556852b0a52191478f9012800744547198111007e15d40af872b136e412490580030dee11340f48f8f1ec607cc3cd862b08fa120c3a985870b2612e43558b370402038c84185b9027a01bc1478233003a36346ad81991ba9000e2ba815f0e56482c824803f1c0a38c47158e191c5a03d47ee85a90cc2000c8bf8a890082087421882471bd2138c17192171baa1d4c11e931503622bea10ecd5b1d72375405d833d16d502162ba81110dee11347b180850d3a1b34107c1f31ec908267028ecb1a6d06c620184090362022c11082e909c609b2001ce0519e638646c68d37054e000a103c4e720fd0816371842e83ff03b40ff42018ade0b920ffc0f31ab907f62348c3e83f716d435741f98a92494a0f4c02d02221bdc45b844d002e07a20fbceab211907a628381e90a0907ce3d283e30f3507a623e81f283cb00f467841d986a60bba0e3c611004a449c3fa41bf990a32341b28e5483330cf4048819903d106860778d6919150676020806e80230064008414b88961fc2080c447020212b47c7411d8be221aa07cc35d023901560118054814b029471581a1014b03e40a580a5007e38141fd8e310cca1d5439d927482bb12742d3842e81f3052c0528755009600fc718873b07f206740ae81bf01f2022423481d881f334dc0bb80f882bb00fc0ae8e30833b02940a587550096153c01f8e310e760fe40ce81bf02bb057414d81ae82bb33cc0a98d3703521fd43e191db1baa0aac162414b814a012c6db40a5814a052c179804b0eaa104c3398f5c8297012c44940a588be339c01f804b08be33fc052813585364cb2052c03f0096117c67f80a50e76152c3aa8c97198205dc1fc819d01f303e49368539154d03e6557829f1745029622f803f0cc633fa051c5e50275012e0258e2b0342012e0528cf3007e1d540de873b01f21994052815f00960fdc09a8d8d1bd20524271814b1baa2a545d1816702ba356a025c15f037a03e433282f3014a1cec0258755007e058c0c2887d245e0fa454a83f7026a2e8c24483dd081e2dcc1bf81c713ae028c65341c787ba0bcc211803f07d20a9c0ac81c71aa60c4c1be82b504062c146a8823b18e1057619e85f716e5052e3a88fd324da1d2c77d8351029504d617982c3026a0fb45d1842302b9)))) (q (q (q (ReplayFast.packedGroup 6 0x116c3e98eab0e721cec67b8553109a3404395868119f6110c12284fd12920c3429e8459031a207a027c06909ca0764805401da22202dc0d880eb05e601ec019803f00de117c67f8cfb1d920b1c221824504e21f4c3e7831d198e08bc14785530f72333429e801d0042013c186805f03ae181c034801b194a0fc40d180e70172073466040b781d606c4888803f08ca117c67f8cf90cce0b1c22d8cf7026610c42208cf5016e06cc39d8d010d02140a05bc53d0a9615346808cc10d0208c439591571e5e253415a8283017602da099c03f19fe00cc764845b19ee1f3c3dc8fe1198e33342a582b5026506c623484e8833b0fdc8d3419b87ee07a2027c017009e0a2c815828682270ad47a7860720c6084c19683e51545003e34186930e56003a04ec127072a29dc04e80190ad206249478163030642dc28e8ff324161b34167849902260d9c20291ba8323059c90084971e2e1244393861882db405c1ce92170c61056e017860704260d0410f40eb878603ac23a414782c615a40c481371e2e0e6c0e44135812200a419e81471e221fa43ec80b309a202aa098c54d21d503ae22f8131007e03aa098c45b0262117c67b8cff026a33fc607815b19f6117467e846d19f205b42b884a5196611a46788273006a211c65288430042024400681cf2652335c164852d1a020f64666416d99fe056c67d865f08ba33f42368cf9088633d42348cf1231616a40da87391e46340415f86850ae6102c838415b81d61a0c8ed815b19ea11b485d804b1a01056e2368cf9009605162a28d010e56030a098c45b08be33dc64b8cff006600f467881311982051467d84430cbe056c0c04145998200f4678803308ba33f4341814519ae3f343e78eab0f7221340b68cf5088e06442658557199906468ab812c82db1104601865900463404666872b0d2504c601e8cf1192e00cc67f80eb026233d40c88cfb088605b4666806507b201fc6808eab109a10740c0416d99fe197c221803d19e200cc76987b50f723aac428846500fe3f3423c8cf9057e335c2a582b3051234047e9868502d9064634190bb025904c601e8cf1026233ec0c8813d02c6059c6598ca501220aa40c04191806606444068ccd00ca01fc7978eab1a02213412a41918f72214412a8f2f1a0104c62208683026232940788145004220b466b41458d06119415980a5026708c4680413182ce3cbc096cd0108ca0292093c1892559034e37282048187102c2b987a10f4a3f4c8d983b081833fcc00c90e8817f0b2c7b840bd85a64ca400b808a80db0acc1444065857e0b2c1084043828e15ea01cc02d01a601b201bc147002305fc0488aed09e6049a001c00319ce11ec001c03908d2064422f8037007211bc71884691c3211b4715804100224ac4713849f087603940878003033606c471981c507ee1cec5ca401188be00dc01c8469008200b437d824f000606e4008810f08da03546238e2b1c3238b423780bd1c62113c71384f70339004601c80370082043c00180d505c60044607806500720104237815f002233fc01b846919e2303c679802d03ae006c04682e30006035437d868b19f608cc0698291056a3d3c02184dd071632cc07a8587095e2234095401180720b8c01b8041021e000c06a80bf007a07f4032803908da00dc23480bf007a387c0fe8041005a075c00d801105c611bc087815f000603540dc86fb0d1615cc12780d31e9e3c940218e9d026502fe01c82e3006e0104087800301aa311c05f8065a56a10ec13085f901fe01947ac8ace817f00e42368e2b188e00dc2348041005a075c00d801105c611bc087815f000603540dc86fb0d1615cc12780d3056a3d3c79280431d3a0a9c54f4039806e00e405f803d0296445a05fc003007233cc69b80c31c6200dc0608de9222a1a047198295058e194c0a580be8073057c01b802d000606e42b98131007a05146788c97043a33fc3458039058e1cac66b920b052632cc096818188ca33e20a2c45f0263057c00181b90ae600dc0168cf31a6e030c718868b00720b1c3958de924160a546c68481029213848df88130f821fac10b8916818700fc88740bd822202f2060d1b92229021696881e30a3900e60eb81b90d1615cc15a86070e5640b427282ef1e6e0d4c060900a806f000c04281bb0072086466684691812303466b84170ca6325c160813119f6119c67f905b04a2030c1dd90810bfa204410d83db006e08cc11c87ff069a07cc4448ca50b621542098c1d119e608f422e830922a2034601f8cfe807306ec234845f037602140018653033e128c6f48dd5188231140988d3708ce0dac1608e31046608e4801911501a2411c7ed81f31d9e081c34083db1ab6224401b80391c6605147b881808377064422f8003010a075423681bb0ca638ac88a803f0d0238c4719873b03bd075622f8d37086638620ddc19108be021470c8e2d222a37a46ea8253037504c669b8e2d1bd20e4c6ea4085810a11a4098419b8d024452098c13103230794679418d89de430a098c45f010a11a4042846f1c6211b488a80031c320754340818d08da38ac00186811c661cec1008d5b1baa057c06a865303360cf40ac8e270262151c24f8d8d032205bc297820325a621ba0eacdd505464454042815f000606e4716823d0ae61cac9058d8d1c3211bc7188e2d0b523754013846d1c56) (ReplayFast.packedGroup 6 0xaac0ac833d140e04e4159865d028e019c0d581c88023072409c801102b900de120803d223e43fc155847702ba2d041108227054a119409c80370391089e0ae82ab00ce080c43f8f8484432d0419e84bb089e33442c7803b0872180c58982b300cd087e06b80d10596321a10ec3f505420c1a10dc3f5060d07fe011803304763fea0d0c1ff034206ca10cc4650391027e04f8616842705dc84690431ed102c638285a51e6d02561638ecb20f21952038c0ef016101a621c919680cb075c15892491efe0b4416780708073011c01688ab1e9e181c15a809507ca01a403280388423465c786908880bb017481140378a8e00da0dfc24102ba0e24033405d90961efc02e4001800206fa0d0c0010341081e000838c840b00041ea420380021202100c001247107f600090f283f7000473a41f5800239c20f9c0011a1d07be0008cc283db000465a41eb800234420f2c0011add078e000856083bf00046ec41d98002395a0eac0011cd507460008c40839b000462241c9800238aa0e2c0011a6d070e0008e26837700046a941b9800235b20dbc0011ae106ce0008c708363000465341a7800235ca0d1c0011a9506360008d54831700047184183800239a20c0c0011ced05ce0008d9a82bb00046c64151800235120a2c0011b3904fe0008d96826b00046cf41338002383a098c001191904b60008dc0824f00046f9411d800237da08bc0011bf103fe0008e5881ef00046b340f580023742075c0011bb503a60008c7281b700046d740d180023722061c0011aa102a60008cce813b15a40b1818303123eea043c547010d0216041825901ed020e02391f680ff00047144067800237a2018c1670061013e016860703ae0ad4027403d99e6000622f803d00024cb464b406583ae273c79b403181b63b9a000c45f222600fc67f845f0001007630980e90c29000600e80010062052c0f240318062117c041403180ce0194018801d1c1203ac3338465089201fc722408380ce0194018865f0185019e22f808280cb117c8898001056e3f0c00e911300620794023800100ca09640cf809d0106119422491ff19f241042a6817701ce02043e987d111321fdc0d38f7100ce0f646804083a22633ec04e803103ca0004032819f023a2134755808102ee0602018c45f003a02a4042889308b6444c000801d04b200fc028802d04521bec8898001003a096415b8f4b022e4b5421880311c7201946078cf719e23a842b8919722d2212c0b78082810b116c00e80850153000c66040858152000400e81e5008e3aec6608cf519ee34048fb810f08ca15640428cf8815300740f28047003a000475d9113056e096403d803f0d0a0c941958401094d0216652911300020adc00e8259005a03748058019049232cc07a801080971a14857400188be02a40af845f0002199c6738ccd0002198c32f804b19f60214680400188be0004054c0d12225000622f80a90002012c061c01d03ca119422480c28153117c000804b003a33340f280a908961194061cce700fe33e2054c0ff0152382472282c70ba24232054c0ff033e339c08e850f19f1000600080a92225000622f911300963334000868303ca16cc0968085a226079423282a519f2335c0bb83bb051e08c2000c127003a030c680855d19f607940238465089233e40bb873b010a14dc098886910de21cc3fe889910ca1f5431f903b0bb2172c2ea8009000207b40f583c10ef9021642a884d11321f7c0424127a226030c680819f007e03fc2bc80b519f1030e0f7911303ca0a9466b8465018633e4147920e823b3cac1138cf481874024889404b88be012a05bc40b215e1e8c0fa409b8a72070a025c04b19820074001809b1146027204dc15f0ca6026c88980a5003a000c01f8cf9028a33d204ed113007e33fc32f8cfa8137057c889801d000600fc6668c0f19fe17fc32f8663248a329467d8d01067a0274245814719ae120c65985a30fba029a025c0ff1982057c00e809b222638e40938003008e112c06980770d06012c96388a3199a33e467a8ca51a0232cc2a28573026a2ef204dd113007e33fc093801d0136044422482d71f2e3e8c96b80c3049202da061d113003a000c1528ff31a020c5c025409b99f233d42a2809b19ae0074889800319f2333401f81ab1a021cac34280c281370074889800319f2049c02382a51a021cec889801d00060a94680804b056604cc015810502ce047404d8317202200647f9413399f633d468086e9199a444c01f8ca5067a04cc318872d238a3bec1a58b748267444c01f92171462403c3a58b74824f444c01f817481ff11940f240b7a22600fc67f8ccd19f6335c652924519660a5c165823703a20cf405b92b30b9a054200ac02b020a17fc0b38d7d06ae0054808409da2260074001868304ce38e4159809d1fca0ab491582d1059e004c96140858c7e057429a4077889601dc07f82671146058c0db8085240a16dc19f411d803a04149658d7c81d700f471040e381de047206ec259005a461415890651e6d02ee39585730a3502e60c58a770312049c1f480dd0a7502de2d191e70aa101fe2a6801d211a05dc16387d30fa222644368641224a14c2037c415203e3f4200ec45d0039017e1c787ee803b038c23a911101d60bcc234801d007e0bac09f82db0cce05cc232845f192e33e4019807f231a)) (q (ReplayFast.packedGroup 6 0x54215806f09e200f40a6808321fe408466882130431020e0a680250856020c6688ecb1df21f3403387c323720edc03c408382960904151846500f207240fb87c080734454041806f002a18d403d84f101aa077401e8099013a43fc330902119a200e4033829508ca0fd413d81c8813b46e40a5806709aa334204cc02b058e090401382a302a6026403c90ff0f9219842e440998546009c16383f502a601e43e487c10aa63aac1838ecb046646646684083802a10aa037c03d001a10b400a842b1f221f343e18065854e44da00ac06f09e2019401e8015001a00cc00f80f301323f3416584630f9e0e943dc844508c2015c119807f21fe4544041859b0d0648d485989d5064a48cc0b0409980ce019401e801501e6026422283a5057e3dfa04cd0ff00ca44542cd8683019901be037806481070adc88e406f80c600f403791db223d01be01e83d100de00f42b58067007a227c88e82b709760a741ec843f02721ba449f406f807a01bc8dc911e80df00f42b5803d07a212ec8c282b1005a02c412c8f37007a003431a889f223a0a947a7806f07d2104411180830b3e055c05240838c460ed2032c15f00ca020a043c2b315e50196032803d002a43fc1208027113e454415982a50d0618b431781390b0e1c64052846502a60aac1fc8cd100f21f243e087c5100620e475587d907923b64071838b02ba415c5a0406582be0194041c03d002a01a61208067004e411c801829902de05c440a815d0f9247f403c814d1681019688a806508ca0a9400684bb0af200540e480690271019601e801502a6090401382ab01b201e2030c461027d00761008b52802b00f4006827880230964032400d80c60032007c2a714750036008819f00f600f400a9115001a01fc0e481dd09e200c476687cf1056408c668800f085600745a08167030e3cbc0ae8087027100760cf807b002a445400f813321fe166c00681c900623b343e787b90fa6226401984bb01e22734082805702ba10c411981631e5e04e4332825b017e169c033801d056a0832007c19f00f613c400681c9222a00540188ecd0f9e20ac8118cd101aa077425d800f013e04145a081671e5e04e42a38099030e0572018c2bf059600663038066802301840cf807b007a005488a800d0c6a01fc06a800300620adc12c804b0272151c0ba8047021e3aec0018259056e012c5a0802d201603740ac801904920042030c00d039100c60ee810b0062020c04292c702ba14f4668843109890036006803d00c212ec2788f910f9a1f0c0af84f1003e245c0ae818923fa0272030c0d5033e01ec01e8015001a01842158121a3b64452006c19f00f60032055c2ab015501a63aa8068806f0cd401b40df85ce3e92063c14924d101de57180768173149405240b583b6407a055c02501bd01a631a80b480c3118425d842b08b2027c278807f00c22d04232802f003e077487f863519a216a476d82110466019c81a82b1018e45fc59282af22a101860828051857e0b2c03380458c0e447a006c03d002a003431a800300a2447a006c03d08c200f400a80d508ca000c03f8085168200942b4825903ba07340e890ff005a149425d8635089e334437d80b91f0201d401d84390b5201a4022815d02b20f3c0c780e701ba210c42485c10122019c030800d11322eec56a8aa90596048405581d30c8e1d940f1836902f620fa099c245088a08ba090c4390ab5041607883a481b31f040a38cd0806f0acc143901f1f8d00560af803d04f200dc01e8167002a026c019824108f608b4151823b22a2036479786650271005600a8037007a03540908241023e447c0b386831e5e0414098c0a50271048631a84f1258e112c0ee85ff08e1005601b84bb007a0054029809f08b20354098812104f104c61038ff4824312ec029809f0482047c88f810507a2007c1218b2902de07f48fe815c820b077403382b3018f42dc0c84015807a09e401b80150137000c2784015807a09042788167097618d4082931900ee031c00a912108e20f440238d7d0976059c082931900ee088c31a86e9014a1cec2a389ab063e026c4e4401582ce041498c8569068617fc00a8f17063e133418d8c4f05560d6a063c63507a20484344813922a219740d7407790461b1c0634037806e01dc1208b4109e203c40ff842a806f01dc01b8b41007a090488f868309e2047c03382b31a9a403c15592d881d3023404890e902b903460748fd501a101de01e80770183000c13c40779682090406a8037007a445413c868304ce18d406092e51d7e3ed409880770ba504c60ac8227025b0acc15640c18d0612ec31a844b0182058c7978139014a15a405c40c188963344218815905561a0c31a815d044e0d3c7f282a5056635342de81c905a204e430282ed0ad20d6a01bc037018204b46eb81e5026203c40ff8132825b030401b803d044a31bc00f8445031a130c11740c1806e090488a812d03ca00f401381b3034600cc08f8445048608fc76981bb165203dc3da816f08ca3aac0dc8ecd02fe0afc0608150825b00dc120803d044a04b409880f104421f043e28eab0fb23a5c0d5816f02e5089601b8241007a13c401984451da61edc3e18221804e37320d5c027044905ce046809121d205ca01bc037000610b20a3c84100d100de01b8241007a445413c8163042a43fc5a081631e5e) (ReplayFast.packedGroup 6 0x872007c6850aea05ac05b400d807a0034278800f002e118404e800d002610ac026807f0f9a1f0c88680650859003e006801308ca0454006800f00d60f4422980d30c6a084411f85a91316019c120929d1efd003e230856b223e005c04e80d5001a004c24780d300f6159424a910d20ba398c83a813d032e1c9c78291db010e003c08f8066801b08240c580930022005c04e82d7021a00342d0801d207243fc668815d085a447c2d48ed900d205040b887cd05663c3c3f3843102524b5c7cf4011802e027416b810d001a168406a825900ea10c487f8cd103ba08440088066803b228c0428dce801b034c04e800d00062d04215842d05ae0b1c6688eb10f9a1f0c00e814102aa057481c807e803b01ec10480d305ae3344086802b1df2019c0188241213243fc8d88095086245447d1801c8063009c8ef4005800a459200ec60703ae139400d822b05dd004e278912100623c543e687c30066004c89084f100623c543e687c3003a007c48b80f48027448427880311e2a1f443fb87cd1d9e024c00e8013013a034c006807b006e030c1df8463043e036c0ef82a5035203aa01bd12109e200c478a87cd0f8600ce1558149147500c6009815c803b0074890801309e2447c3038f4f057e0e2c76687cd0fce05740bf814902510076009815d224213c478a817f0f9a1f9c06380668027027403d80930026005c24a91fd057a059404f833301fa00bc7b791cd2579005e0068b408027027400684c71681003600680250026034c00e82a3002e09e40a680790f823aac7658114802f003413c8013003a0a8c069800d004a053403c87c11d56119400b401d8062007412040318026003413c814d0062334477c8066806305340698013001a00940338465052a3ab400b401d8026118c17980330412028403d84f1009e454200bc42d211a0722009c2090316004c00682788027447c06a800d004a028421580310482004c668803b002e019c00e82b3029a1f243e0880310723aac75882bf1fe601b40e7838b05560cf4759909b0795004e0188241006613c40ee814d013a00340128047089211940e48177208e019c15980b5006e1f34040903b057e00247f9806d002601443e487c1100622d40ae839502060aac19e907300e5014600680250142007201bc02501420142018c03309e209640168031029a009403e803719a23ac43e687c31066118403c807f053a0f64033813907f20b3201bc03309e2053404e80250142011c2248465006e0724033909f053a3ab203ec031006613c404e86530d0643fc03e822919a101f675885a920f500de06e9040806700cc01b87c11d5601360698f91085500de019800d085a019421540338066003401280a1085a03b401b8241009a43fc12180570f6e01463e1801c809b034c01b8241023e019c006842d01da0094050846322a21a0c159801d00661f043e28eab0f723b3484b8056806f028401b90ff246a447a01bc00d085a034c02880ed0066009476683a50fa61f3c44c87b900ae17ac2ec8640802f0b2c7639002801f035c068400d801a1ea488f8461001e034c1048017014201fc668857108ca07244e6815d02c6482c7978efb02720564026873b048208540e0400f841201ec20b800f0a4a11c2007c017001e1f143e78ecd01a600c41108240801f1f6401b800f004a035403f81c902ba15c427a8189217a04e4074848302b20134059833d048100de3ec80d3001e005c019802501221eb40e7807d086203540ee807f039215c427a8139009a090408f833d0356088403380a701ce1f0424184ff0a0e3aac25586fd1f2200dc215404d81a6003c01891db009a10aa03ec025002e00cc04887ad0662073c091882b01a6003c2f3807d023e0c74033842b0d0604b203ec5c500fa090448b91db0855003e00782bf002e009488f80d3058e0b2c87f842b00ce00c47f98241039e090c11082ab067a3a8a007c463001e4472069c2090315003e0de800f08c20f4403f80171d9a1f3c41588470fa622643e687c302b228ec14e842b19a2019c23282a503924c9c09c400f802e06f40198ec90f9a1f0c0ac800e809b19940cd401789e2447c01f818b02b202740888003223e00fc05081dd002e0414668844908ca3e5c96b8fa304c6041c1598ff3006e0a2c18b804d1fa6029406990171d5e04e2083c0a1037e1184124807e820b028488f809d02b2005c12082ab067a000c45190ff007e105c2d48105232e10c47cb858f04ea2c5c159831100ce0b2c5a54105a1fe16a420b82ab067a056488f803f1086212476788331132168c04980670ae20a941598139016a19742e0863f020e2cc200bc1dd0006228c87f811101aa00fc03d82b7005a08a4018825925aa3aec668804b0862005c7a58ea10b52465c09c820b2016161c19088431092197419d92ff106622643d790590c8a17bc1c587630eae0f1a069c0d50892011c7cb80d31ef102f67b985e30566064c05e8683030a05b2079c1c900ce491c0ae40e58482334411d803503e1016e07881a2804708ec01187b90ffe479402d40e38cca067206cc30703ce0afc14640cd805e056c0248112817f118c058c03f22a1027e45c80fd057902760e1800d8412003204cccd11cfe2d02041c461030501be25880e526190036006818a8073069409d401588c607ea006c00d085a227c8a880391682))) (q (q (ReplayFast.packedGroup 6 0x66006800701be057a00bc1a100b5004e18183051ebe28ea005c4690019000e0018089001900260cf8007807a08240c5800d000e0024033829500310026003800904820a9c010400782be0094278801f085a005c0a68a3b0f8a1ee4076803b09061f64009800700ae08cc057833b207a0574005808d204e1f1c3fb87c9102a002412081dd01aa003400d828100ce009c1cb80290042091487f846907c23bfc2ca820d22824aea010c00d00424452014c12f00824452013cf4f2229006e1c58038802f2d04104818b001a005c00cc01b0855005e2168153004a13c400f8009048200ec15380650f921f1c2a987f7223e186c00c8031002e01a40158092804b0824004803b085a00945a0800d048207740268153001a022421582a70316019c0af8495004e070c86b8813102a1fac3fb87c9005201e410b815c804b10b4006808908560024120802d0412062c01d8483029a009488f861b00320fd415381e900f200dc33087c90f8a04e487f88150fb246e42cd826100ce0f5c13e8071038500ae006849523fa06540e1816f0fae0722013c38b20ae080a004c04500122d0401d842d02be0a8401e8153004e01e43e387f7001a12540e1802902ba07e40154029801a47f40ca816f256e0722004c2a1085a00ec2418029029e0024278804701ce03bc0e1803d00f21f243e288030fb202ac119823d212643fa023c33d029e00a405787db0f8e0a8403c803c80130cf40a78029054208ec0768047015e079c3ed80090f76015a023c0ed1002200c3ed87bd10d6001c0f8404588560034234846f19a20a6c0c5403b800a00f201bc6690cca02c40c54005800a004602781c8800b00dc215803b00ce227c05880050586062a002c0050ca600ec033852522a202942308139008a01fa002c0590076019c01b842b000a13c400f800d00d201ac23180b1031600442308051085a01fc0c28047245e058c4ed91d713d101ae14a806b04fe0e9c1d98edc80d7205440787c91032040403c406980ce0a540ae82030331016601d8067006e10ac16180d280a300ec033803708560014278846100fe0b0c14a801f001a227c8a88011085a011409c8f7111221f0c767807921ae0e2c092922f02b90116008842d006e10ac14a800509e2007c842813d02c601e40a1815c80774454022815d012600dc2158011085a0a9c00284f1003e011c03c87c90aa6058c01d4047801a056443e8b40802f077406a800d04760914120801721fd01160af8037002210b40a4842b000a13c400f82a7122e1f243e087c50aa6200c3f287d90076059c5a080911eda0e2c7a78241047606ac19e80d901e20fdc028403b806e10ac1538011085a00fc0c5800509e24214020813901c60902008c0370856054c0084037801a034c00d9115006e0014278801f001a057405e82030292019c14e80790f921f0440a87e525f900de0068037085a037c049403781a6003402c85f480370a6c2fa4011854e0014278801f001a28ec3e487c10f8a154c42087b9113e02c40c5801b0062090400883f5061e11a433086650c72334407290ff027200d434c882701ce10840e1843102f100c610d80198162062c00c91508037227c058818b22a200142788a3b0f92154c11d824107ea006c1858019857e0b0c00c401b913e454400284f10476090412290ff0b3602c40c58a3b0f8a1ee43e48815003e194c3328139006218cc15a80671d86002400d81c32186024a018c72b02bd006e278800d09761a64662846909b50016104815f007a011c00d813d006e00ec1538031004a01e43e4855307ea0014153818b21fe1984187830b047a0afc0228240808f447c00d813d006e00ec1538031001a11b402381c3038e15248904047800a46e42268241003604f401b803b054e00c401280790f8e1fdc3e488391006154c1fa800d0112000c0508169000a0cf41e280470716146c06c853d04660a140d6816f01ce028a018c00d0112000c216801b00622d040b2815c8063003404480030036048c0b48037009e4454002813d03ba00f40e48291048200c43e387f703f24afc028c1c3218604e2027c46d0019001600280668037006c01e4047801a022400187190e5608141e64041856a237a00dc037003600340448003000a10b40c5806716820fd40208241008e46743309151237243fa023c1e9057e181c88a404180362d0419e815f006e00340448003085a0fd4153801b04022d0401280790f9220e41e2838b079a1c643e387f70a4614f43088f3f038605bc2b78565026e04e40e492bf02b9006e01e800d0112000c216804702ba050401b800500ce006c046804f00820902027c03d03ba0034026c291223d010601887c10fca414c015c46d0391006e015815f0196031400680410036001403381d7239a1482023c00d008200ac736825d000a0b5404b80c50d8207748258066806f0034044842a800b0034044842b031600dc01e8223058600f414a866500760fec185881b0f863b3c0028ec2807700f40068089018100de88a815f006e00f413b800d0112000c39590c3217e146c3d482010a7a09e414a81c7168100de0af9115091600f40068089000609e413b80f3031500ce019899909922342019c4c1097e235a006c00d0389008e01187c480433a3c215401d9ac603dc01f8580802f166c0664013804203b405640118476) (ReplayFast.packedGroup 5 0x6400e8001002a12f200dc01b03d500160028013809e04c2002c003004a10c401185730ace15bc0e1802f0082001446a80450062004c46588cd0a2a00a4019800b23ba234a011c72b000600fc0128431009e18bc315820f0a3e146c14785870b361b44354813d093200e401e8a3b00460902022c00903dd01060298118802b014c00a400f80a6003a01cc44d09e1001625d8004806f046c012403180060802017c001000d007600e92f4805b000c5a0402b800606e200bc003036100160018053002d000e0058cd1000e057c44f9151009e07240b3800309e200fc797818b007a04e400281b5092a070a000c001013500a600084ec801b022c006402780920032012c0010855007616f800c8033000415c4015800209aa007c26f0003013c88a815f007a0004341800f0e56006a007c00f222a00043418130801f0034003911500021a0c01f800f02be0224797840b0ae602ec1bd816709421bcc37c84990d5243143a980f903950006005801504820034044800f0392445401f815f038613c40008007031643fc668816706da06d407393190271000600681c90032445401f800f02be070c04484f1000207940fa8e21012200d481181b51086393429682a50239000600681c9222a003c01f81c3011213c4121800101fe01740db4001801a072400c9115001e057c0e1861b007a02242788001003a03dc811836d036a212c07381a7054a4c640dd813d0532017a000c00d0112003c22b80010032072488a803f02be070c27880f106da0e240938193054a3f4c8c78e24803300640ae40158392048400a800d001e022400581c3013213c2010ce7f19a1005687f800d005e445415b803f001e02242e2845908d2023c003800d222a00fc2e2800f08d2070c04484f1088a07240af8167002a01bc79780ff030201dc0be4015801a44542e2800f08d2070c04484f1088a07240af816700de3cbc03b8fe722fa3892007c03d017e0034234803d0042020c006808909e2008407f8035003205140038015001e078401e801f1b9e06dc0ac809100aa032408b4021807a0454006808909e20084007823f21fd0056010803d1c92003400a800f011213c444f823f03b1005600a803c801f44540c58241001a00f42308021009e022427880251c7a387400780fb05920752012c00d056e013c04484f1201233440e490ff059204e2007c00d056e001c06a80190d0a15d420587a3001e012c084824d04ae458a010c021222a476c1204021913e001c027803d003200846ca8683014a04d485d806080430784003803d00420e240498dcf1681008601e889f223a003400386830bc6019a00dc0a50445)) (q (ReplayFast.packedGroup 3 0x2401d804f007e189c77d8519126e24e44a188df0a4e056401540098076000c005804f091a137c25c802701c2003415f8007004a00f4000865303960fc40f4802c800b00943e487c111321f943d392510256073c7cd8066800700b40e1802f009e002c6688e7f03910006004801100021494052842d0ae6006a000c001000a02e40168139005e1bdc0e1800b0041000687f80130006009401f801903e6005c0f78661241607b40218cd7019e18ac80780a9047a0cf4561800f0001006601f90ff001600560c5802f006e3342009c72b00250016002803f00261cac02780070ae642e43cd820f08123f4c203800b0c5e) (ReplayFast.packedGroup 2 0x6300fe445400180010ae2001a000c02f004a00f41538001007a002c01f80050d02005487f40058002009401e801f0016013c01f86530012147c09e8a3b000e00b40e4813903163344905873b006a0574048819b057e0012004c001007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27540 : (runProg 6 (evenMask 217) (s27540,get4 s27540 0) p27540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h70 h72 h94 h98 h103 h104
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z925,Z5086,Z925,Z925⟩,⟨Z1641,(R Z6038 u70 70),Z1641,Z1641⟩,⟨Z2684,Z7629,Z2684,Z2684⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3776,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1067 u5 5) u53 53),Z5179,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z6846 u34 34) u98 98),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨Z2896,Z7831,Z2896,Z2896⟩⟩,⟨⟨Z598,(R (R Z4774 u8 8) u72 72),Z598,Z598⟩,⟨Z1214,Z5411,Z1214,Z1214⟩,⟨Z2272,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2272,Z2272⟩,Z3100⟩,⟨⟨Z747,(R (R Z4858 u8 8) u72 72),Z747,Z747⟩,⟨(R u91 Z1427 91),Z5688,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2516 121),Z7303,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3289⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z967 91),Z5106,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6232,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2771,(R (R Z7737 u34 34) u98 98),Z2771,Z2771⟩⟩,⟨⟨Z459,Z3835,Z459,Z459⟩,⟨(R u30 Z1106 30),Z5215,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2181,(R Z6900 u70 70),Z2181,Z2181⟩,(R u121 Z2933 121)⟩,⟨⟨Z617,(R (R Z4794 u8 8) u72 72),Z617,Z617⟩,⟨(R Z1248 u72 72),Z5465,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z7028 u70 70),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3179⟩,⟨⟨Z781,(R (R Z4878 u8 8) u72 72),Z781,Z781⟩,⟨(R u30 Z1501 30),Z5748,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2590 u98 98),Z7377,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3314⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,Z5131,Z1004,Z1004⟩,⟨Z1836,(R (R (R Z6537 u34 34) u98 98) u104 104),Z1836,Z1836⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z7756 u34 34) u98 98),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,⟨Z1151,Z5347,Z1151,Z1151⟩,⟨Z2227,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2227,Z2227⟩,(R u57 Z2956 57)⟩,⟨⟨Z673,(R (R Z4811 u8 8) u72 72),Z673,Z673⟩,⟨Z1347,Z5502,Z1347,Z1347⟩,⟨Z2437,Z7169,Z2437,Z2437⟩,Z3236⟩,⟨⟨Z822,(R (R Z4898 u8 8) u72 72),Z822,Z822⟩,⟨(R u30 Z1518 30),Z5775,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2645,(R Z7464 u104 104),Z2645,Z2645⟩,Z3372⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3719,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1031,Z5159,Z1031,Z1031⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z6718 u70 70),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨Z2866,(R Z7799 u104 104),Z2866,Z2866⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4754 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1187,Z5387,Z1187,Z1187⟩,⟨Z2254,(R Z6967 u70 70),Z2254,Z2254⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z698,(R (R Z4838 u8 8) u72 72),Z698,Z698⟩,⟨(R u91 Z1390 91),Z5633,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2459,(R (R Z7253 u34 34) u98 98),Z2459,Z2459⟩,Z3270⟩,⟨⟨Z883,Z5065,Z883,Z883⟩,⟨(R u91 Z1585 91),Z5850,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2661,Z7572,Z2661,Z2661⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3510,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z929,Z5090,Z929,Z929⟩,⟨Z1651,(R (R (R Z6061 u34 34) u70 70) u98 98),Z1651,Z1651⟩,⟨Z2689,(R (R Z7648 u34 34) u98 98),Z2689,Z2689⟩⟩,⟨⟨(R u103 Z346 103),Z3789,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1092 u69 69) u117 117),Z5183,(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,⟨Z2140,Z6852,Z2140,Z2140⟩,⟨(R Z2906 u104 104),Z7839,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z604,(R (R Z4779 u8 8) u72 72),Z604,Z604⟩,⟨(R Z1224 u8 8),Z5417,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2329,(R (R Z7010 u70 70) u104 104),Z2329,Z2329⟩,Z3105⟩,⟨⟨Z754,(R (R Z4862 u8 8) u72 72),Z754,Z754⟩,⟨Z1446,Z5696,Z1446,Z1446⟩,⟨Z2545,Z7337,Z2545,Z2545⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z5111,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,Z6268,Z1801,Z1801⟩,⟨Z2797,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z478,Z3860,Z478,Z478⟩,⟨(R u30 Z1110 30),Z5272,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2198,(R Z6911 u70 70),Z2198,Z2198⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4798 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1252 u72 72),Z5470,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2389,(R Z7032 u70 70),Z2389,Z2389⟩,Z3196⟩,⟨⟨(R Z801 u8 8),(R (R Z4885 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u30 Z1505 30),Z5752,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2600,Z7385,Z2600,Z2600⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1013,Z5136,Z1013,Z1013⟩,⟨Z1853,(R (R Z6544 u34 34) u98 98),Z1853,Z1853⟩,⟨Z2837,(R (R Z7763 u34 34) u98 98),Z2837,Z2837⟩⟩,⟨⟨Z509,Z3891,Z509,Z509⟩,⟨Z1163,Z5366,Z1163,Z1163⟩,⟨Z2233,(R Z6943 u70 70),Z2233,Z2233⟩,(R u121 Z2976 121)⟩,⟨⟨(R u30 Z679 30),(R (R Z4816 u8 8) u72 72),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1356 u94 94),Z5507,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2442,(R (R Z7192 u34 34) u98 98),Z2442,Z2442⟩,Z3257⟩,⟨⟨(R Z827 u72 72),(R (R Z4902 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u30 Z1524 30),Z5783,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2649,(R Z7493 u104 104),Z2649,Z2649⟩,Z3378⟩⟩,⟨⟨⟨Z182,Z3752,Z182,Z182⟩,⟨Z1035,Z5163,Z1035,Z1035⟩,⟨(R u103 (R u101 Z1997 101) 103),(R Z6727 u70 70),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2874,(R Z7806 u104 104),Z2874,Z2874⟩⟩,⟨⟨Z566,(R (R Z4758 u8 8) u72 72),Z566,Z566⟩,⟨Z1196,Z5397,Z1196,Z1196⟩,⟨Z2258,(R Z6976 u70 70),Z2258,Z2258⟩,Z3069⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z4843 u8 8) u72 72),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u27 Z1396 27),Z5638,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2465,(R Z7265 u104 104),Z2465,Z2465⟩,Z3274⟩,⟨⟨Z905,Z5071,Z905,Z905⟩,⟨(R u91 Z1592 91),Z5857,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2665,(R (R (R Z7589 u34 34) u98 98) u104 104),Z2665,Z2665⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z5095,Z933,Z933⟩,⟨(R Z1655 u94 94),(R (R Z6070 u70 70) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2695,Z7667,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z411 1),Z3820,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1096,Z5187,Z1096,Z1096⟩,⟨Z2150,Z6880,Z2150,Z2150⟩,(R u57 Z2916 57)⟩,⟨⟨Z609,(R (R Z4784 u8 8) u72 72),Z609,Z609⟩,⟨Z1228,Z5432,Z1228,Z1228⟩,⟨Z2348,(R (R Z7015 u70 70) u104 104),Z2348,Z2348⟩,(R u121 Z3132 121)⟩,⟨⟨Z761,(R (R Z4866 u8 8) u72 72),Z761,Z761⟩,⟨(R u30 Z1456 30),Z5713,(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨Z2563,(R (R Z7357 u34 34) u98 98),Z2563,Z2563⟩,Z3305⟩⟩,⟨⟨⟨Z88,Z3598,Z88,Z88⟩,⟨Z985,Z5115,Z985,Z985⟩,⟨Z1818,(R (R Z6312 u34 34) u98 98),Z1818,Z1818⟩,⟨(R (R Z2804 u102 102) u117 117),(R (R (R Z7746 u34 34) u98 98) u104 104),(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨Z483,Z3864,Z483,Z483⟩,⟨Z1122,Z5314,Z1122,Z1122⟩,⟨Z2217,(R Z6920 u70 70),Z2217,Z2217⟩,Z2946⟩,⟨⟨Z656,(R (R Z4802 u8 8) u72 72),Z656,Z656⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5489,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z7099 u104 104),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,(R Z3207 u94 94)⟩,⟨⟨Z806,(R (R Z4889 u8 8) u72 72),Z806,Z806⟩,⟨(R u30 Z1509 30),Z5760,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2618,Z7418,Z2618,Z2618⟩,Z3337⟩⟩,⟨⟨⟨Z139,Z3691,Z139,Z139⟩,⟨Z1021,Z5150,Z1021,Z1021⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6628 u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2854 u117 117),(R (R Z7768 u34 34) u98 98),(R Z2854 u117 117),(R Z2854 u117 117)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4742 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1176,Z5375,Z1176,Z1176⟩,⟨Z2238,(R Z6952 u70 70),Z2238,Z2238⟩,(R u121 Z2980 121)⟩,⟨⟨Z684,(R (R Z4824 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1379 91),Z5583,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2446,(R Z7207 u104 104),Z2446,Z2446⟩,Z3262⟩,⟨⟨(R u1 Z836 1),Z4983,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1558 27),Z5809,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2653,(R Z7504 u104 104),Z2653,Z2653⟩,Z3386⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3756,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1039,Z5171,Z1039,Z1039⟩,⟨(R (R u103 Z2009 103) u104 104),(R Z6756 u104 104),(R (R u103 Z2009 103) u104 104),(R (R u103 Z2009 103) u104 104)⟩,⟨Z2878,(R Z7813 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z580,(R (R Z4762 u8 8) u72 72),Z580,Z580⟩,⟨Z1200,Z5401,Z1200,Z1200⟩,⟨Z2264,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2264,Z2264⟩,Z3076⟩,⟨⟨Z726,(R (R Z4847 u8 8) u72 72),Z726,Z726⟩,⟨(R u27 Z1403 27),Z5646,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2474,(R Z7270 u104 104),Z2474,Z2474⟩,Z3278⟩,⟨⟨Z909,Z5076,Z909,Z909⟩,⟨Z1606,Z5863,Z1606,Z1606⟩,⟨Z2670,(R (R Z7595 u34 34) u98 98),Z2670,Z2670⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z5099,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1773,(R Z6088 u70 70),Z1773,Z1773⟩,⟨Z2699,(R (R (R Z7733 u34 34) u98 98) u104 104),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z441 65),Z3824,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1101,Z5191,Z1101,Z1101⟩,⟨(R Z2167 u98 98),(R Z6892 u70 70),(R Z2167 u98 98),(R Z2167 u98 98)⟩,(R u57 Z2929 57)⟩,⟨⟨Z613,(R (R Z4789 u8 8) u72 72),Z613,Z613⟩,⟨Z1236,Z5443,Z1236,Z1236⟩,⟨Z2374,(R Z7021 u70 70),Z2374,Z2374⟩,Z3158⟩,⟨⟨Z773,(R (R Z4873 u8 8) u72 72),Z773,Z773⟩,⟨(R Z1494 u94 94),Z5735,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2578,(R Z7372 u104 104),Z2578,Z2578⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3603,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1000,Z5126,Z1000,Z1000⟩,⟨Z1826,Z6424,Z1826,Z1826⟩,⟨Z2813,(R (R Z7750 u34 34) u98 98),Z2813,Z2813⟩⟩,⟨⟨Z491,Z3875,Z491,Z491⟩,⟨(R (R Z1142 u70 70) u94 94),Z5320,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z2222,(R Z6926 u70 70),Z2222,Z2222⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4806 u8 8) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5494,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2418,(R (R Z7132 u34 34) u98 98),Z2418,Z2418⟩,Z3211⟩,⟨⟨Z813,(R (R Z4894 u8 8) u72 72),Z813,Z813⟩,⟨(R u30 Z1513 30),Z5768,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2639,(R (R Z7447 u34 34) u98 98),Z2639,Z2639⟩,Z3353⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3708,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1027,Z5154,Z1027,Z1027⟩,⟨(R (R Z1870 u98 98) u104 104),Z6660,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2862,(R Z7774 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4749 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1181,Z5379,Z1181,Z1181⟩,⟨Z2245,(R Z6962 u70 70),Z2245,Z2245⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u30 Z688 30),(R (R Z4828 u8 8) u72 72),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1383 91),Z5599,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2452,Z7236,Z2452,Z2452⟩,Z3266⟩,⟨⟨(R u65 Z866 65),Z5058,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1571 27),Z5845,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2657,(R Z7543 u104 104),Z2657,Z2657⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3760,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1044,Z5175,Z1044,Z1044⟩,⟨(R (R Z2036 u8 8) u39 39),(R (R (R Z6840 u34 34) u98 98) u104 104),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2887,Z7818,Z2887,Z2887⟩⟩,⟨⟨Z592,(R (R Z4766 u8 8) u72 72),Z592,Z592⟩,⟨Z1206,Z5405,Z1206,Z1206⟩,⟨Z2268,(R (R (R Z6996 u34 34) u70 70) u98 98),Z2268,Z2268⟩,Z3096⟩,⟨⟨Z734,(R (R Z4854 u8 8) u72 72),Z734,Z734⟩,⟨(R u91 Z1423 91),Z5659,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2486 u104 104),(R (R Z7297 u34 34) u98 98),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3283⟩,⟨⟨Z920,Z5082,Z920,Z920⟩,⟨(R u30 Z1622 30),Z5871,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2679,(R Z7610 u104 104),Z2679,Z2679⟩,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5087,Z926,Z926⟩,⟨Z1642,(R Z6040 u70 70),Z1642,Z1642⟩,⟨Z2685,(R (R Z7643 u34 34) u98 98),Z2685,Z2685⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3784,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1070,Z5180,Z1070,Z1070⟩,⟨Z2117,(R (R Z6847 u34 34) u98 98),Z2117,Z2117⟩,⟨Z2898,Z7833,Z2898,Z2898⟩⟩,⟨⟨Z600,(R (R Z4775 u8 8) u72 72),Z600,Z600⟩,⟨Z1216,Z5412,Z1216,Z1216⟩,⟨Z2273,(R Z7003 u70 70),Z2273,Z2273⟩,Z3101⟩,⟨⟨Z751,(R (R Z4859 u8 8) u72 72),Z751,Z751⟩,⟨(R u91 Z1428 91),Z5691,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),Z7304,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),Z5107,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u103 Z1797 103),Z6244,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2790,(R (R Z7739 u34 34) u98 98),Z2790,Z2790⟩⟩,⟨⟨Z471,Z3854,Z471,Z471⟩,⟨Z1107,Z5221,Z1107,Z1107⟩,⟨Z2188,(R Z6901 u70 70),Z2188,Z2188⟩,(R u121 Z2935 121)⟩,⟨⟨Z618,(R (R Z4795 u8 8) u72 72),Z618,Z618⟩,⟨Z1249,Z5467,Z1249,Z1249⟩,⟨(R Z2381 u102 102),(R Z7029 u70 70),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3186⟩,⟨⟨Z796,(R (R Z4882 u8 8) u72 72),Z796,Z796⟩,⟨(R u30 Z1502 30),Z5749,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2591 u98 98),Z7378,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,Z5132,Z1005,Z1005⟩,⟨Z1837,(R (R (R Z6538 u34 34) u98 98) u104 104),Z1837,Z1837⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7758 u34 34) u98 98),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z506,Z3884,Z506,Z506⟩,⟨Z1152,Z5348,Z1152,Z1152⟩,⟨Z2228,(R (R Z6938 u70 70) u104 104),Z2228,Z2228⟩,(R u121 Z2973 121)⟩,⟨⟨(R u30 Z674 30),(R (R Z4812 u8 8) u72 72),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1353,Z5503,Z1353,Z1353⟩,⟨Z2438,(R (R Z7178 u34 34) u98 98),Z2438,Z2438⟩,Z3239⟩,⟨⟨(R Z824 u72 72),(R (R Z4899 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u30 Z1520 30),Z5776,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2646,(R Z7467 u104 104),Z2646,Z2646⟩,Z3373⟩⟩,⟨⟨⟨Z175,Z3722,Z175,Z175⟩,⟨Z1032,Z5160,Z1032,Z1032⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6719 u70 70),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2867,(R Z7802 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4755 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1188,Z5390,Z1188,Z1188⟩,⟨Z2255,(R Z6969 u70 70),Z2255,Z2255⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z701,(R (R Z4839 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1391 91),Z5634,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2461,(R (R Z7254 u34 34) u98 98),Z2461,Z2461⟩,Z3271⟩,⟨⟨Z896,Z5066,Z896,Z896⟩,⟨(R u91 Z1586 91),Z5851,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2662,Z7573,Z2662,Z2662⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z930,Z5091,Z930,Z930⟩,⟨Z1652,(R (R (R Z6062 u34 34) u70 70) u98 98),Z1652,Z1652⟩,⟨Z2691,(R (R Z7650 u34 34) u98 98),Z2691,Z2691⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3799,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1093 u69 69) u117 117),Z5184,(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨(R Z2143 u34 34),(R Z6856 u104 104),(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R Z2908 u104 104),Z7847,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z605,(R (R Z4781 u8 8) u72 72),Z605,Z605⟩,⟨(R Z1225 u8 8),Z5424,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2341,(R (R Z7011 u70 70) u104 104),Z2341,Z2341⟩,(R u57 Z3106 57)⟩,⟨⟨Z755,(R (R Z4863 u8 8) u72 72),Z755,Z755⟩,⟨Z1447,Z5700,Z1447,Z1447⟩,⟨Z2554,Z7338,Z2554,Z2554⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z979 91),Z5112,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u103 Z1808 103),Z6272,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2800 u102 102) u117 117),(R (R (R Z7743 u34 34) u98 98) u104 104),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨Z480,Z3861,Z480,Z480⟩,⟨(R u30 Z1112 30),Z5273,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2203,(R Z6913 u70 70),Z2203,Z2203⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z4799 u8 8) u72 72),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1253 u72 72),Z5476,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2392,(R Z7033 u70 70),Z2392,Z2392⟩,Z3198⟩,⟨⟨(R Z802 u8 8),(R (R Z4886 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1506 30),Z5754,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2606,Z7386,Z2606,Z2606⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1014,Z5137,Z1014,Z1014⟩,⟨Z1854,(R (R Z6548 u34 34) u98 98),Z1854,Z1854⟩,⟨(R u103 Z2838 103),(R (R Z7764 u34 34) u98 98),(R u103 Z2838 103),(R u103 Z2838 103)⟩⟩,⟨⟨Z510,(R (R Z4733 u8 8) u72 72),Z510,Z510⟩,⟨Z1164,Z5369,Z1164,Z1164⟩,⟨Z2234,(R Z6945 u70 70),Z2234,Z2234⟩,(R u121 Z2977 121)⟩,⟨⟨(R u30 Z681 30),(R (R Z4819 u8 8) u72 72),(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R Z1358 u94 94),Z5516,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2443,(R Z7194 u104 104),Z2443,Z2443⟩,Z3258⟩,⟨⟨(R Z828 u72 72),(R (R Z4903 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u30 Z1525 30),Z5784,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2650,Z7497,Z2650,Z2650⟩,Z3382⟩⟩,⟨⟨⟨Z187,Z3753,Z187,Z187⟩,⟨Z1036,Z5164,Z1036,Z1036⟩,⟨(R u103 (R u101 Z1998 101) 103),(R Z6730 u70 70),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨Z2875,(R Z7807 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z570,(R (R Z4759 u8 8) u72 72),Z570,Z570⟩,⟨Z1197,Z5398,Z1197,Z1197⟩,⟨Z2259,(R Z6977 u70 70),Z2259,Z2259⟩,Z3073⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4844 u8 8) u72 72),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u27 Z1397 27),Z5643,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2467,(R Z7266 u104 104),Z2467,Z2467⟩,Z3275⟩,⟨⟨Z906,Z5072,Z906,Z906⟩,⟨(R u91 Z1596 91),Z5859,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2666,(R (R Z7592 u34 34) u98 98),Z2666,Z2666⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,Z5096,Z934,Z934⟩,⟨(R Z1656 u94 94),(R Z6076 u70 70),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2696,Z7674,Z2696,Z2696⟩⟩,⟨⟨(R u1 Z415 1),Z3821,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1097 30),Z5188,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2155,(R Z6888 u70 70),Z2155,Z2155⟩,(R u57 Z2917 57)⟩,⟨⟨Z610,(R (R Z4785 u8 8) u72 72),Z610,Z610⟩,⟨Z1229,Z5433,Z1229,Z1229⟩,⟨Z2367,(R Z7016 u70 70),Z2367,Z2367⟩,(R u121 Z3138 121)⟩,⟨⟨Z764,(R (R Z4867 u8 8) u72 72),Z764,Z764⟩,⟨Z1473,Z5724,Z1473,Z1473⟩,⟨Z2568,(R (R Z7358 u34 34) u98 98),Z2568,Z2568⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3599,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z989,Z5116,Z989,Z989⟩,⟨Z1823,Z6328,Z1823,Z1823⟩,⟨(R Z2805 u102 102),(R (R (R Z7747 u34 34) u98 98) u104 104),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z484,Z3866,Z484,Z484⟩,⟨Z1125,Z5315,Z1125,Z1125⟩,⟨Z2219,(R (R (R Z6922 u34 34) u70 70) u98 98),Z2219,Z2219⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z665 u69 69),(R (R Z4803 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5490,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z7108 u34 34) u98 98),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,(R Z3208 u94 94)⟩,⟨⟨Z807,(R (R Z4890 u8 8) u72 72),Z807,Z807⟩,⟨(R u30 Z1510 30),Z5763,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2621,(R (R Z7424 u34 34) u98 98),Z2621,Z2621⟩,Z3341⟩⟩,⟨⟨⟨Z141,Z3692,Z141,Z141⟩,⟨Z1022,Z5151,Z1022,Z1022⟩,⟨(R (R Z1867 u98 98) u104 104),Z6636,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2859,(R Z7769 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z534,(R (R Z4743 u8 8) u72 72),Z534,Z534⟩,⟨Z1177,Z5376,Z1177,Z1177⟩,⟨Z2239,(R Z6954 u70 70),Z2239,Z2239⟩,(R u121 Z2981 121)⟩,⟨⟨(R u30 Z685 30),(R (R Z4825 u8 8) u72 72),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1380 91),Z5587,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2447,(R Z7219 u104 104),Z2447,Z2447⟩,Z3263⟩,⟨⟨(R u1 Z842 1),Z4986,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u27 Z1565 27),Z5819,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2654,Z7509,Z2654,Z2654⟩,Z3388⟩⟩,⟨⟨⟨Z191,Z3757,Z191,Z191⟩,⟨Z1040,Z5172,Z1040,Z1040⟩,⟨(R u38 Z2022 38),(R Z6798 u104 104),(R u38 Z2022 38),(R u38 Z2022 38)⟩,⟨Z2879,(R Z7814 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z583,(R (R Z4763 u8 8) u72 72),Z583,Z583⟩,⟨Z1201,Z5402,Z1201,Z1201⟩,⟨Z2265,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u104 104),Z2265,Z2265⟩,Z3089⟩,⟨⟨Z728,(R (R Z4848 u8 8) u72 72),Z728,Z728⟩,⟨(R u27 Z1404 27),Z5649,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2477,(R Z7271 u104 104),Z2477,Z2477⟩,Z3279⟩,⟨⟨Z911,Z5078,Z911,Z911⟩,⟨Z1614,Z5865,Z1614,Z1614⟩,⟨Z2672,(R Z7597 u104 104),Z2672,Z2672⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3546,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z945 27),Z5100,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6092 u70 70),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2753,(R (R Z7734 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z443 65),Z3825,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1102,Z5192,Z1102,Z1102⟩,⟨(R Z2168 u98 98),(R Z6895 u70 70),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2930 121)⟩,⟨⟨Z614,(R (R Z4791 u8 8) u72 72),Z614,Z614⟩,⟨Z1238,Z5450,Z1238,Z1238⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z7022 u70 70),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,(R u30 Z3173 30)⟩,⟨⟨Z775,(R (R Z4874 u8 8) u72 72),Z775,Z775⟩,⟨(R Z1495 u94 94),Z5736,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2580,(R Z7373 u104 104),Z2580,Z2580⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1001,Z5127,Z1001,Z1001⟩,⟨Z1827,Z6432,Z1827,Z1827⟩,⟨Z2815,(R (R Z7751 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z497,Z3880,Z497,Z497⟩,⟨(R (R Z1145 u70 70) u94 94),Z5321,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z2223,(R Z6927 u70 70),Z2223,Z2223⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4807 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1307,Z5496,Z1307,Z1307⟩,⟨(R Z2431 u109 109),(R (R Z7133 u34 34) u98 98),(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3219⟩,⟨⟨Z815,(R (R Z4895 u8 8) u72 72),Z815,Z815⟩,⟨(R u30 Z1514 30),Z5769,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2641,(R (R Z7448 u34 34) u98 98),Z2641,Z2641⟩,Z3355⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3710,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1028,Z5155,Z1028,Z1028⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6676,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨Z2863,Z7782,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4751 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1182,Z5382,Z1182,Z1182⟩,⟨Z2248,(R Z6964 u70 70),Z2248,Z2248⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z689,(R (R Z4831 u8 8) u72 72),Z689,Z689⟩,⟨(R u91 Z1387 91),Z5601,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2453,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2453,Z2453⟩,Z3267⟩,⟨⟨(R u65 Z868 65),Z5059,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u27 Z1572 27),Z5847,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2658,(R Z7545 u104 104),Z2658,Z2658⟩,Z3417⟩⟩,⟨⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R Z1063 u5 5),Z5176,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u57 Z2067 57),(R (R Z6841 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2889,Z7820,Z2889,Z2889⟩⟩,⟨⟨Z593,(R (R Z4767 u8 8) u72 72),Z593,Z593⟩,⟨Z1208,Z5408,Z1208,Z1208⟩,⟨Z2269,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2269,Z2269⟩,Z3097⟩,⟨⟨Z735,(R (R Z4855 u8 8) u72 72),Z735,Z735⟩,⟨(R u91 Z1424 91),Z5667,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2487 u104 104),(R Z7299 u104 104),(R Z2487 u104 104),(R Z2487 u104 104)⟩,Z3284⟩,⟨⟨Z922,Z5083,Z922,Z922⟩,⟨Z1626,Z5872,Z1626,Z1626⟩,⟨Z2680,Z7617,Z2680,Z2680⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3508,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,Z5088,Z927,Z927⟩,⟨Z1649,(R Z6044 u70 70),Z1649,Z1649⟩,⟨Z2687,(R (R (R Z7644 u34 34) u98 98) u104 104),Z2687,Z2687⟩⟩,⟨⟨Z343,Z3786,Z343,Z343⟩,⟨(R Z1089 u69 69),Z5181,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R Z2138 u34 34),(R Z6848 u104 104),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨Z2900,Z7836,Z2900,Z2900⟩⟩,⟨⟨Z602,(R (R Z4776 u8 8) u72 72),Z602,Z602⟩,⟨Z1219,Z5414,Z1219,Z1219⟩,⟨Z2274,(R Z7004 u70 70),Z2274,Z2274⟩,Z3102⟩,⟨⟨Z752,(R (R Z4860 u8 8) u72 72),Z752,Z752⟩,⟨(R u91 Z1429 91),Z5693,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7324 u104 104),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3295⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z971 91),Z5108,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u103 Z1798 103),Z6248,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2792,(R (R Z7740 u34 34) u98 98),Z2792,Z2792⟩⟩,⟨⟨Z472,Z3858,Z472,Z472⟩,⟨Z1108,Z5248,Z1108,Z1108⟩,⟨Z2193,(R (R (R Z6907 u34 34) u70 70) u98 98),Z2193,Z2193⟩,(R u121 Z2936 121)⟩,⟨⟨Z621,(R (R Z4796 u8 8) u72 72),Z621,Z621⟩,⟨(R Z1250 u72 72),Z5468,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2382,(R Z7030 u70 70),Z2382,Z2382⟩,Z3187⟩,⟨⟨(R Z798 u8 8),(R (R Z4883 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1503 30),Z5750,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2593 u98 98),Z7382,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,Z5134,Z1008,Z1008⟩,⟨Z1838,(R (R (R Z6539 u34 34) u98 98) u104 104),Z1838,Z1838⟩,⟨(R Z2831 u39 39),(R (R Z7759 u34 34) u98 98),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z507,Z3885,Z507,Z507⟩,⟨Z1155,Z5353,Z1155,Z1155⟩,⟨Z2229,(R Z6940 u70 70),Z2229,Z2229⟩,(R u121 Z2974 121)⟩,⟨⟨Z676,(R (R Z4814 u8 8) u72 72),Z676,Z676⟩,⟨(R Z1354 u94 94),Z5505,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2440,(R Z7180 u104 104),Z2440,Z2440⟩,Z3240⟩,⟨⟨(R Z825 u72 72),(R (R Z4900 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u30 Z1521 30),Z5779,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2647,Z7475,Z2647,Z2647⟩,Z3375⟩⟩,⟨⟨⟨Z176,Z3727,Z176,Z176⟩,⟨Z1033,Z5161,Z1033,Z1033⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R (R Z6721 u34 34) u70 70) u98 98),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨Z2868,(R Z7803 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z560,(R (R Z4756 u8 8) u72 72),Z560,Z560⟩,⟨Z1189,Z5392,Z1189,Z1189⟩,⟨Z2256,(R Z6970 u70 70),Z2256,Z2256⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z704,(R (R Z4840 u8 8) u72 72),Z704,Z704⟩,⟨(R u91 Z1392 91),Z5636,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2462,(R (R Z7255 u34 34) u98 98),Z2462,Z2462⟩,Z3272⟩,⟨⟨Z898,Z5067,Z898,Z898⟩,⟨(R u91 Z1590 91),Z5853,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2663,Z7574,Z2663,Z2663⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3517,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z931,Z5092,Z931,Z931⟩,⟨(R Z1653 u94 94),(R (R (R Z6063 u34 34) u70 70) u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2692,(R (R Z7651 u34 34) u98 98),Z2692,Z2692⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨(R (R Z1094 u69 69) u117 117),Z5185,(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨Z2144,(R Z6859 u104 104),Z2144,Z2144⟩,⟨(R Z2910 u104 104),Z7851,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z606,(R (R Z4782 u8 8) u72 72),Z606,Z606⟩,⟨(R Z1226 u8 8),Z5430,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2342,(R (R Z7012 u70 70) u104 104),Z2342,Z2342⟩,(R u57 Z3112 57)⟩,⟨⟨Z758,(R (R Z4864 u8 8) u72 72),Z758,Z758⟩,⟨(R u30 Z1449 30),Z5708,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2556,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2556,Z2556⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z980 91),Z5113,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,Z6276,Z1811,Z1811⟩,⟨(R (R Z2802 u102 102) u117 117),(R (R (R Z7744 u34 34) u98 98) u104 104),(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨Z481,Z3862,Z481,Z481⟩,⟨(R u30 Z1113 30),Z5303,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2205,(R Z6916 u70 70),Z2205,Z2205⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z4800 u8 8) u72 72),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5481,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2401,(R Z7036 u70 70),Z2401,Z2401⟩,Z3201⟩,⟨⟨(R Z803 u8 8),(R (R Z4887 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u30 Z1507 30),Z5757,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2613,Z7394,Z2613,Z2613⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1016,Z5148,Z1016,Z1016⟩,⟨Z1864,(R (R Z6556 u34 34) u98 98),Z1864,Z1864⟩,⟨(R u103 Z2842 103),(R (R Z7765 u34 34) u98 98),(R u103 Z2842 103),(R u103 Z2842 103)⟩⟩,⟨⟨Z511,(R (R Z4740 u8 8) u72 72),Z511,Z511⟩,⟨Z1167,Z5370,Z1167,Z1167⟩,⟨Z2235,(R (R (R Z6949 u34 34) u70 70) u98 98),Z2235,Z2235⟩,(R u121 Z2978 121)⟩,⟨⟨Z682,(R (R Z4822 u8 8) u72 72),Z682,Z682⟩,⟨(R u27 Z1377 27),Z5538,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2444,Z7198,Z2444,Z2444⟩,Z3259⟩,⟨⟨(R Z829 u72 72),Z4911,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u30 Z1526 30),Z5785,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2651,Z7498,Z2651,Z2651⟩,Z3384⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3754,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1037,Z5165,Z1037,Z1037⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6746,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2876,(R Z7811 u104 104),Z2876,Z2876⟩⟩,⟨⟨Z576,(R (R Z4760 u8 8) u72 72),Z576,Z576⟩,⟨Z1198,Z5399,Z1198,Z1198⟩,⟨Z2261,(R Z6979 u70 70),Z2261,Z2261⟩,Z3074⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z4845 u8 8) u72 72),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u27 Z1399 27),Z5644,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2471,(R Z7267 u104 104),Z2471,Z2471⟩,Z3276⟩,⟨⟨Z907,Z5073,Z907,Z907⟩,⟨(R u91 Z1597 91),Z5860,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2667,(R (R Z7593 u34 34) u98 98),Z2667,Z2667⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z5097,Z935,Z935⟩,⟨(R Z1658 u94 94),(R Z6080 u70 70),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2697,Z7676,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z434 65),Z3822,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1098,Z5189,Z1098,Z1098⟩,⟨Z2156,(R Z6889 u70 70),Z2156,Z2156⟩,(R u57 Z2923 57)⟩,⟨⟨Z611,(R (R Z4787 u8 8) u72 72),Z611,Z611⟩,⟨Z1232,Z5436,Z1232,Z1232⟩,⟨Z2368,(R Z7017 u70 70),Z2368,Z2368⟩,(R u121 Z3144 121)⟩,⟨⟨Z765,(R (R Z4868 u8 8) u72 72),Z765,Z765⟩,⟨Z1487,Z5731,Z1487,Z1487⟩,⟨Z2571,(R (R Z7359 u34 34) u98 98),Z2571,Z2571⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3601,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,Z5117,Z992,Z992⟩,⟨Z1824,(R Z6370 u104 104),Z1824,Z1824⟩,⟨Z2806,(R (R Z7748 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z485,Z3868,Z485,Z485⟩,⟨Z1128,Z5316,Z1128,Z1128⟩,⟨Z2220,(R (R Z6924 u70 70) u104 104),Z2220,Z2220⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4804 u8 8) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5491,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2407 u39 39),(R Z7110 u104 104),(R Z2407 u39 39),(R Z2407 u39 39)⟩,(R Z3209 u94 94)⟩,⟨⟨Z809,(R (R Z4891 u8 8) u72 72),Z809,Z809⟩,⟨(R u30 Z1511 30),Z5764,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2623,(R Z7426 u104 104),Z2623,Z2623⟩,Z3351⟩⟩,⟨⟨⟨Z149,Z3694,Z149,Z149⟩,⟨Z1025,Z5152,Z1025,Z1025⟩,⟨(R Z1868 u98 98),Z6640,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2860,(R Z7772 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4747 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1178,Z5377,Z1178,Z1178⟩,⟨Z2240,(R Z6959 u70 70),Z2240,Z2240⟩,(R u121 Z2982 121)⟩,⟨⟨Z686,(R (R Z4826 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1381 91),Z5591,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2449,(R Z7230 u104 104),Z2449,Z2449⟩,Z3264⟩,⟨⟨(R u65 Z859 65),Z5014,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1566 27),Z5824,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2655,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2655,Z2655⟩,Z3390⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3758,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1041,Z5173,Z1041,Z1041⟩,⟨(R u38 Z2023 38),(R (R Z6819 u34 34) u98 98),(R u38 Z2023 38),(R u38 Z2023 38)⟩,⟨Z2881,(R Z7815 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z588,(R (R Z4764 u8 8) u72 72),Z588,Z588⟩,⟨Z1202,Z5403,Z1202,Z1202⟩,⟨Z2266,(R (R (R Z6994 u34 34) u70 70) u98 98),Z2266,Z2266⟩,Z3092⟩,⟨⟨Z731,(R (R Z4849 u8 8) u72 72),Z731,Z731⟩,⟨(R u91 Z1421 91),Z5651,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2480,Z7279,Z2480,Z2480⟩,Z3281⟩,⟨⟨Z914,Z5079,Z914,Z914⟩,⟨(R u30 Z1620 30),Z5869,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2676,(R Z7607 u104 104),Z2676,Z2676⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨Z35,Z3548,Z35,Z35⟩,⟨(R u27 Z954 27),Z5101,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6100 u70 70),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2764,(R (R Z7735 u34 34) u98 98),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z450 65),Z3829,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1103 30),Z5208,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2170,(R Z6897 u70 70),Z2170,Z2170⟩,(R u121 Z2931 121)⟩,⟨⟨Z615,(R (R Z4792 u8 8) u72 72),Z615,Z615⟩,⟨Z1242,Z5451,Z1242,Z1242⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z7023 u70 70),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,(R u30 Z3174 30)⟩,⟨⟨Z776,(R (R Z4876 u8 8) u72 72),Z776,Z776⟩,⟨(R Z1496 u94 94),Z5737,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2585,(R Z7375 u104 104),Z2585,Z2585⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1002,Z5128,Z1002,Z1002⟩,⟨Z1828,Z6436,Z1828,Z1828⟩,⟨Z2824,(R (R Z7754 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z499,Z3881,Z499,Z499⟩,⟨(R (R Z1147 u70 70) u94 94),Z5322,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z2224,(R Z6928 u70 70),Z2224,Z2224⟩,(R u57 Z2952 57)⟩,⟨⟨Z671,(R (R Z4809 u8 8) u72 72),Z671,Z671⟩,⟨(R u30 Z1324 30),Z5500,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2435,(R (R Z7135 u34 34) u98 98),Z2435,Z2435⟩,Z3233⟩,⟨⟨Z816,(R (R Z4896 u8 8) u72 72),Z816,Z816⟩,⟨(R u30 Z1516 30),Z5770,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2642,(R (R Z7449 u34 34) u98 98),Z2642,Z2642⟩,Z3357⟩⟩,⟨⟨⟨Z165,Z3715,Z165,Z165⟩,⟨Z1029,Z5156,Z1029,Z1029⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6700,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2864,(R Z7797 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4752 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1183,Z5383,Z1183,Z1183⟩,⟨Z2251,(R Z6965 u70 70),Z2251,Z2251⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u30 Z690 30),(R (R Z4834 u8 8) u72 72),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1388 91),Z5604,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2455,(R (R Z7250 u34 34) u98 98),Z2455,Z2455⟩,Z3268⟩,⟨⟨(R u65 Z875 65),Z5061,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u91 Z1580 91),Z5848,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2659,(R (R Z7568 u34 34) u98 98),Z2659,Z2659⟩,Z3418⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3763,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5177,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u121 Z2093 121),(R (R Z6843 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2890,Z7822,Z2890,Z2890⟩⟩,⟨⟨Z595,(R (R Z4769 u8 8) u72 72),Z595,Z595⟩,⟨Z1210,Z5409,Z1210,Z1210⟩,⟨Z2270,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2270,Z2270⟩,Z3098⟩,⟨⟨Z737,(R (R Z4856 u8 8) u72 72),Z737,Z737⟩,⟨(R u91 Z1425 91),Z5668,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2488,Z7301,Z2488,Z2488⟩,Z3285⟩,⟨⟨Z923,Z5084,Z923,Z923⟩,⟨Z1631,Z5968,Z1631,Z1631⟩,⟨Z2681,Z7623,Z2681,Z2681⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3509,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z928,Z5089,Z928,Z928⟩,⟨Z1650,(R Z6056 u70 70),Z1650,Z1650⟩,⟨Z2688,(R (R Z7647 u34 34) u98 98),Z2688,Z2688⟩⟩,⟨⟨(R u103 Z345 103),Z3787,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1091 u69 69) u117 117),Z5182,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨(R Z2139 u34 34),Z6849,(R Z2139 u34 34),(R Z2139 u34 34)⟩,⟨Z2903,Z7838,Z2903,Z2903⟩⟩,⟨⟨Z603,(R (R Z4777 u8 8) u72 72),Z603,Z603⟩,⟨(R Z1222 u8 8),Z5415,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2275,(R Z7008 u70 70),Z2275,Z2275⟩,Z3103⟩,⟨⟨Z753,(R (R Z4861 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1430 91),Z5695,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,(R Z7335 u104 104),Z2541,Z2541⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z973 91),Z5109,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1799,(R Z6264 u104 104),Z1799,Z1799⟩,⟨Z2794,(R (R (R Z7741 u34 34) u98 98) u104 104),Z2794,Z2794⟩⟩,⟨⟨Z475,Z3859,Z475,Z475⟩,⟨(R u30 Z1109 30),Z5264,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2197,(R (R Z6909 u70 70) u104 104),Z2197,Z2197⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4797 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1251 u72 72),Z5469,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2388,(R Z7031 u70 70),Z2388,Z2388⟩,Z3192⟩,⟨⟨(R Z799 u8 8),(R (R Z4884 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1504 30),Z5751,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2594,Z7383,Z2594,Z2594⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1011,Z5135,Z1011,Z1011⟩,⟨Z1852,(R (R (R Z6540 u34 34) u98 98) u104 104),Z1852,Z1852⟩,⟨(R (R Z2832 u39 39) u53 53),(R (R Z7762 u34 34) u98 98),(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z508,Z3887,Z508,Z508⟩,⟨Z1158,Z5361,Z1158,Z1158⟩,⟨Z2231,(R Z6942 u70 70),Z2231,Z2231⟩,(R u121 Z2975 121)⟩,⟨⟨(R u30 Z677 30),(R (R Z4815 u8 8) u72 72),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1355 u94 94),Z5506,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2441,Z7182,Z2441,Z2441⟩,Z3246⟩,⟨⟨Z826,(R (R Z4901 u8 8) u72 72),Z826,Z826⟩,⟨(R u30 Z1523 30),Z5780,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2648,(R (R Z7491 u34 34) u98 98),Z2648,Z2648⟩,Z3376⟩⟩,⟨⟨⟨Z181,Z3750,Z181,Z181⟩,⟨Z1034,Z5162,Z1034,Z1034⟩,⟨(R u103 (R u101 Z1996 101) 103),(R Z6726 u70 70),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2869,(R Z7804 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z565,(R (R Z4757 u8 8) u72 72),Z565,Z565⟩,⟨Z1195,Z5394,Z1195,Z1195⟩,⟨Z2257,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2257,Z2257⟩,Z3052⟩,⟨⟨Z710,(R (R Z4842 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1393 91),Z5637,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2464,(R Z7257 u104 104),Z2464,Z2464⟩,Z3273⟩,⟨⟨Z904,Z5070,Z904,Z904⟩,⟨(R u91 Z1591 91),Z5854,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2664,Z7575,Z2664,Z2664⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,Z5093,Z932,Z932⟩,⟨(R Z1654 u94 94),(R (R (R Z6064 u34 34) u70 70) u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2693,(R Z7663 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z408 1),Z3818,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1095,Z5186,Z1095,Z1095⟩,⟨Z2147,Z6869,Z2147,Z2147⟩,(R Z2911 u104 104)⟩,⟨⟨Z608,(R (R Z4783 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1227 u8 8),Z5431,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2345,(R (R Z7014 u70 70) u104 104),Z2345,Z2345⟩,(R u57 Z3118 57)⟩,⟨⟨Z760,(R (R Z4865 u8 8) u72 72),Z760,Z760⟩,⟨(R u30 Z1455 30),Z5711,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2562 u34 34),(R (R Z7356 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z982 91),Z5114,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1815 u97 97),Z6280,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2803 u102 102) u117 117),(R (R (R Z7745 u34 34) u98 98) u104 104),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨Z482,Z3863,Z482,Z482⟩,⟨(R u30 Z1115 30),Z5309,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2207,(R Z6917 u70 70),Z2207,Z2207⟩,(R u121 Z2945 121)⟩,⟨⟨Z647,(R (R Z4801 u8 8) u72 72),Z647,Z647⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5487,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2403 u39 39) u45 45),(R (R Z7097 u34 34) u98 98),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,(R Z3206 u94 94)⟩,⟨⟨Z804,(R (R Z4888 u8 8) u72 72),Z804,Z804⟩,⟨(R u30 Z1508 30),Z5758,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2616,(R Z7403 u104 104),Z2616,Z2616⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,Z5149,Z1018,Z1018⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z6568 u34 34) u98 98),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u103 Z2852 103),(R (R Z7767 u34 34) u98 98),(R u103 Z2852 103),(R u103 Z2852 103)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4741 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1175,Z5372,Z1175,Z1175⟩,⟨Z2237,(R (R Z6951 u70 70) u104 104),Z2237,Z2237⟩,(R u121 Z2979 121)⟩,⟨⟨(R u30 Z683 30),(R (R Z4823 u8 8) u72 72),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1378 91),Z5581,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2445,(R (R Z7205 u34 34) u98 98),Z2445,Z2445⟩,Z3260⟩,⟨⟨Z830,Z4981,Z830,Z830⟩,⟨Z1553,Z5797,Z1553,Z1553⟩,⟨Z2652,(R (R Z7502 u34 34) u98 98),Z2652,Z2652⟩,Z3385⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3755,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1038,Z5169,Z1038,Z1038⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z6754 u34 34) u98 98),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨Z2877,(R Z7812 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z578,(R (R Z4761 u8 8) u72 72),Z578,Z578⟩,⟨Z1199,Z5400,Z1199,Z1199⟩,⟨Z2263,(R Z6980 u70 70),Z2263,Z2263⟩,Z3075⟩,⟨⟨Z724,(R (R Z4846 u8 8) u72 72),Z724,Z724⟩,⟨(R u27 Z1402 27),Z5645,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2473,(R Z7268 u104 104),Z2473,Z2473⟩,Z3277⟩,⟨⟨Z908,Z5075,Z908,Z908⟩,⟨(R u91 Z1598 91),Z5862,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2668,(R (R Z7594 u34 34) u98 98),Z2668,Z2668⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z5098,Z936,Z936⟩,⟨Z1765,(R Z6084 u70 70),Z1765,Z1765⟩,⟨Z2698,Z7683,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z437 65),Z3823,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1100 30),Z5190,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2162,(R (R (R Z6891 u34 34) u70 70) u98 98),Z2162,Z2162⟩,(R u57 Z2924 57)⟩,⟨⟨Z612,(R (R Z4788 u8 8) u72 72),Z612,Z612⟩,⟨Z1234,Z5438,Z1234,Z1234⟩,⟨Z2371,(R Z7018 u70 70),Z2371,Z2371⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨Z771,(R (R Z4869 u8 8) u72 72),Z771,Z771⟩,⟨Z1493,Z5734,Z1493,Z1493⟩,⟨Z2574,(R Z7371 u104 104),Z2574,Z2574⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3602,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z993,Z5122,Z993,Z993⟩,⟨Z1825,(R Z6372 u104 104),Z1825,Z1825⟩,⟨Z2811,(R (R Z7749 u34 34) u98 98),Z2811,Z2811⟩⟩,⟨⟨Z488,Z3874,Z488,Z488⟩,⟨Z1134,Z5317,Z1134,Z1134⟩,⟨Z2221,(R Z6925 u70 70),Z2221,Z2221⟩,(R u57 Z2949 57)⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4805 u8 8) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5493,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u103 Z2417 103),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u103 Z2417 103),(R u103 Z2417 103)⟩,(R Z3210 u94 94)⟩,⟨⟨Z810,(R (R Z4893 u8 8) u72 72),Z810,Z810⟩,⟨(R u30 Z1512 30),Z5765,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2630,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2630,Z2630⟩,Z3352⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3696,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1026,Z5153,Z1026,Z1026⟩,⟨(R Z1869 u104 104),Z6656,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2861,(R Z7773 u104 104),Z2861,Z2861⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4748 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1180,Z5378,Z1180,Z1180⟩,⟨Z2243,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2243,Z2243⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u30 Z687 30),(R (R Z4827 u8 8) u72 72),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1382 91),Z5598,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2451,Z7232,Z2451,Z2451⟩,Z3265⟩,⟨⟨(R u65 Z862 65),Z5053,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u27 Z1570 27),Z5843,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2656,(R (R Z7527 u34 34) u98 98),Z2656,Z2656⟩,Z3413⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3759,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1042,Z5174,Z1042,Z1042⟩,⟨Z2028,(R (R Z6839 u34 34) u98 98),Z2028,Z2028⟩,⟨Z2886,(R Z7817 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z589,(R (R Z4765 u8 8) u72 72),Z589,Z589⟩,⟨Z1205,Z5404,Z1205,Z1205⟩,⟨Z2267,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2267,Z2267⟩,Z3095⟩,⟨⟨Z733,(R (R Z4852 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1422 91),Z5656,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2482 u104 104),Z7295,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3282⟩,⟨⟨Z918,Z5081,Z918,Z918⟩,⟨(R u30 Z1621 30),Z5870,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2677,(R Z7608 u104 104),Z2677,Z2677⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3550,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z964 91),Z5103,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6202 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2766,(R (R Z7736 u34 34) u98 98),Z2766,Z2766⟩⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,⟨(R u30 Z1104 30),Z5214,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2175,(R Z6899 u70 70),Z2175,Z2175⟩,(R u121 Z2932 121)⟩,⟨⟨Z616,(R (R Z4793 u8 8) u72 72),Z616,Z616⟩,⟨Z1245,Z5460,Z1245,Z1245⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z7027 u70 70),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,(R u30 Z3178 30)⟩,⟨⟨Z777,(R (R Z4877 u8 8) u72 72),Z777,Z777⟩,⟨(R Z1498 u94 94),Z5747,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2588 u98 98),(R Z7376 u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1003,Z5129,Z1003,Z1003⟩,⟨Z1835,(R (R Z6536 u34 34) u98 98),Z1835,Z1835⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z7755 u34 34) u98 98),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z501,Z3882,Z501,Z501⟩,⟨Z1148,Z5335,Z1148,Z1148⟩,⟨Z2226,(R Z6929 u70 70),Z2226,Z2226⟩,(R u57 Z2954 57)⟩,⟨⟨Z672,(R (R Z4810 u8 8) u72 72),Z672,Z672⟩,⟨Z1331,Z5501,Z1331,Z1331⟩,⟨Z2436,(R (R Z7136 u34 34) u98 98),Z2436,Z2436⟩,Z3234⟩,⟨⟨Z819,(R (R Z4897 u8 8) u72 72),Z819,Z819⟩,⟨(R u30 Z1517 30),Z5774,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2644,(R Z7463 u104 104),Z2644,Z2644⟩,Z3359⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3718,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1030,Z5158,Z1030,Z1030⟩,⟨(R u38 (R u37 Z1909 37) 38),(R Z6713 u70 70),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2865,(R Z7798 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4753 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1186,Z5385,Z1186,Z1186⟩,⟨Z2253,(R Z6966 u70 70),Z2253,Z2253⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u30 Z691 30),(R (R Z4836 u8 8) u72 72),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1389 91),Z5612,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2458,(R (R Z7251 u34 34) u98 98),Z2458,Z2458⟩,Z3269⟩,⟨⟨Z878,Z5064,Z878,Z878⟩,⟨(R u91 Z1584 91),Z5849,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2660,(R Z7570 u104 104),Z2660,Z2660⟩,Z3425⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3764,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5178,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u121 Z2106 121),(R (R Z6844 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2892,Z7826,Z2892,Z2892⟩⟩,⟨⟨Z596,(R (R Z4772 u8 8) u72 72),Z596,Z596⟩,⟨Z1212,Z5410,Z1212,Z1212⟩,⟨Z2271,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2271,Z2271⟩,Z3099⟩,⟨⟨Z739,(R (R Z4857 u8 8) u72 72),Z739,Z739⟩,⟨(R u91 Z1426 91),Z5679,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2490 57),Z7302,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3288⟩,⟨⟨Z924,Z5085,Z924,Z924⟩,⟨Z1640,Z6012,Z1640,Z1640⟩,⟨Z2683,Z7624,Z2683,Z2683⟩,Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27540 ok27540)
