import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s27034 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 878300893987373086) (lf 155655) (lf 155655)) (node (lf 7315234829) (lf 8486313016404165951532) (lf 7315234829) (lf 7315234829)) (node (lf 12618104422856248672278) (lf 1062927584633421838) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 991351)) (node (node (lf 7748434236364146507923) (lf 963877534184423468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 13154803780) (lf 134702591025317) (lf 134702591025317)) (node (lf 140202833862815) (lf 1062970465587003472) (lf 140202833862815) (lf 140202833862815)) (lf 140203773386943)) (node (node (lf 120957017735308) (lf 954870335869190202) (lf 120957017735308) (lf 120957017735308)) (node (lf 8389042221) (lf 87971265249306) (lf 8389042221) (lf 8389042221)) (lf 9003074085041039229124) (lf 3424553)) (node (node (lf 99517413499013) (lf 1026938372113596502) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477237857281687620) (lf 127558247841886) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 69826438291503) (lf 3211631))) (node (node (node (lf 1335443) (lf 1035935127282958366) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 9371846805035894243374) (lf 7449600047) (lf 7449600047)) (node (lf 16711868617) (lf 8781695095570539806740) (lf 16711868617) (lf 16711868617)) (lf 16712114409)) (node (node (lf 5838675991) (lf 878304193596047406) (lf 5838675991) (lf 5838675991)) (node (lf 2023609) (lf 1112485875721568288) (lf 2023609) (lf 2023609)) (lf 70925010313249) (lf 70926620958785)) (node (node (lf 7010483411371519295630) (lf 954868683447631936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 120957017227296) (lf 12953575599) (lf 12953575599)) (lf 131407143526599) (lf 3522869)) (node (node (lf 15503515811) (lf 1135030260728823904) (lf 15503515811) (lf 15503515811)) (node (lf 761937) (lf 7231862344203410636812) (lf 761937) (lf 761937)) (lf 15906709681) (lf 3506553))) (node (node (node (lf 10134610055) (lf 878307491728326696) (lf 10134610055) (lf 10134610055)) (node (lf 26941189365801) (lf 9150593972437638709312) (lf 26941189365801) (lf 26941189365801)) (node (lf 1117010369560772760) (lf 1044923081460154400) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16846250171)) (node (node (lf 1261025489527685140) (lf 1116999921649516590) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3825541145) (lf 108861046964236) (lf 3825541145) (lf 3825541145)) (lf 15772459235) (lf 17248821441)) (node (node (lf 6510092321) (lf 954873081494143048) (lf 6510092321) (lf 6510092321)) (node (lf 106115288670369) (lf 107763951239216) (lf 106115288670369) (lf 106115288670369)) (lf 66527500738601) (lf 3227975)) (node (node (lf 128105521225897) (lf 1144040758518464614) (lf 128105521225897) (lf 128105521225897)) (node (lf 1728595) (lf 999876089399083020) (lf 1728595) (lf 1728595)) (lf 2056437) (lf 783709907374686232))) (node (node (node (lf 7600842271574514024582) (lf 1135014319756378152) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879686313) (lf 9372063005305799114848) (lf 11879686313) (lf 11879686313)) (node (lf 14832853205) (lf 8560181059691454447664) (lf 14832853205) (lf 14832853205)) (lf 139104664527069)) (node (node (lf 14698143899) (lf 1008913530995081268) (lf 14698143899) (lf 14698143899)) (node (lf 483355) (lf 120955809267726) (lf 483355) (lf 483355)) (lf 107598678058756990325784612) (lf 3408153)) (node (node (lf 1351717) (lf 963886877818667092) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 13288210502) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040960235) (lf 3318163)) (node (node (lf 7315267629) (lf 7379535391378320605224) (lf 7315267629) (lf 7315267629)) (node (lf 14295916741) (lf 8707601871202370748430) (lf 14295916741) (lf 14295916741)) (lf 8389566549) (lf 1026927927625547800)))) (node (node (node (node (lf 1106053) (lf 878307491057238046) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 7379562415175108132908) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134471) (lf 8117306064141126238228) (lf 14430134471) (lf 14430134471)) (lf 2040055)) (node (node (lf 10182981059645083369476) (lf 1026927928967725100) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002839869819446395028) (lf 1466448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8265145767599913156766) (lf 9445881518900173848766)) (node (node (lf 18144022454287) (lf 1008913531397734458) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 108861986488346) (lf 1564735) (lf 1564735)) (lf 9003074083391570215076) (lf 3162411)) (node (node (lf 8412490009117514285188) (lf 1117010364661170262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 140753327095916) (lf 15638012101) (lf 15638012101)) (lf 16040911023) (lf 3309935))) (node (node (node (lf 1089541) (lf 1135014319085289502) (lf 1089541) (lf 1089541)) (node (lf 131403519221927) (lf 8265006135112823734324) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711950549) (lf 882790194729222170) (lf 16711950549) (lf 16711950549)) (lf 9445854497302812360888)) (node (node (lf 10671562903) (lf 900827139535339566) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 1112496871106445348) (lf 2023615) (lf 2023615)) (lf 12987084341976450596896) (lf 141304359002305)) (node (node (lf 8191210140627843072142) (lf 1008911878976176192) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 130852622024736) (lf 12819325087) (lf 12819325087)) (lf 9076870068535266394278) (lf 3473719)) (node (node (lf 57727112241189) (lf 1035953267949748324) (lf 57727112241189) (lf 57727112241189)) (node (lf 892997) (lf 7305703363693911605260) (lf 892997) (lf 892997)) (lf 1153052362330144944) (lf 3391869))) (node (node (node (lf 13356032135) (lf 954870334661230632) (lf 13356032135) (lf 13356032135)) (node (lf 4362477615) (lf 9371909869724328706120) (lf 4362477615) (lf 4362477615)) (node (lf 14832853203) (lf 8560081973902582349860) (lf 14832853203) (lf 14832853203)) (lf 70926889607261)) (node (node (lf 1261038684137005076) (lf 1144021519413788718) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 12416622761) (lf 127552744914956) (lf 12416622761) (lf 12416622761)) (lf 1876069) (lf 3318163)) (node (node (lf 106113677910169) (lf 1008916277022687304) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231119008) (lf 127555160834096) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 136904835916005) (lf 3391829)) (node (node (lf 1044936279962468516) (lf 1144050654123114616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14295916691) (lf 8707908114877520871436) (lf 14295916691) (lf 14295916691)) (lf 2056439) (lf 837753102903230488))) (node (node (node (lf 3288604687) (lf 878297596391964716) (lf 3288604687) (lf 3288604687)) (node (lf 1466419) (lf 16577036300) (lf 1466419) (lf 1466419)) (node (lf 16980386013) (lf 8560181070686570725444) (lf 16980386013) (lf 16980386013)) (lf 1153060609606910172)) (node (node (lf 10805797005) (lf 1035935128759353396) (lf 10805797005) (lf 10805797005)) (node (lf 1126004372998078618) (lf 130851414065166) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 130307497681093) (lf 3522841)) (node (node (lf 55528894341157) (lf 1026937272601968724) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229559387750471) (lf 130855172161606) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 16846282987) (lf 3514795)) (node (node (lf 368653) (lf 9150485872852442087464) (lf 368653) (lf 368653)) (node (lf 16443482325) (lf 8191147080333092323342) (lf 16443482325) (lf 16443482325)) (lf 7852433461) (lf 1116999920173121560)))) (node (node (node (node (lf 1597573) (lf 954870333990141982) (lf 1597573) (lf 1597573)) (node (lf 129754184654988) (lf 9371810775139363586092) (lf 129754184654988) (lf 129754184654988)) (node (lf 9076798001593970114710) (lf 7305793440084505690132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929)) (node (node (lf 12147957909) (lf 1116999921515298860) (lf 12147957909) (lf 12147957909)) (node (lf 516135) (lf 15839158380) (lf 516135) (lf 516135)) (lf 9371950412022486253726) (lf 70927023841377)) (node (node (lf 86441664369572614550765582) (lf 1116994971498381370) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523358271) (lf 127553684439066) (lf 8523358271) (lf 8523358271)) (lf 61029942616135) (lf 3309867)) (node (node (lf 1368103) (lf 1144031962425442390) (lf 1368103) (lf 1368103)) (node (lf 1695883) (lf 8190993956846249820172) (lf 1695883) (lf 1695883)) (lf 9372022478413690945710) (lf 3391859))) (node (node (node (lf 11074117765) (lf 878296496611885096) (lf 11074117765) (lf 11074117765)) (node (lf 131404458745999) (lf 9371846808334429126708) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711852185) (lf 7231862355198526914592) (lf 16711852185) (lf 16711852185)) (lf 8523833403)) (node (node (lf 14429642899) (lf 963877534318641198) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 108863664291910) (lf 1515577) (lf 1515577)) (lf 15101321377) (lf 17249067201)) (node (node (lf 35736342749209) (lf 1035933476740448320) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 108862657576996) (lf 17114325151) (lf 17114325151)) (lf 1908841) (lf 3244349)) (node (node (lf 89464347826477860678582308) (lf 1135032459752079460) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 892941) (lf 882782498147827724) (lf 892941) (lf 892941)) (lf 140753327947952) (lf 3441023))) (node (node (node (lf 11610988677) (lf 1008913530189774888) (lf 11610988677) (lf 11610988677)) (node (lf 4362477609) (lf 8486529204579442917448) (lf 4362477609) (lf 4362477609)) (node (lf 16846151899) (lf 8191237164420267802660) (lf 16846151899) (lf 16846151899)) (lf 8389501021)) (node (node (lf 828750302635278484) (lf 878307492533633076) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526425) (lf 81373390077966) (lf 12953526425) (lf 12953526425)) (lf 59930430971973) (lf 3514795)) (node (node (lf 15100813465) (lf 1035937874786959432) (lf 15100813465) (lf 15100813465)) (node (lf 1614019) (lf 108864805060676) (lf 1614019) (lf 1614019)) (lf 16712016101) (lf 3359063)) (node (node (lf 1342104577880981538) (lf 9150395792063801491480) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1744981) (lf 693632413309550606) (lf 1744981) (lf 1744981)) (lf 1859795) (lf 900803497686532120))) (node (node (node (lf 5436088333) (lf 878304193461829676) (lf 5436088333) (lf 5436088333)) (node (lf 1532083) (lf 12013748250) (lf 1532083) (lf 1532083)) (node (lf 69825498701911) (lf 1071964470836330564) (lf 69825498701911) (lf 69825498701911)) (lf 70927023726687)) (node (node (lf 14832328845) (lf 1135014320561684532) (lf 14832328845) (lf 14832328845)) (node (lf 4362559533) (lf 107762072190996) (lf 4362559533) (lf 4362559533)) (lf 130307766132933) (lf 3293467)) (node (node (lf 95119098552483) (lf 1117009265149542484) (lf 95119098552483) (lf 95119098552483)) (node (lf 7896134315035445444742) (lf 15570108496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1639378441399468076) (lf 3539301)) (node (node (lf 26941055082509) (lf 9150593959243499175976) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416725) (lf 882783597659455502) (lf 16443416725) (lf 16443416725)) (lf 16712114357) (lf 1144021517937393688)))) (node (node (node (node (lf 1597575) (lf 1008913529518686238) (lf 1597575) (lf 1597575)) (node (lf 3288719375) (lf 9371846803936382615596) (lf 3288719375) (lf 3288719375)) (node (lf 14430150809) (lf 8191345242015231868948) (lf 14430150809) (lf 14430150809)) (lf 13872528070710259515448)) (node (node (lf 117110136283269) (lf 1144021519279570988) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515699) (lf 720654009127665678) (lf 1515699) (lf 1515699)) (lf 70925010329681) (lf 70927023611969)) (node (node (lf 122606352326807) (lf 1144016569262653498) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228243487) (lf 96767761055776) (lf 4228243487) (lf 4228243487)) (lf 108203214755541699262988326) (lf 3375413)) (node (node (lf 11342766243) (lf 1035951068926492768) (lf 11342766243) (lf 11342766243)) (node (lf 1794187) (lf 7231844329804901122060) (lf 1794187) (lf 1794187)) (lf 17248936169) (lf 3408249))) (node (node (node (lf 13221798021) (lf 878300894658461736) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176731410574) (lf 9371846811632964010042) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16711753881) (lf 8560081971703559094304) (lf 16711753881) (lf 16711753881)) (lf 16980598971)) (node (node (lf 1253401) (lf 1026927929101942830) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 87970325725196) (lf 8120639541) (lf 8120639541)) (lf 1153045214564941984) (lf 17249050849)) (node (node (lf 53330676293663) (lf 1135012668542779456) (lf 53330676293663) (lf 53330676293663)) (node (lf 8657575969) (lf 127554355527716) (lf 8657575969) (lf 8657575969)) (lf 66527500755017) (lf 3375425)) (node (node (lf 10920940896786848227364) (lf 1117019160754192486) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 16040845519) (lf 8781532961585907662860) (lf 16040845519) (lf 16040845519)) (lf 811091) (lf 756688309610414104))) (node (node (node (lf 783713206178758790) (lf 1035935127954047016) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751783081) (lf 9371981927318366765128) (lf 106114751783081) (lf 106114751783081)) (node (lf 9224371956933029675162) (lf 7305793455477668479024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180253)) (node (node (lf 155035032076315) (lf 954870335466537012) (lf 155035032076315) (lf 155035032076315)) (node (lf 16711622809) (lf 96766553096206) (lf 16711622809) (lf 16711622809)) (lf 59930162274341) (lf 3195157)) (node (node (lf 303139) (lf 1135017066589290568) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 127556503011396) (lf 1613893) (lf 1613893)) (lf 16712016073) (lf 3490135)) (node (node (lf 1417261) (lf 9371846796239801221150) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879316) (lf 6493992582353198022670) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8121131109) (lf 963877532842246168))) (node (node (node (lf 1812111379) (lf 900827139401121836) (lf 1812111379) (lf 1812111379)) (node (lf 3825639445) (lf 16577200160) (lf 3825639445) (lf 3825639445)) (node (lf 1576312652513853470) (lf 8707908145663846449220) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 115457138711704186634616894)) (node (node (lf 14832279693) (lf 878307492936286266) (lf 14832279693) (lf 14832279693)) (node (lf 8389091373) (lf 122055723565076) (lf 8389091373) (lf 8389091373)) (lf 134706081079493) (lf 3178789)) (node (node (lf 95119098552453) (lf 1144030862913814612) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453701) (lf 122060555403356) (lf 44535120453701) (lf 44535120453701)) (lf 16980484269) (lf 3539303)) (node (node (lf 59926672416781) (lf 9150611973642008690728) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761367) (lf 8781532962685419290638) (lf 1761367) (lf 1761367)) (lf 16443547861) (lf 878296495940796446))))) (node (node (node (node (node (lf 286727) (lf 837756401438113822) (lf 286727) (lf 286727)) (node (lf 97318390243469) (lf 9297969755648862617644) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104419007622332438) (lf 8560289127390813863950) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1040503)) (node (node (lf 1220629) (lf 1008900883859898412) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 13288128563) (lf 828761849185206420) (lf 828761849185206420)) (lf 140202699612319) (lf 9445881521099734106334)) (node (node (lf 120956615032972) (lf 963872584167505978) (lf 120956615032972) (lf 120956615032972)) (node (lf 1423172670513905708) (lf 90170288537626) (lf 1423172670513905708) (lf 1423172670513905708)) (lf 9003074085041039229092) (lf 3457321)) (node (node (lf 125906229502117) (lf 1026938375871692886) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 130856782774366) (lf 13490512069) (lf 13490512069)) (lf 201219084509286) (lf 3244399))) (node (node (node (lf 1597587) (lf 1116979578335592478) (lf 1597587) (lf 1597587)) (node (lf 7449468943) (lf 7084387492795500675124) (lf 7449468943) (lf 7449468943)) (node (lf 14430052505) (lf 8191075029336124031002) (lf 14430052505) (lf 14430052505)) (lf 16712114361)) (node (node (lf 5838725143) (lf 864786795295408174) (lf 5838725143) (lf 5838725143)) (node (lf 1564851) (lf 135800424103968) (lf 1564851) (lf 1564851)) (lf 12987084341976450695248) (lf 141304359002361)) (node (node (lf 8191075032088930599054) (lf 954870336271843392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 122056528871456) (lf 12953575583) (lf 12953575583)) (lf 131407143526567) (lf 3359031)) (node (node (lf 15503581351) (lf 1135030264486920288) (lf 15503581351) (lf 15503581351)) (node (lf 893009) (lf 8560027917512914272268) (lf 893009) (lf 893009)) (lf 17248919729) (lf 3539321))) (node (node (node (lf 11208351879) (lf 900812293779554344) (lf 11208351879) (lf 11208351879)) (node (lf 3288719405) (lf 9298167925027583557696) (lf 3288719405) (lf 3288719405)) (node (lf 1117015867253129368) (lf 1062937480238071840) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16846119099)) (node (node (lf 10330428900450345598996) (lf 1135002772938129454) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639529) (lf 9395896332) (lf 8120639529) (lf 8120639529)) (lf 15504007331) (lf 9482770506747171569856)) (node (node (lf 10805829785) (lf 954873085252239432) (lf 10805829785) (lf 10805829785)) (node (lf 141300197695649) (lf 108863462883376) (lf 141300197695649) (lf 141300197695649)) (lf 57731139051561) (lf 3293511)) (node (node (lf 828759099802173604) (lf 1144040762276560998) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5839167571) (lf 1062926485121794060) (lf 5839167571) (lf 5839167571)) (lf 2007267) (lf 878297595049787416))) (node (node (node (lf 2214715405) (lf 1144006673658003496) (lf 2214715405) (lf 2214715405)) (node (lf 12953460909) (lf 9372081019704308629600) (lf 12953460909) (lf 12953460909)) (node (lf 16980353243) (lf 1044931877553176624) (lf 16980353243) (lf 16980353243)) (lf 9445872513900345131228)) (node (node (lf 120409073901723) (lf 1026919680415924276) (lf 120409073901723) (lf 120409073901723)) (node (lf 1007675) (lf 122055320911886) (lf 1007675) (lf 1007675)) (lf 107598678076771388835266596) (lf 3424537)) (node (node (lf 29140078370853) (lf 963886881576763476) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276495052932) (lf 122059079008326) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906726115) (lf 3342687)) (node (node (lf 368677) (lf 8264979106917989695528) (lf 368677) (lf 368677)) (node (lf 14295916693) (lf 7231916388498450808846) (lf 14295916693) (lf 14295916693)) (lf 8389566517) (lf 1035911486507892760)))) (node (node (node (node (lf 1138821) (lf 900806796221415454) (lf 1138821) (lf 1138821)) (node (lf 96768634421388) (lf 8486367059599694495788) (lf 96768634421388) (lf 96768634421388)) (node (lf 14967038151) (lf 8560027921910960783380) (lf 14967038151) (lf 14967038151)) (lf 2089207)) (node (node (lf 10182981059645284720644) (lf 1035922481624170540) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1098977826827436180) (lf 974928) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 9371954918371161194654) (lf 9408965512754617893054)) (node (node (lf 52229017165851) (lf 1026927929907249210) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 10335420442) (lf 4362592315) (lf 4362592315)) (lf 9003074085041038983332) (lf 3195179)) (node (node (lf 8412526037914533249156) (lf 1117010368419266646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556839325892) (lf 7231763265011608305676) (lf 127556839325892) (lf 127556839325892)) (lf 17114718415) (lf 3342703))) (node (node (node (lf 2483134469) (lf 1144001176099864606) (lf 2483134469) (lf 2483134469)) (node (lf 105015240155279) (lf 8486367063997741006900) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101239449) (lf 8560172040397571784730) (lf 15101239449) (lf 15101239449)) (lf 2056315)) (node (node (lf 10268893319) (lf 954858787842981934) (lf 10268893319) (lf 10268893319)) (node (lf 1368215) (lf 135801497845808) (lf 1368215) (lf 1368215)) (lf 12987084341976316379168) (lf 17249067257)) (node (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 140748226822176) (lf 17114325179) (lf 17114325179)) (lf 9076843046387410583718) (lf 3506487)) (node (node (lf 57727649128485) (lf 1035953271707844708) (lf 57727649128485) (lf 57727649128485)) (node (lf 565261) (lf 792710505600253964) (lf 565261) (lf 565261)) (lf 130857723297968) (lf 3416479))) (node (node (node (lf 1155211) (lf 963862688562855976) (lf 1155211) (lf 1155211)) (node (lf 35737416605737) (lf 9150593976835685220424) (lf 35737416605737) (lf 35737416605737)) (node (lf 16846135515) (lf 8707655926492527198244) (lf 16846135515) (lf 16846135515)) (lf 70926889492573)) (node (node (lf 10805780631) (lf 837768496066019380) (lf 10805780631) (lf 10805780631)) (node (lf 12416622745) (lf 129751768203276) (lf 12416622745) (lf 12416622745)) (lf 57731139264581) (lf 3416479)) (node (node (lf 123705863954585) (lf 1008916280780783688) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231053472) (lf 129754184122416) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 16712016103) (lf 3473749)) (node (node (lf 1044936280432255142) (lf 1144050657881211000) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14430134419) (lf 8781695091172493295628) (lf 14430134419) (lf 14430134419)) (lf 2056419) (lf 878304192119652376))) (node (node (node (lf 5436088335) (lf 810742500255236140) (lf 5436088335) (lf 5436088335)) (node (lf 434227) (lf 9529876494) (lf 434227) (lf 434227)) (node (lf 16980353237) (lf 990899676335702084) (lf 16980353237) (lf 16980353237)) (lf 1139548161054703836)) (node (node (lf 14832378011) (lf 1116991672963498036) (lf 14832378011) (lf 14832378011)) (node (lf 137451504287898) (lf 84672327663636) (lf 137451504287898) (lf 137451504287898)) (lf 130307497681061) (lf 3162395)) (node (node (lf 88253503491431971867082756) (lf 1026937276360065108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1468229558448218118) (lf 140750776959046) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 1126030764565946594) (lf 3375461)) (node (node (lf 892973) (lf 9371846801737359360040) (lf 892973) (lf 892973)) (node (lf 14832803989) (lf 8560081961807954444302) (lf 14832803989) (lf 14832803989)) (lf 16980582645) (lf 1134990678310223896)))) (node (node (node (node (lf 1138823) (lf 963857191004717086) (lf 1138823) (lf 1138823)) (node (lf 129753983254668) (lf 8412616112101741101100) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101255893) (lf 8117450179329202356244) (lf 15101255893) (lf 15101255893)) (lf 70926621024313)) (node (node (lf 14295441557) (lf 1135001673426501676) (lf 14295441557) (lf 14295441557)) (node (lf 516119) (lf 1112477078286237708) (lf 516119) (lf 516119)) (lf 1843297) (lf 70927023841345)) (node (node (lf 88521357615247) (lf 1116999922454822970) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341807) (lf 129752707727386) (lf 4228341807) (lf 4228341807)) (lf 61029808365639) (lf 3326251)) (node (node (lf 3154452519) (lf 1144031966183538774) (lf 3154452519) (lf 3154452519)) (node (lf 1794243) (lf 8707502790911056789516) (lf 1794243) (lf 1794243)) (lf 16040960233) (lf 3539315))) (node (node (node (lf 13221601413) (lf 783718703467708456) (lf 13221601413) (lf 13221601413)) (node (lf 855780697969049742) (lf 9298167918430513791028) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711950537) (lf 7231916398394055458848) (lf 16711950537) (lf 16711950537)) (lf 17114833147)) (node (node (lf 10671546503) (lf 1008901983371526190) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 78074720927756) (lf 4362543157) (lf 4362543157)) (lf 17248821469) (lf 141304358772929)) (node (node (lf 53328528793625) (lf 1035935129564659776) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 11006509092) (lf 1581121) (lf 1581121)) (lf 66527500755045) (lf 3277117)) (node (node (lf 10920940892388331929636) (lf 1135032463510175844) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14966972615) (lf 8117450174931155845132) (lf 14966972615) (lf 14966972615)) (lf 958563) (lf 3506559))) (node (node (node (lf 94567463469188) (lf 1026913083346157608) (lf 94567463469188) (lf 94567463469188)) (node (lf 11215908654132681343016) (lf 9150611991234194735176) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070875) (lf 8560172045895129923620) (lf 14967070875) (lf 14967070875)) (lf 114852675792889672658419804)) (node (node (lf 1269787) (lf 900818890849321012) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 84671925010446) (lf 16711688377) (lf 16711688377)) (lf 59930430971941) (lf 3547567)) (node (node (lf 15101075617) (lf 1035937878545055816) (lf 15101075617) (lf 15101075617)) (node (lf 1630403) (lf 13153992772) (lf 1630403) (lf 1630403)) (lf 15638241481) (lf 3408215)) (node (node (lf 163830319906850) (lf 9371846792941266337816) (lf 163830319906850) (lf 163830319906850)) (node (lf 51132995510293) (lf 720654011073822734) (lf 51132995510293) (lf 51132995510293)) (lf 9224480056518695862450) (lf 900827138058944536))) (node (node (node (lf 5436219405) (lf 864785695783780396) (lf 5436219405) (lf 5436219405)) (node (lf 1466531) (lf 10737836064) (lf 1466531) (lf 1466531)) (node (lf 53332690001951) (lf 1153029265336959044) (lf 53332690001951) (lf 53332690001951)) (lf 70927023726655)) (node (node (lf 10805747853) (lf 1144013270727770164) (lf 10805747853) (lf 10805747853)) (node (lf 8389140539) (lf 108861583835156) (lf 8389140539) (lf 8389140539)) (lf 130307766132901) (lf 3326235)) (node (node (lf 125905424130211) (lf 1117009268907638868) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486430125394151096454) (lf 15838576720) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980484331) (lf 3359079)) (node (node (lf 59926672416805) (lf 9298167911833444024360) (lf 59926672416805) (lf 59926672416805)) (node (lf 134705007206597) (lf 8117450176030667472910) (lf 134705007206597) (lf 134705007206597)) (lf 16980549861) (lf 756691608145297438)))) (node (node (node (node (lf 1204363) (lf 1026907585788018718) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 9298276000423524368428) (lf 7449485359) (lf 7449485359)) (node (lf 15101255881) (lf 8560280123490093989908) (lf 15101255881) (lf 15101255881)) (lf 13872496543863466164280)) (node (node (lf 7822230218758660702340) (lf 810743599766863918) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564857) (lf 792711603165724686) (lf 1564857) (lf 1564857)) (lf 53332689952801) (lf 70926889590881)) (node (node (lf 105014166282383) (lf 1144021520219095098) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341871) (lf 107762877497376) (lf 8523341871) (lf 8523341871)) (lf 108203214782563847118569510) (lf 3391797)) (node (node (lf 11745435815) (lf 1035951072684589152) (lf 11745435815) (lf 11745435815)) (node (lf 1925259) (lf 7305631306099873546252) (lf 1925259) (lf 1925259)) (lf 16040927409) (lf 3424633))) (node (node (node (lf 1105927) (lf 837761898996252712) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 9298167921729048674362) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1117015867253227720) (lf 8707655924293503942688) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 17114816747)) (node (node (lf 18143619768341) (lf 1035923581135798318) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543145) (lf 90169349013516) (lf 4362543145) (lf 4362543145)) (lf 1859683) (lf 17249050817)) (node (node (lf 4362346521) (lf 1135014321366990912) (lf 4362346521) (lf 4362346521)) (node (lf 96718788228421268019740704) (lf 129753378816036) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 66527500754985) (lf 3440961)) (node (node (lf 128104447402149) (lf 1117019164512288870) (lf 128104447402149) (lf 128104447402149)) (node (lf 14966972559) (lf 891789697402585100) (lf 14966972559) (lf 14966972559)) (lf 811059) (lf 878294296514854936))) (node (node (node (lf 927828394254614662) (lf 1116985075893731368) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879702697) (lf 9372062992111659581512) (lf 11879702697) (lf 11879702697)) (node (lf 1810525) (lf 882802289357127728) (lf 1810525) (lf 1810525)) (lf 141304224719085)) (node (node (lf 155035032051730) (lf 963869285632622644) (lf 155035032051730) (lf 155035032051730)) (node (lf 9150449853405299277976) (lf 107761669537806) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 107598678076773038304280644) (lf 3227925)) (node (node (lf 11208532131) (lf 1135017070347386952) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 129755526299716) (lf 55531042054213) (lf 55531042054213)) (lf 16712016041) (lf 3539287)) (node (node (lf 3288703013) (lf 6862963506918730334248) (lf 3288703013) (lf 3288703013)) (node (lf 12544308434414017740820) (lf 7231862345302922264590) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8121131093) (lf 1008889888743620632))) (node (node (node (lf 5570207763) (lf 954857688331354156) (lf 5570207763) (lf 5570207763)) (node (lf 3557072917) (lf 12013830180) (lf 3557072917) (lf 3557072917)) (node (lf 1576329145255452702) (lf 1044943972181082182) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 115457138711701987074490430)) (node (node (lf 87971266199692) (lf 900822189384204346) (lf 87971266199692) (lf 87971266199692)) (node (lf 4362510381) (lf 127553281785876) (lf 4362510381) (lf 4362510381)) (lf 134706081079461) (lf 3195173)) (node (node (lf 125905692598437) (lf 1144030866671910996) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 127558113624156) (lf 57729259987013) (lf 57729259987013)) (lf 139104127590573) (lf 3260781)) (node (node (lf 3020201997) (lf 9150620980841263448104) (lf 3020201997) (lf 3020201997)) (node (lf 52232641470535) (lf 891790796914212878) (lf 52232641470535) (lf 52232641470535)) (lf 16443547829) (lf 783713205909569566))))) (node (node (node (node (node (lf 286739) (lf 878304192522305566) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 7084387488397454164012) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104422856248573974) (lf 8707908115977032499214) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 974951)) (node (node (lf 46732801155093) (lf 1008913530458210348) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 16577511494) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 140202699579551) (lf 9445881521099734106302)) (node (node (lf 120957017686156) (lf 963877535123947578) (lf 120957017686156) (lf 120957017686156)) (node (lf 1423205656265441324) (lf 96767358402586) (lf 1423205656265441324) (lf 1423205656265441324)) (lf 8707908163813707907236) (lf 3506473)) (node (node (lf 6641602578041397330052) (lf 1035945571368353878) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147973) (lf 140752387571806) (lf 128106595147973) (lf 128106595147973)) (lf 201218077802542) (lf 3260783))) (node (node (node (lf 1597603) (lf 1116999920575774750) (lf 1597603) (lf 1597603)) (node (lf 91277957943850287122137102) (lf 8264979113515059462196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711868569) (lf 7231862351899992031258) (lf 16711868569) (lf 16711868569)) (lf 17249018089)) (node (node (lf 84023517438318590189256710) (lf 878307492130979886) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564839) (lf 1112511164489383968) (lf 1564839) (lf 1564839)) (lf 12986944728738600452128) (lf 17249067261)) (node (node (lf 8191210140627843104918) (lf 963875882702389312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 127554087092256) (lf 17114341567) (lf 17114341567)) (lf 131407143297191) (lf 3408183)) (node (node (lf 8486285992611741450374) (lf 1144037459983581280) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 663565) (lf 8707601870102859120652) (lf 663565) (lf 663565)) (lf 17248886961) (lf 3187075))) (node (node (node (lf 13355835527) (lf 900827139132686376) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622121) (lf 9371954901322555981888) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867118911640) (lf 7231916400593078714404) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9372081034554964132026)) (node (node (lf 1261038683667218452) (lf 1135014320159031342) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8120639513) (lf 120955675049996) (lf 8120639513) (lf 8120639513)) (lf 15772442787) (lf 3227907)) (node (node (lf 12953329823) (lf 963880280748900424) (lf 12953329823) (lf 12953329823)) (node (lf 869299194036617376) (lf 11811815472) (lf 869299194036617376) (lf 869299194036617376)) (lf 66527500509225) (lf 3457353)) (node (node (lf 8560118009301034123428) (lf 1135043454868357240) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14430150867) (lf 1152998479011381260) (lf 14430150867) (lf 14430150867)) (lf 2007251) (lf 810731505138958360))) (node (node (node (lf 3288457229) (lf 1144021519011135528) (lf 3288457229) (lf 3288457229)) (node (lf 12953460905) (lf 9150621013826612281444) (lf 12953460905) (lf 12953460905)) (node (lf 139103322218709) (lf 1062946276331094064) (lf 139103322218709) (lf 139103322218709)) (lf 1153060609606975724)) (node (node (lf 8043618172539877081226) (lf 1026927929504596020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454618) (lf 127552879132686) (lf 104466155454618) (lf 104466155454618)) (lf 107598678076773038304034852) (lf 3473689)) (node (node (lf 55528357437477) (lf 1008922874092453972) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 127556637229126) (lf 1630279) (lf 1630279)) (lf 16846266603) (lf 3440993)) (node (node (lf 3020201997) (lf 8412616109902717845544) (lf 3020201997) (lf 3020201997)) (node (lf 121510330785989) (lf 7305703364793423233038) (lf 121510330785989) (lf 121510330785989)) (lf 7852564565) (lf 1035935126880305176)))) (node (node (node (node (lf 1204357) (lf 900827138461597726) (lf 1204357) (lf 1204357)) (node (lf 129754184655012) (lf 9150449846254446313516) (lf 129754184655012) (lf 129754184655012)) (node (lf 14967038103) (lf 7231916391796985692180) (lf 14967038103) (lf 14967038103)) (lf 2023655)) (node (node (lf 14295408787) (lf 1035935128222482476) (lf 14295408787) (lf 14295408787)) (node (lf 466983) (lf 2023504) (lf 466983) (lf 466983)) (lf 9371954918371161129118) (lf 2105473)) (node (node (lf 52228882915343) (lf 1035930178205564986) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 120956614574106) (lf 4362592303) (lf 4362592303)) (lf 1892455) (lf 3244331)) (node (node (lf 8412526040113556504708) (lf 1135024763170685014) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695939) (lf 7305550241306580729868) (lf 1695939) (lf 1695939)) (lf 17114718383) (lf 3482023))) (node (node (node (lf 2483200005) (lf 1144021518340046878) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221903) (lf 9298023803242437673012) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711852233) (lf 9445777885523826507802) (lf 16711852233) (lf 16711852233)) (lf 8523849851)) (node (node (lf 14429659287) (lf 954870335063883822) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 1112497972765573188) (lf 2023591) (lf 2023591)) (lf 15101321437) (lf 141304358969537)) (node (node (lf 1318945) (lf 1026926277485690944) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 96768029491236) (lf 12819226783) (lf 12819226783)) (lf 9076870068535266164902) (lf 3522871)) (node (node (lf 57728185999397) (lf 1117018061242564708) (lf 57728185999397) (lf 57728185999397)) (node (lf 893021) (lf 8707655913298387664908) (lf 893021) (lf 893021)) (lf 140753462198448) (lf 3359103))) (node (node (node (lf 1171595) (lf 963877533915988008) (lf 1171595) (lf 1171595)) (node (lf 3288703017) (lf 9298167929425630068808) (lf 3288703017) (lf 3288703017)) (node (lf 14832853147) (lf 882795692287361060) (lf 14832853147) (lf 14832853147)) (lf 8658067565)) (node (node (lf 10805780629) (lf 878304193998700596) (lf 10805780629) (lf 10805780629)) (node (lf 16711622837) (lf 130851279847436) (lf 16711622837) (lf 16711622837)) (lf 57731139264549) (lf 3449251)) (node (node (lf 123708011454623) (lf 1026930675532202056) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933327044768) (lf 130853695766576) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15638257865) (lf 3490133)) (node (node (lf 1044936280432255140) (lf 1144052853146370172) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14698569875) (lf 666610815545278478) (lf 14698569875) (lf 14698569875)) (lf 2056403) (lf 864774700667502616))) (node (node (node (lf 5436219407) (lf 878300894926897196) (lf 5436219407) (lf 5436219407)) (node (lf 483379) (lf 9530433550) (lf 483379) (lf 483379)) (node (lf 1135030266232520916) (lf 999906875724660804) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1153060609204256988)) (node (node (lf 10403094669) (lf 1116999922052169780) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998078618) (lf 90169885884436) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 125909316706469) (lf 3244315)) (node (node (lf 88255274414894044026257412) (lf 1035944471856726100) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 14764703824) (lf 127008023060679) (lf 127008023060679)) (lf 1941613) (lf 3391845)) (node (node (lf 7315234829) (lf 8412724196293774934056) (lf 7315234829) (lf 7315234829)) (node (lf 16443416773) (lf 8707655914397899292686) (lf 16443416773) (lf 16443416773)) (lf 16712114405) (lf 1135014318682636312)))) (node (node (node (node (lf 1204359) (lf 963877533244899358) (lf 1204359) (lf 1204359)) (node (lf 1062946280693858444) (lf 8486403088396713525292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150857) (lf 8560172037099036901396) (lf 14430150857) (lf 14430150857)) (lf 13872528070710259515496)) (node (node (lf 117110136316053) (lf 1135014320024813612) (lf 117110136316053) (lf 117110136316053)) (node (lf 319511) (lf 1112485874379390988) (lf 319511) (lf 319511)) (lf 53332690051153) (lf 70927023808609)) (node (node (lf 122606352326811) (lf 1135009370007896122) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 130852219371546) (lf 4228341791) (lf 4228341791)) (lf 108203214782563847118798918) (lf 3440943)) (node (node (lf 6912548903) (lf 1026943869671735392) (lf 6912548903) (lf 6912548903)) (node (lf 1925315) (lf 6051252709085342334988) (lf 1925315) (lf 1925315)) (lf 17248936173) (lf 3252619))) (node (node (node (lf 11074183301) (lf 878297596123529256) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176731410598) (lf 8265006138411358617658) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 15101141145) (lf 792721500716531744) (lf 15101141145) (lf 15101141145)) (lf 16980599019)) (node (node (lf 14429708439) (lf 1008913530592428078) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 81373255860236) (lf 3825639465) (lf 3825639465)) (lf 15101304993) (lf 17249050873)) (node (node (lf 4362346527) (lf 1116998270033264704) (lf 4362346527) (lf 4362346527)) (node (lf 4362477601) (lf 120957285662756) (lf 4362477601) (lf 4362477601)) (lf 57731273498697) (lf 3309885)) (node (node (lf 10920940896786378440740) (lf 1144039659006836836) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16040714439) (lf 8560172032700990390284) (lf 16040714439) (lf 16040714439)) (lf 958547) (lf 711652313336627224))) (node (node (node (lf 1171471) (lf 1026927928699289640) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 9371972920119112007752) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569883) (lf 8781532974780047196196) (lf 14698569883) (lf 14698569883)) (lf 141304224768237)) (node (node (lf 1270046982769172498) (lf 900827139937992756) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 12416524441) (lf 87970459942926) (lf 12416524441) (lf 12416524441)) (lf 64328477483045) (lf 3383707)) (node (node (lf 123708011454617) (lf 1117002668079775816) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 120959433146436) (lf 1728707) (lf 1728707)) (lf 15638241449) (lf 3424599)) (node (node (lf 163831125229612) (lf 6862945487022662680606) (lf 163831125229612) (lf 163831125229612)) (node (lf 12544308438262509879364) (lf 8191075022739054264334) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2007157) (lf 954870333587488792))) (node (node (node (lf 5436219425) (lf 878307491996762156) (lf 5436219425) (lf 5436219425)) (node (lf 1466515) (lf 12013797408) (lf 1466515) (lf 1466515)) (node (lf 69825498701855) (lf 8560280149878373056580) (lf 69825498701855) (lf 69825498701855)) (lf 70927023595583)) (node (node (lf 14832378005) (lf 1144021519816441908) (lf 14832378005) (lf 14832378005)) (node (lf 3959857197) (lf 9932767252) (lf 3959857197) (lf 3959857197)) (lf 134705812644005) (lf 3359007)) (node (node (lf 99517413499043) (lf 1135023663659057236) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489704943750) (lf 15972810832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980484325) (lf 3408231)) (node (node (lf 3288702989) (lf 9371954888128416448552) (lf 3288702989) (lf 3288702989)) (node (lf 121510330671253) (lf 8560172033800502018062) (lf 121510330671253) (lf 121510330671253)) (lf 16980549845) (lf 878294296917508126)))) (node (node (node (node (lf 1335435) (lf 1026927928028200990) (lf 1335435) (lf 1335435)) (node (lf 61026184060967) (lf 9372062976718496792620) (lf 61026184060967) (lf 61026184060967)) (node (lf 16711950551) (lf 8560289130689348747284) (lf 16711950551) (lf 16711950551)) (lf 13872528070710259417144)) (node (node (lf 1237015) (lf 878300895061114926) (lf 1237015) (lf 1237015)) (node (lf 1515687) (lf 1112511164086730778) (lf 1515687) (lf 1515687)) (lf 70925010329633) (lf 70926889590849)) (node (node (lf 122606352326799) (lf 900825487919087680) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341855) (lf 108862389141536) (lf 8523341855) (lf 8523341855)) (lf 131407277777095) (lf 3473717)) (node (node (lf 11342766215) (lf 1117015862219309152) (lf 11342766215) (lf 11342766215)) (node (lf 1053962173398139018) (lf 720652911562194956) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 17248936113) (lf 3449251))) (node (node (node (lf 4764852231) (lf 878304193193394216) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664227982) (lf 9298059838636526469184) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1008923978503880856) (lf 7305793446681575456800) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114816731)) (node (node (lf 31338296188949) (lf 1035935128356700206) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362543129) (lf 96766418878476) (lf 4362543129) (lf 4362543129)) (lf 6913040483) (lf 17249018081)) (node (node (lf 6509830169) (lf 1144019867797536832) (lf 6509830169) (lf 6509830169)) (node (lf 106115691323553) (lf 130852890460196) (lf 106115691323553) (lf 106115691323553)) (lf 57731273269289) (lf 3522881)) (node (node (lf 128104984289445) (lf 1135033559263707238) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040714383) (lf 9445624755439914237964) (lf 16040714383) (lf 16040714383)) (lf 111830139851395718072385586) (lf 774702708119928856))) (node (node (node (lf 927837190347636870) (lf 1116999921246863400) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12953460911) (lf 9372081006510169096264) (lf 12953460911) (lf 12953460911)) (node (lf 68725987057749) (lf 8781532981377116962864) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719069)) (node (node (lf 10671579283) (lf 963877534721294388) (lf 10671579283) (lf 10671579283)) (node (lf 1531963) (lf 108861181181966) (lf 1531963) (lf 1531963)) (lf 107598678076773038304280612) (lf 3227927)) (node (node (lf 15235063971) (lf 1144024265844047944) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276696404162) (lf 130855037943876) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15638012073) (lf 3277151)) (node (node (lf 401453) (lf 7379472340983537303592) (lf 401453) (lf 401453)) (node (lf 12544308438262509764628) (lf 738668409583337486) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8121131061) (lf 1008913529116033048))) (node (node (node (lf 10403094675) (lf 954870334929666092) (lf 10403094675) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 12013928496) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 140202833862871) (lf 1062958370958999622) (lf 140202833862871) (lf 140202833862871)) (lf 141304358887647)) (node (node (lf 990879889287708812) (lf 900827140340645946) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8389140533) (lf 129752305074196) (lf 8389140533) (lf 8389140533)) (lf 130307497435301) (lf 3227941)) (node (node (lf 125906229469349) (lf 1008923973604081750) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874311) (lf 129757136912476) (lf 57729796874311) (lf 57729796874311)) (lf 1135037413930598572) (lf 3309933)) (node (node (lf 7315234853) (lf 6862999537914772619308) (lf 7315234853) (lf 7315234853)) (node (lf 52232641372183) (lf 9445624756539425865742) (lf 52232641372183) (lf 52232641372183)) (lf 16443416757) (lf 878297595452440606))))) (node (node (node (node (node (lf 1161947396767268868) (lf 864777999202385950) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 130304007577741) (lf 9297996777246626889772) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967038163) (lf 7231862348601457147924) (lf 14967038163) (lf 14967038163)) (lf 974935)) (node (node (lf 10182836929063844724740) (lf 1026915282369413164) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319124) (lf 655411) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 9371954918371161194702) (lf 9445881521099733975230)) (node (node (lf 1302559) (lf 1008908580441292858) (lf 1302559) (lf 1302559)) (node (lf 1423205656265392172) (lf 107762474844186) (lf 1423205656265392172) (lf 1423205656265392172)) (lf 9003056068993060733092) (lf 3522857)) (node (node (lf 8412526040113757855906) (lf 1035945575126450262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638012103) (lf 130857722298476) (lf 15638012103) (lf 15638012103)) (lf 17114718439) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 1134993976845107230) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 9297996781644673400884) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101239497) (lf 792718202181648410) (lf 15101239497) (lf 15101239497)) (lf 16712016057)) (node (node (lf 10268893331) (lf 900815592314437678) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 1071944679626792992) (lf 1564823) (lf 1564823)) (lf 12987084341976450695200) (lf 141304359002337)) (node (node (lf 8191210140627843104910) (lf 963877535526600768) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 129753110380576) (lf 12819325103) (lf 12819325103)) (lf 9076870068535266394310) (lf 3424567)) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 761925) (lf 7231916387398939181068) (lf 761925) (lf 761925)) (lf 140753462198504) (lf 3219847))) (node (node (node (lf 13355901063) (lf 954855489308098600) (lf 13355901063) (lf 13355901063)) (node (lf 3288719401) (lf 9371900862525073948744) (lf 3288719401) (lf 3288719401)) (node (lf 14967087323) (lf 792723699739787300) (lf 14967087323) (lf 14967087323)) (lf 2072701)) (node (node (lf 1261038684137005078) (lf 1144009972192886830) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953526453) (lf 122055186694156) (lf 12953526453) (lf 12953526453)) (lf 8634112179769926238370) (lf 3260675)) (node (node (lf 15100813471) (lf 963880284506996808) (lf 15100813471) (lf 15100813471)) (node (lf 1153027620231119024) (lf 120958090969136) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15638257893) (lf 3375445)) (node (node (lf 1044931881915957412) (lf 1135043458626453624) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14698586323) (lf 8560280119092047478796) (lf 14698586323) (lf 14698586323)) (lf 2007219) (lf 878300893584719896))) (node (node (node (lf 5435940877) (lf 783720902490964012) (lf 5435940877) (lf 5435940877)) (node (lf 864788446912544936) (lf 12013633548) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101305045) (lf 891820483728162884) (lf 15101305045) (lf 15101305045)) (lf 1153060609606975708)) (node (node (lf 10805797013) (lf 1035926879670681652) (lf 10805797013) (lf 10805797013)) (node (lf 137451705688242) (lf 129751902421006) (lf 137451705688242) (lf 137451705688242)) (lf 130307766132963) (lf 3490073)) (node (node (lf 55528894308389) (lf 1008922877850550356) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 129755660517446) (lf 56630687899719) (lf 56630687899719)) (lf 16040943843) (lf 3490145)) (node (node (lf 7315234853) (lf 8486403086197690269736) (lf 7315234853) (lf 7315234853)) (node (lf 14832804037) (lf 792711605111881742) (lf 14832804037) (lf 14832804037)) (lf 7852564533) (lf 1116976279800709144)))) (node (node (node (node (lf 1335429) (lf 954849991749959710) (lf 1335429) (lf 1335429)) (node (lf 1062946280693858444) (lf 9298023798844391161900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430036119) (lf 792714903646765076) (lf 14430036119) (lf 14430036119)) (lf 2023639)) (node (node (lf 117110136283283) (lf 1116987274916986924) (lf 117110136283283) (lf 117110136283283)) (node (lf 466967) (lf 15570722920) (lf 466967) (lf 466967)) (lf 9371954918370892693662) (lf 70927023841401)) (node (node (lf 86440483642843358226989070) (lf 1035935129162006586) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362592287) (lf 122056126218266) (lf 4362592287) (lf 4362592287)) (lf 57731273482311) (lf 3260715)) (node (node (lf 8412526040113757855876) (lf 1135024766928781398) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1794255) (lf 8117206980551277395980) (lf 1794255) (lf 1794255)) (lf 140203773452463) (lf 3359091))) (node (node (node (lf 10000375941) (lf 774711504212951080) (lf 10000375941) (lf 10000375941)) (node (lf 131403384938639) (lf 8486403092794760036404) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295834777) (lf 6493992592248802672672) (lf 14295834777) (lf 14295834777)) (lf 8389615675)) (node (node (lf 10671546515) (lf 963865987097739310) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 107757508788275) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 17248821471) (lf 17249067233)) (node (node (lf 2214846489) (lf 1026927930309902400) (lf 2214846489) (lf 2214846489)) (node (lf 17114325167) (lf 107763145932836) (lf 17114325167) (lf 17114325167)) (lf 9076870067985174806694) (lf 3178813)) (node (node (lf 10920724719606218145828) (lf 1117018065000661092) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 761869) (lf 7305793435686459179020) (lf 761869) (lf 761869)) (lf 140753462165680) (lf 3383707))) (node (node (node (lf 1269899) (lf 1008898684836642856) (lf 1269899) (lf 1269899)) (node (lf 4362477613) (lf 9371954905720602493000) (lf 4362477613) (lf 4362477613)) (node (lf 14967070931) (lf 8117450188125295378468) (lf 14967070931) (lf 14967070931)) (lf 8658067549)) (node (node (lf 12416458905) (lf 864790093830291508) (lf 12416458905) (lf 12416458905)) (node (lf 12953526441) (lf 140746884644876) (lf 12953526441) (lf 12953526441)) (lf 55531981545509) (lf 3482023)) (node (node (lf 12953329817) (lf 1026930679290298440) (lf 12953329817) (lf 12953329817)) (node (lf 1153027619828400288) (lf 140749300564016) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15638257833) (lf 3539285)) (node (node (lf 3959808045) (lf 1144052856904466556) (lf 3959808045) (lf 3959808045)) (node (lf 8043744303020015894674) (lf 6493947546356924235790) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056371) (lf 878307490654584856))) (node (node (node (lf 3288604685) (lf 837764098019508268) (lf 3288604685) (lf 3288604685)) (node (lf 1482931) (lf 12013699092) (lf 1482931) (lf 1482931)) (node (lf 1826911) (lf 1044942872669454404) (lf 1826911) (lf 1826911)) (lf 2089087)) (node (node (lf 14832328853) (lf 1135006071473012788) (lf 14832328853) (lf 14832328853)) (node (lf 4362559541) (lf 96766955749396) (lf 4362559541) (lf 4362559541)) (lf 134706081112293) (lf 3277083)) (node (node (lf 88255274414894044227608580) (lf 1035944475614822484) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489772093634) (lf 14898937936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 68726792429613) (lf 3457381)) (node (node (lf 3288703013) (lf 8486511172588747358248) (lf 3288703013) (lf 3288703013)) (node (lf 14295802005) (lf 7305793436785970806798) (lf 14295802005) (lf 14295802005)) (lf 16712114389) (lf 1143997877564981272)))) (node (node (node (node (lf 1335431) (lf 1008893187278503966) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 9150485875051465343020) (lf 1433647) (lf 1433647)) (node (lf 16711868629) (lf 8707745989688981749780) (lf 16711868629) (lf 16711868629)) (lf 113643749955258445950943288)) (node (node (lf 14295670933) (lf 1144008872681259052) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123072213014) (lf 135799081926668) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010329693) (lf 70927023808577)) (node (node (lf 88521357582479) (lf 1135014320964337722) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 90170691190816) (lf 8523341883) (lf 8523341883)) (lf 108203214782563847118798886) (lf 3211569)) (node (node (lf 6912598055) (lf 1026943873429831776) (lf 6912598055) (lf 6912598055)) (node (lf 1925339) (lf 6493974566855176880140) (lf 1925339) (lf 1925339)) (lf 16040960177) (lf 3375481))) (node (node (node (lf 13221666949) (lf 810740301231980584) (lf 13221666949) (lf 13221666949)) (node (lf 1071953480082833550) (lf 9298023806540972556346) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711950489) (lf 8117360113933724549152) (lf 16711950489) (lf 16711950489)) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 1026916381881040942) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 84671790792716) (lf 3825639449) (lf 3825639449)) (lf 17248821409) (lf 141304224751809)) (node (node (lf 6509830175) (lf 1116999922857476160) (lf 6509830175) (lf 6509830175)) (node (lf 8657575985) (lf 122056797306916) (lf 8657575985) (lf 8657575985)) (lf 57731273498665) (lf 3350935)) (node (node (lf 10920940896786848227366) (lf 1144039662764933220) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 13893165199) (lf 8707745985290935238668) (lf 13893165199) (lf 13893165199)) (lf 958515) (lf 878288798956634136))) (node (node (node (lf 3154370575) (lf 1035920282600914984) (lf 3154370575) (lf 3154370575)) (node (lf 11879702701) (lf 9150620998433449492552) (lf 11879702701) (lf 11879702701)) (node (lf 16846119067) (lf 8560280132286187012132) (lf 16846119067) (lf 16846119067)) (lf 141304224768221)) (node (node (lf 155033153003538) (lf 954862086377865268) (lf 155033153003538) (lf 155033153003538)) (node (lf 16711622825) (lf 90169483231246) (lf 16711622825) (lf 16711622825)) (lf 57731139018789) (lf 3178773)) (node (node (lf 1008911880453079192) (lf 1117002671837872200) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1859779) (lf 122058944790596) (lf 1859779) (lf 1859779)) (lf 136904835899561) (lf 3473751)) (node (node (lf 163831125213218) (lf 8486276979910565527582) (lf 163831125213218) (lf 163831125213218)) (node (lf 12544200348022960848916) (lf 8560009904213916385294) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8389599349) (lf 963853892469833752))) (node (node (node (lf 1543675923) (lf 900814492802809900) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 10738393120) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 8560289157077627813956) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711704186634747966)) (node (node (lf 14832377997) (lf 864793392365174842) (lf 14832377997) (lf 14832377997)) (node (lf 8389091381) (lf 120956211920916) (lf 8389091381) (lf 8389091381)) (lf 128108474179749) (lf 3440927)) (node (node (lf 99517413531813) (lf 1135023667417153620) (lf 99517413531813) (lf 99517413531813)) (node (lf 1646665) (lf 17180917840) (lf 1646665) (lf 1646665)) (lf 15906676909) (lf 3457383)) (node (node (lf 7315267629) (lf 8486529186987256873000) (lf 7315267629) (lf 7315267629)) (node (lf 9003002017000365523092) (lf 8707745986390446866446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549813) (lf 774706006654812190)))) (node (node (node (node (lf 1597579) (lf 1035914785042776094) (lf 1597579) (lf 1597579)) (node (lf 3154436111) (lf 9372080991117006307372) (lf 3154436111) (lf 3154436111)) (node (lf 15101255833) (lf 8707908119275567382548) (lf 15101255833) (lf 15101255833)) (lf 17249018101)) (node (node (lf 2080579607) (lf 837765197531136046) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 792721498770374688) (lf 1515671) (lf 1515671)) (lf 70925010313297) (lf 70926889394241)) (node (node (lf 122606218076303) (lf 900827140743299136) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 10738073632) (lf 12953575611) (lf 12953575611)) (lf 128108608413863) (lf 3506485)) (node (node (lf 15503532199) (lf 1117015865977405536) (lf 15503532199) (lf 15503532199)) (node (lf 663621) (lf 6493992581253686394892) (lf 663621) (lf 663621)) (lf 17248919785) (lf 3473785))) (node (node (node (lf 4764917767) (lf 864783496760524840) (lf 4764917767) (lf 4764917767)) (node (lf 1450033) (lf 9371846814931498893376) (lf 1450033) (lf 1450033)) (node (lf 1117015867253227672) (lf 8560172043696106668064) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 17114816699)) (node (node (lf 10330428900450345598996) (lf 1116988374428614702) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120705081) (lf 107761535320076) (lf 8120705081) (lf 8120705081)) (lf 15504023779) (lf 17249018049)) (node (node (lf 53330676293657) (lf 1144021520621748288) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744801) (lf 140748495257636) (lf 141300197744801) (lf 141300197744801)) (lf 66527500738633) (lf 3547567)) (node (node (lf 128105521160357) (lf 1135033563021803622) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223433) (lf 990868890010124300) (lf 6510223433) (lf 6510223433)) (lf 2023669) (lf 878296495538143256))) (node (node (node (lf 927837191354310794) (lf 1134999474403246120) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 106114751766697) (lf 9298276029010826690656) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101305051) (lf 891809488611885104) (lf 15101305051) (lf 15101305051)) (lf 141304224653533)) (node (node (lf 12550660251) (lf 1008905281906409524) (lf 12550660251) (lf 12550660251)) (node (lf 516155) (lf 9530114062) (lf 516155) (lf 516155)) (lf 107598382910851810972958756) (lf 3375385)) (node (node (lf 1017911383462019235) (lf 1144024269602144328) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 954873085387358340) (lf 140750642741316) (lf 954873085387358340) (lf 954873085387358340)) (lf 9150634525732254580904) (lf 3293535)) (node (node (lf 3288702989) (lf 6862972514117985091624) (lf 3288702989) (lf 3288702989)) (node (lf 14832804051) (lf 8560027918612425900046) (lf 14832804051) (lf 14832804051)) (lf 8389566565) (lf 1026904287253135384))) (node (node (node (lf 14161191059) (lf 963864887586111532) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 16577331248) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025162911) (lf 1153030364848586822) (lf 123710025162911) (lf 123710025162911)) (lf 140204578824415)) (node (node (lf 120957017735316) (lf 954865384912748602) (lf 120957017735316) (lf 120957017735316)) (node (lf 8389140525) (lf 140747421515796) (lf 8389140525) (lf 8389140525)) (lf 134705543946405) (lf 3375401)) (node (node (lf 125905424130181) (lf 1008923977362178134) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874309) (lf 140752253354076) (lf 57729796874309) (lf 57729796874309)) (lf 1957999) (lf 3162479)) (node (node (lf 59926403915789) (lf 7084360466799689891884) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672326) (lf 1044913185855504398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9298276040562678857908) (lf 810734803673841694))))))
set_option maxRecDepth 524288 in
private def p27034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ac43183250d0e1a14176846f0b1a161c41d8857034a18bc30284bd055e0274206884b0786327464b4d138c12007c00d800b086e10a421987b9108e0d7c4218d13107e0b4c31485ed0be2214c41b809b06b602145784d138c1210741c88013003e10cc1b888431096181c21b87b9014210a442383c3001604ec15e80c70dbe1b543a8840306ce215c6888833192e11bc1af804f009a333c67a85970b0e218c349847710be1fcc2f5866d0c5212d414d81269a23068c2c4852c9a1f1b8c3ce873a9a1b17ac3144d0b96c20dec5b84d09995a1a1a683cb2900e22b32682c2e1161508e643582389a070b040db80c71a031c0c3c686e48233006c009840d023202da67fc97d13320d9c4a44cad87320e44027804d003e0074009800b091232b40a4812099fb019c56a4b23809e01343f38823025e2c8c56a810d16012be6027804d15a22be40868aea8453182c19786870d12173c11482ae99f3002c00f836112ca265446f894906b6059c5974cf3809a012c58f8adf00c62b0a66dcb4516860de45a04cd18c66199a5aec0b7055d229e0d282ae841f333c10788a70b362d7245bc6d10dcd22be5998379165d229e1c8801f0026002c45f85510a9615641b088b706e622ec453804d0096333466c8367115e105c20e88ab19a222ca5aecccf0a6233cc2d08b5d12aa154c2a68cdb137133c64e28ccb1221336e30289ad10b6064c11f804f009a336c1318935057633c43f3813b036e1bfc38186d50d9e1dcc3728c85018e160404e809f014227244118989066233de242812a99e3108c21a8cea99b726b442d801d0016062466d888e99d726741cc8391126a32c434f860b19e12d761c8801306ee2d741ac8ceb0a8e0dcc67a4ceb96ba0d644d6835b19d625c2678c9c50c661a0c3428331091133ae1bb8391003e004c6758cf5077e0dc4209899c96bb0ddc1c8801f0026002c5ae83730a8e33da5aec377003e002c67c854713722d741af8cf119d533ee138860b0c7e174a678c3bf19e226741b38413131133e61bb801f001633de1b08b5c99eb33ac5ae837919e133ce2ac800b003e15441b08ceb073e2d72678c04d15ba088c5b44b5d809a2b6c1118b5c910f18cc332486b90d605940b188e290d7221c0b3886a99df24b40b2887299db09bc142428984de0a22675c04d16ea088c56f4ce790be20fc34f884e99c71f6c3f5869f0f9933860f281e71759334e62581ed173d333e026804b19d6334c0398cce99a701340258ad915c7019c55e420f99a615fc67385930b1216341cc8391009a012c67089c919c6083c211843519d62624243899d08e22b8a671c85b0fce0b044dc8605032a14c4026804b19d6083c2a989ad190a1dcc36a86ff19c606dc667c06d1565083e67589b910b60e44025801f0026002c4aa83730abe0efc676899d06be13dc209820f1312223c1b3824d199e2ea2670c391003e004c00585510ab20d841b98cef19da3382671c1b700e633aa670c04b0ab215442988ce112ba253442189510fa2083c30184bd032a0b040b0851719c606d2677c01307220dcc005801f06c20e64026804b084a10dc2438ced12ba25144a4847119d62b8e563806715c533b6026804b199a33ac66c806700e60de45f14ceb809a012c56f8ce9958601945a24ce78b36334a672c1b719c71dcc3d786fe99a7013411b8ce519a6007400582570b42152c2a3885b19c6223a672c04d046e007400582570b42338442d8955111e154c671c9ad0312336a670c01d001615442ac894d0312210c43b8cdb82ca08e2669c04d046e0e44009837706e6336c6694cdf8f5e1d4266ec6330d09336e02582570b4215444478cbf09ee08e466781e7159532fe026804b199a336465f81ed16e532fe026804b00ce0de465f4cd996c2335e0338adc99a7004c1c8837706e608fc298801f003a002c2af836104ae09742d0818919a633544454cd3801600740c48377003e0d84669882f19ab012c6678ccc99a718141bb800b003e0d840258195199a333c4438873097a0aec0db86ff0daa1dcc28c836710fe105c20e887b110633461ad83bf16a5333e0f28238999b2b0c55f8379158108e60258abb03da2cea11bc237054a08e2141c26f050519b633685c10cd1332e138863905d533262e58502998f09c41724cc58bea19aa285c30d06760a5c64c87388a0b18340d084c30a510d3e28285c30a150d2e1a7829b0695330e14d82a5039133062fc8500997f2fdc0f68b8a8d671acc1928686997b102c1b84cbb80960824018805299730b3c0e58cb7854a0d1a65ac60708091c560198360844b089414b87150f3a1c9a1b9c35306e532ce025803300a532c64e4899d0d3224d2657c2cf05aa055a0e6c20300a5071e0e3829d039932b605480a709120e640134cab809a0172654c5390a8a215a653c1a3194b12fc2944711908614ec4a847098f4a1c22364c6c90e21328e2b0839c8e171e9c3854ca188a60e7264fc21b03a532762de875319371eac3c84c998f5e1c8a353c3310c661a9a375c7a50dd51bf63ca86fc8ecf1da43b34c9787861002353c60b09021a9c3434c958c1a067c1574c9386560bb2648c32b191f18fc174417f877a01820b9c17302fe009a646c30f02720cea645c60b0b1e32260d1852e990f011c1ba4c85897a145a641c17102f2009a30ac6010c29274615982bd13a1) (q (ReplayFast.packedGroup 6 0x347447d8587053a0a6c34285cb0a5123ee1cc8391009e0134243812b11f61a644b28d13102d23ee4bc8d131055206e00d800b04ee026c49087cd125a203e042816715d9048616c82d3053a0a6c14c827710a6181c1fc8609080a083c1c8801f003a004c0058371024210a440780a111f6202c40d89311702062c692892c90370e44009801f06e20a7c14e829b0732013c0268d15090e04ac40d8b8113321a644e04b81897e14aa40dc277003a002c0c5881b0a8626d434c89949037013c0268ae516222e0459c810d02ce206a68ac29d05360a6415a826b009e33644cc813f0d3e031c4de86df0c661b5417686850e4624342c6830b1176064c14b4cd98b0e14b247dc04f123a252434f869912b2257431982ed05de23ea407c3f90722004c00f83710f9a338c3ed87d10d321fbc31986850b0e1f8c405c53d06ce2d92090c85307f20e44009801f06e2002c16c82d3080a09dc304820f0036026c21e835f10161f343e88121101e1ed257dc7ab0e35203e027804b101e12d4081480f809a012c666813519b233cc1be8b2482430a7c14d804f009a0484258812a9017002c00f835f07f20e44009837105360ad413586070142202c49088ab12c2031c36f86d50e460a5c188830b061e25e447f880f090225f631f868692c30a7c14d804f009a04b40988121101d22ae0ca819312da3444455480b87f20e44009801f06e20ad40428d171015254636a8723052d202e050829f0536181c027804d018a2b4457586df0daa1d4464b846f021a04ac40548538c12083c1c8801f0036004c005897d0c520b64166885308521074219809b06be258446d87d706e2251442dc0851a2d214e107860912fa18a416682d310a610844a84853841e18244be862910b60b34169840510a6105c4a8c95111b51c0639d879d0e01214e3048629059a0b6414f829b009e013400f801b0016026c21e835f10a6237c4b287db1292021404f8afb15e2345440b48538c1218a416c843d059a0b4c14f829b009e01346918853119e1f1434c809f11e633dc3ff48538016007c1af801b0c1218a416682d901360b4c14f829b009e013442989210f9a2474042809f1a52201a68acd150255214e005801f06be006c3048629059a0b6404d829f0536013c02686991a5a027c429880f19ee25e2696c69905b20a6c14c804f0fde18cc17682ef0f9134ae3d7877290a7013c026809f010a214c4ae882b1a5304ac57d8af11a2b102c68a48538c661a1434384851016214c2c3881e9a47006c005809b0732013c0268ce308da027c67c8d21010a348c49c88270d3204ac24289cc9a4325d434f892099f323bc34f88ce92fb101410783990bda17ac2f785f112fa235c46d88e311de108420e88d311be11b42a1845d16f525f600e85f1001617b40c585ef0bd610141078399003625f4210841d084a11b404d8cf91a42349e4b489411a4b059c2a18b389a4334840b387df13620214691c45d15ed348668d87df0fd61f4422e854318ad347e3f786910fd5229e00e80130d0a1a1c2c68587081a229a4bec01d0be2002c2f6818b0bde17ac2e08609080a083c1cc8961130226340b38d1f12fa11b434f869108ba24944c88c57064a14dc34285871309347e2f6898102ce17bc4b0801d0be2002c0c5801b086e026c3eb8d1b810a2bb242dc40505a6346c42d841712a1216e2028d1b05a60a6c14c804f10b62584490841d12ca1a7c34c897512f218cc17682ef11fd346e16682d905a60ac414d82990c12013c3e288cf11b6107446f869f0d3204fc47788f3018e18cc36f82ed0d0a1b54465858d0b0e1c8c136830b1136239c0c98ce78c0a0a5a42dc2d310b6254649282ef1a35216e107840512a2216c68f80850036002c16682d90136188c169801f003a10841af8ce7123a2bec2a1892d097e346628385010aee0612673c00b00260b64210841d041e10144a8885b1a3e021400d82cd01360a7c14e829b0c120e44027804d003e339c2e5852b0a5232f40958d210b0e3462690caf9102d346634f86991a4218e44e6495190b6006c00582cd05b2026c14f829b009e01344a8812b1a31339e14d8299009e0bb420e8ce71a420bbc4834d218d320bbc48c4ce7853618246734d1f85b20b4c14d86090f9a1f8c3eb841d1a3b1f6c67186990fde18cc673c5870d09216e00d800b059a0b6404d82d305360a64027885b05de339c68dc29b0532013c48182ed0c7e18e44c88693131934663f1881f1a27021457c49518036002c16682d90136007c68987e3130a0214210840b06be254468bcafb15e234561bd8af29a27006c00582cd05b2026c169829b0532013c42d82ef1a26339e20e8ce70f92338c31c82ec99cf02146734d13853e0a6c14c83990722013c026890305da18fc243849109620482673c29b0532013c210841d10a6252447d869905da18fc4ae485b85b20b4c49287cd0842021448e88538a7a2bea202c20f009e216c3048d13109e214c41f8ce70d3217ac43186290c660a6414d82b105b20b34343868505da1ee441b846f0b1a161c41d813f04d620cc42b830b0c0a065c202884b082e121442387f3010a027c0618c9d852e326436f44058c0a028414b872b0da21d6464b8405108e0d9c216884290a7344c4278609009e007400982d30c5217042e385d50bda17ac2f785f110a6217c42388370d22) (ReplayFast.packedGroup 6 0x2443f382c1010625c4137804f003e002c20d814702a6262441189350c0e0f0c05080c90dbe1b543a88c97080611dc1b289c9071632441b189110bf60bcc66889c49037013c02581008e7b1b4c39e46498232083c20282ed10361f9c165800b003e0ddc1af897104de19244d685fb10a70244143481b86ee013c05c8441088a214c40d8b1116f6193c1708cf0903702e41bb8441088a002c00f835f12e219244d685fb0a7a26e425f85070a02060c2ba888f1036271242dc04f0096040a371c79d0dc5214e027804d096a214a40dc0b9009e0134025881b0202214e2568b23016a048a40dc15305fe24d2176c26f0bfa0bb41638097050d103618f82e485db0464107840505da104c4c4842712aa0e44009801f06e210ac3f3880b1372183430380a10bfa24d420689c90d260c444e28d1108ca22fc0c982450cce183416085cb0c7214ac488829d04da0a5c39186d50dbe1bfc06281af0887020c0b08288881b046410784050826262421389550722004c00f8371101626e4306840d0b0e1a142e58526881b18341528cd885db17f41378119080a267417689890c1e105420c83c512aa1f9c206893519621a7c09f89c50c66174c221832f066222fc4118193048a027c681853d0a8626e425f89ac8887183c3ab86851046161c2c6809f137222fc0ca853d048a340a206c40502320bb44c484190fce0b04307899d0bfa09bc10782c70886271434889c9064a229c31f89110eae208c04f8133018e1b7c36a8723081a1a242c3858d137222fc302881a881b18fc488875710460c5413685cb0c1e102c206867f0a4e0abc4dc819119cd1d5e027804d016a33da221c2c70bfa09bc00e800b10a50bb608c899d04de0e641c8804f07f2110c15485c90c160bb424389c9122211c41708a9c888704644ce85fd04de1014107801d00161d5c163844313921a444e28853850a0a1c1f5866d0fa315d42bc81888887181c1fc85fd009a0c943e887e70142110c342863f1222206c45f825d046d206e13682c1058e09bc0c98313052e1c8c36a86df06920a1c09687df8106030a221c4430722007c009858706ea0b1c2fe826f050e0fbc1c547d1858e17f413787de8eaf0fe44ce85fd04de24d46588ceb0d3e161c2c689c5137222fc3198195061a1d5c3e887e70fbf025414347d18b1a22fc18685871372065431982bb0c0e267402780a1027e031c36f86d50e46324c14b826d12211d5e15d8607133a09bc027829b05960bb43f38911014204fc136852d852e1c8c36a82998dbe031a08cc405041e0e4400f80130c12214c1fc811902420a6421685ef08520dc4469862911be0a74169880b119e239c34c852d0b0e23ca14cc20f024204644298609080a1f4446f82990bda18a416988cf19f21a6416cc8f30aea221a14cc12111be235c1fc801f00360e641e786090736007447182d908721f1405087570c520a6414d82d3119e33e434c88f30c66174c3428587098d1d5e30386090b8217ac67c88ef0d2223cc19286850d0e15fc2c3846f11ce325c0ca8537190a1d5c21ec78d0eed0b6609088e3003e002c1b188df11ae18241cc843d11a60b642a1835b0c5217ac477846d08ba31d23e8c12111ae0fe41c8801f0026002c219837106be234c40588e70e32192447147198c1217b45c0829d0c5119262a1835b16b1048630485f1059a18a208cc85307f21824202820f0722007c00e801b0026002c13b81210c5217b42f783630316046421b843301360dc469386490fbe216c4a6464982ce314c68d87d08233007413b800b041e182409086290bda062c2f785eb0baa171c2e0840510a6013c4558649023225d43488979064a0bb417b88fe8233083c20288530c12048431485d50bda17ac2f7801d04ee002c0c5864911560e64236801f06c6171c2e082b507f2006c009881b13621a444da83250d0a1a1c2c3858d195a069404d87df055e1c6408c886b1293098c1a6481b873211b41fc860902ce314c40d843912b21a444ae83251a11206e0b382b504ee006c005809b0e321fac68f845d064a1a1462b85370b0e1f8a38cc26b0c0e0284042827d18121c6424b86d5103519261cc846d003e002c1b182b504ee09ac303801b12ca26544d083c302ce314c4a4843901361f6c042827d1812302c60387190c92132c3c748ab9156338c17e89a099c722ac00f800b06c60ad434f8d211362059c6898ce308722564629c54306b6314a689c26b0142021409f827d15da030a47dc7ab0dc122ae1cc846d003e002c1b1827700362484494892d1272059c22e8c4f06b6247421c809b19c60214604478f8daa1e3c2de481b8ea2325a090c85307f2007c00d8399024210b41e7843305b2188c1698299080a0ad4304820f07360e4400e801310360dd447d88ab19c61f6c34c87ef0c66174c26389618aea1992455c29b05320ad41358607009e02846898965115625846908699018e25e436f86330daa0bb439188ff06160a5a689c0a10c0e013c1e185e9010a031436f86e10daa1b2c3a88749192e0f641778497198e241a47dc607124224a43e683c30bd2021405080c50dbe1b8436a86cb0ea21d2464b849707b1206e090842d08660b6431182d3053a101413b88530c12083c47d881a95db2bec37048fb803a002c5c084bf0706346240dc3f90036002c13b809b053e0a6c00e818b1036))) (q (ReplayFast.packedGroup 6 0x8e434d86950b1d1fbe30581d900960074005866d0c6615d43338685031217dc2c385970b2621ac3f7853b0a8226a23f7cc4903ea2e8a2c7c2c30c02013c0258101028a04b42c787ef10562734126809f0cda031c2ba86e5136a1b3c2a081650e0606e22c7c04b009e04040968145020609b402683250fb61fac413809f062a031c36f86d50e460a5c0c88195032626f4461858f04791f6e00d800b0c66199c2fa85f7013508e62068601009a213c3ed8907058609b440d812d028a205c04f8315018e1b7c36a8723052e06440c988b3064209741194133823218441cc804f009a006c00588ef08da10fc11c80f50136332c2fb87f702660b1c1a4832506460c8443387db102e22cc097886f80ae2b52433c69512321f9e0e788c68267076400e800b18a6219c350883f0f9a24f431987570cca201c2ba8133031233bc3f3486798a6076400e800b109e1f6c49489a50c661d5c33288170aea04c40c4899502ca1f9a3fbc39908da17dc3fb8c530f8a220c4ba89a48fef0d2c1638349064a1ef413188828f7b1a5413188968473046430888ef087e183c1cc846d0c02013c025823901f6332c47f8145161e1a5457c882f0f7a21bc44b87f7058609b431983250d0a027c18a857f0b0e16344458867032a091c02b822495f3012c57c4b0f873211b4025888315f32c3c1318661042123fe62987c5134a1d5c0ab47c58096007400586a1024e21cc2fb85f30cc2062c1094239823223bc027804b01f60e642368391047219bc34a8c5312ca1f6c0a28817091a2be404288df05b317dc4dc4239809e0e642368ccb05b2241c11c82f1125108e61cc846d134a18cc1998238880b22dc3d042d9809e332c35082390b8218cc49e891913720bd44794239809e332c0ec801d001608e433082d90aea062462b828b84de0a2a16cc04f1996076400e800b137206143e28c931372013c66582d911fe101459148ff85ea346c47f4239809e332c33285f70be608e23e2c7c505ea1f2211cc1d9003a002c0c28239192720ec17a88368473076411c4c5791ee0bd446748ef82320fac1f488ee98a71a5434b8928938b163411b48ef938a314c4dc840d18ae1a6c34a846b11dd10360278271081923be02788ef139a0bd41928c61998e245216cc1d902c60b644354c57920e0bd446f49c5938a220c5878c5388d6083a587c04b003a002c4dc8263161d308e0db861b18171c0c3c6879e938b1a6c09389b913892e560258c09112d27164e28b94937309bc1638286824f26e40934b9588d62e52604c57904212e56025801d0016224c587c20b04222b962bb818a938b11ac131889293731a54350893d10e625d631985790cc91f9e02581e91729101647985970c160c9434242ed95f61e62107c12713421a7449441278d361a8449c4119809e012c202811905da23ac10781270fce25d41f580fa92eb013c025801b0016026c07d47e7880a046417688eb041e049c1cc8391009e0134025801f00261f9c4ba80fb07d611b421a841f12aa0dc46798ccd133b01c467e49758732007c00583e708da10d41af47e78232083c20282ed11d6049c0278ccb12220bbc17a8935111e1f46131834a824f013c25a899d024e053c49a869f138a332c1778910824f12d44ce804f0fce049c042897108d61f42093c4b5133a013c09387d1938a1a4434f89c9126a0c9466382f71221049e3f384b5025a0ad4135804f009611ac6658971087e24442f487d11046027c06186e10d961c6c13e82f502c2059c44789ad0af6084a091c123054e049a324c9750e350fc65928ae500c62b22107c81b05da0464202820f003e002c324899d07e226e420c842312e225541af8b0f1622271434f814f12692c462f985750a02172c3314b0f91d6007400589ad0316059c62949b987e20464107840505da19244ce8391003e004c0058989029e24d46588ceb0d3e27142c3858d0c6626e41ba88bf048a2c3c21d8c090cc617cc5884c09803e002c2ba8b1186c60e2a587c42f0bea255433183670a7a165c63043f1823210141768649133a04b41cc83910fce0fc421f8989161e0514411848908e62de424f8b6e961f2624050899d126a32c4675869f0b0e16344e289b9117e18cc2fa8195048a198c68185750a6e26b21f8c11905da19244ce88eb009e012c00d800b161e2c4449a869f138a18cc081866707e2026a588c32516212c8e1268b2c96232674027804b0036002c0818cc70136244420a8955077e3412587c99d009e272434889c5199619b448889598af20bd444747d1828a32c43abc3310ead1926475804f02a624d417782fd19e10bb6027804b0c92040c324811905da09bc1cc801d001622ac25a846d0bee0a1c14582c7196218cc3e886649157013c02580fa8c930464324895505da25c4202808301221f9c16088ab08b603d44ac841b08d226244e283c3014217841ec874912eb1b2c37080c492b30e64027846d0bee332c4888959126a32c431986650af20bc44474959933a0e641c8804f058e0d24192832313921234411847502660b8461148ab880a0464324895505da083c40d88ab12b205144ba4a9d8bee199a4bac99d04de013c4ba89c50d22193c4e48b0d19220b844884975904626741cc8391009e17dc6658667122218cc4e4848d08ea0b845874959933a24d4658869f138a17dc66848ab825a) (q (ReplayFast.packedGroup 6 0x87e6798cfd043d163e4bc8697124109a63d58748843f2e6c5cc8379173903f608c821f04d203f42c789cd0d3a24f40a9840d06962464131825d0fce225a2ddc4050189163e08c826901fa1a5c347893902a610341a5891504c6097444981cf118509a607e82690a1f11a4453426981fa09a425a81190a1e20fc00e800b0cda333c2bc85750b4224b467781890a822ce2287c0fd096a087c08c804f0d2e19b4665857912320bc444b426981fa11a440d421f81fa046428786330c16087c2588683096a2c3c00d800b15f217dc04d885a843f18cc10f85d508d2199a10fc46904d2219c319860b0c02163c184832b065e1a04341846f08fa16ec3dc883f107620cc3f982c5047209b4098821f0daa1e5c334861a843f1bd43918111043e0a5a2ddc6330c16163c340868308fa0cbc195830904d2219c30082c30b761acc30d87970daa1c8c37387b50f821f5c0c980a3052d1b9e319860b0d0611f443382390dcd1a0634084b88dcf0b0c197830910ce1804359861b0f2e1e8436a86d10e461b9c14b819311461fec09880c68d670cbc334c5310b5e169c2bc82668b770134135826d11ee1f2444f88031196091409885f7153e2a6433182230b2e2a9a2c7c26910ce18cc30586010cd21a14343857f0b0e1634237847d0b1e0b1411c85bb0e2209ac13687eb11ee227c40185f7048a04c43318597153d16ee41f883b10661fcc42b826d061604c40cb82970e4e1b3437b8057022109a643386330c8e182c19286b30fde19a425685bb04d220bc41d81cf106509a630586b308fa1fbc192866908de1a142c3858f04720b142bf871104d209ac3fb82c70fd51c463008813117624344c2819306260a5c391872b0daa1b443cb87590c36325c2a2896d084e1c42409c6010a76065430d87970daa1c8c3a88773052e145c2dc840112060c5440947eb8c02226c47388cb03260c4c29d826d0fc70a5c30d87230eef1ebc3cb45bb8baa199a2c7c6010f721ed43e087e30f921f5c1618193062614ec13680a3052e1c8c39586d50da21e5c3ac861b0b6a1002287c60b01fa046430089b1064a2c8c334845b096a12b443386b30d1217342e7862b0afe1fbc2c387db0b1e175c28787b90f6a1f043f187c90586064c189853b04da186c3cb86d50e461dcc14b851b013a028c1b284110fad143e300850f0fe61fec40f88030eee064c189853b04da1b543f58773013a08e428d83650821143e300809f0a1e20ec44f890d0eee064c18c853b0daa1fac3b985bb0a2d143e04f82c50c0209b418a87eb1066215c0cb82970e461c9439586d50d961b443cb87910eb2186c6548843084e106c423884b078616f428784028fd70b1430087770daa1c8c14b8195032622ea3bbc2c50c02006c00987470f2e186c2a2853b0e22109c20d896d016e26141e183d9055e021416388e68b1f180442f87eb131a329448a8827137a0b0c13683150a760a5c39187290daa1b3c3cb87770b1d26c607e811918ae2d74630885f0fd624e41258cad194a0b0c4c6860b0c02031c68186df0a6214ec2a086d5137a26c43918587172a329c4614cad825a04c44338826994b01340c88195032626f44618c938b0e0cbc11e4c618232013434e85d7107e3184649823f048227144514c938586180430d879f0d9e1c0c3058c23037206440ca8cef1262151c2c38ca498c320fc30585310a761504498892d0b0e329c13385ae98470b0c3008c2298af04643008c4918ae1a742eb883f11460b0c0c9824718c2308a647c78d0e053186298853b0a8224c449685870aee169a62bc60110be1fac4c6893911860b0c09d80c70dbe1b543918b949893013412b89c4972b013c1868193052e09a41368c9112292d76439869d11252c8e07e88a782a6206a433c04f009a120409147f78c16006c00986850d0e229c3ed848116b919a60278271191d08e6050809f102504ce02582630422012c00e800b04c615dc0c5820a81fb0464025801d001604cc11c80fd11061fdc334820f064a098c108820b068e15dc163818a8cd3220c33487f79342205a07ec2390266046434d869510ce20bc07e87bd172a1fda417c85f105e26862bc866c81fb219c19281190d3604cc300804f058626843f587ef1186064c4c68b2301fa1b7c36a8723052e0c4c63040fd809e012c06380c5025a020c07e4b23809e09a413682e512292636050809f131a1d5c41349a18c6604cc08c8611134210fc4d2c5f50ccd268643383250c1618cc3428133134a2684587c5f515f3198c4d4c597199d2696192860b04de0b1c45349a1809e012c00d800b0136040a433c1190d421a5411c8133041e21cc49e86698af218cc3344239823208e4629886712eb24f435089a490cf046411c820f026618cc433892905f62a7446f48ff8e7623be3ce879a90cf046410781d9009e1a8441f8867119e0bd466588f69117182c298853b0a8224c4496886b8b0e12fc29482a50d09219e16186330c1618041cc839104de17dc331856d0aea33bc49685410bb2186c3cc86cb0eda137425d84bd0ba624c42c386850d060cc42038488847304cc11c8118902f1fdc4d2868f13411fde34d869513991fbe026825d13891f6e00e80130b0e16340d2458f8c3616cc28b4239809e012c11c869b0d2a163c42f88630fb6040a2c7c2390d361a54206858f122a246419287ee8b1f) (ReplayFast.packedGroup 6 0xf7c2c844bb8a9e067a221c4bb0b86172c26d856d0cc50f061bb8391009e01340098373081e153c0958b11105626d429f872687031a5c1bb839100260f041b283730a9e2c444da853f06b60e021e0c2a70536176c307839b072210441e085c50b9a198c3cd856d0af226d444b853f06b60bec1ed84e5088623ca3dec4b10c1e0ddc1c880130c661a1c334829b054a0a9c2c383730822171433184a50b26072a388c39b003e007413785f70e22198a10fc21f025a206a10fc3770722004c00f8371050a03f408c844100160d7c0918151009a012c10f47b98c02002c00f837706be25e42ed861b0a6214fc58889b4850b333c09184270016007c1c8839b01fa17d4232841300260dc43dc879b06c212c408c826504b60984252828512ba225c4638cbf0b2e33d2142c7b50f7a1a5c4aa87c105091ef648e87bd0f83165c65f44a58c66129433447b98246119425c812308ca17d466880fd0bea048c232842708261ee4005801f07220e6c00983710f360d8408c8ccf04ca096c2cb87bd050a1a5c4ae8cf5118d1ef648e8cf511451ee6005801f07220e6c00983710f360d8408c8399009a198c2e485cb0c6612443ce854f0ee616b42c8832d07bd1dce1328261037a1dcc3da8cd5123a1a5c4aa47b590e61a5c44747738ee625723cec5b10b4e096c2c8819f833e14aa3cdc5750aaa198c2d885a70b9218cc12d8591033e2e023b9ccd5112d1d46665891889cf139c2e9440381460f0c20147238c121c8a393c35b18562fd40868c768e470b5c68647218c1611f434382a70821155e30485570c511c6e3048d0c8def1e7437b47118ba615d4263440b8be615d433143df833608ca142c8bf19ea255211ec265199d049e197858d033608f2091c0fd0246049c107c55b0241049e07e812304de0b242fb828502fa05dc143804f1996013400f800b041e18cc37386d50cce19941f58363088a10fc1ef840b138a049a205c55d0b2e19a4205838a87bf244447b86a1120d049e3908127111e0bc449a41278d42049c0e788a2841f048c07e826f059217dc143820f04ca0d2c066809704ca0f7a091c0fd0246046630482d70bd60462091c04f199603f409186e7199e096c13087110e361a8448387219106073c459471b91ee228c0e788728e23244445f81cf111d1c0e2f989608dcf0b3c1928265068d048e09180fd041e09941a5814f07bf11142ae8cb8841f1c44658412381fa007400585f508d6199c33685c90c66048c1078711059e15d42bc8265031a08a61a382a50385048e09180fc841f013c665891112b223aa099c60902470b5c08cc55b0c5103f608c860101fa083c11481330d42048c1ef883f05861b5446785dd0c361e64365871b0bba1a840278ccb11ee09b441f82c3009603ec08080830f8a058c13e46d584de17dc366c2cb10a50f7e08c81330452083c1ef80fc8d0318042ed8c970c3610363bb87508247046409986a10d2a08a4107868101fa0e641c8804f009a14c420686cd10c6151429d854112ba27044da84230c1a12fc2f98575090e26442808123070620ac6888473118e04dc02b8bd48d9b0b441928348894b165c33143df809e332c1ef440d8e2220fc319888a87bf1a54168834b06920c9419089190fce1ef2099c68107be04cc07e820f07be024416c413391be1034099890705ea220a1efc1190d02213c161820f01fa180438889290c1618cc25287230e4e0f7c30d879f0d9e1c0c0d886cd11be0bec0b38883132a15e4368c5f30cc91b360b082cb01221b421efc2c30c0216cc2ea85d90bb617744ca896511be15d420c842f04de0b2c04a86d10cc605841ef81b10ba61bfc25f86d5133233fc3b985188453083c34081190dce1c44114884f12521b343904757852e326437f47218c661c8c3904727848a092c4598c4911051c8e30585310a7615044cc886b13291c8612884a518451b462fb82888d9b08a434081190dce083c38886330baa17644b08994894b01340c881950326266464988b28453083c08c86810dce1c4431980fd019a04b4300804f009a1a8441f82c3111608a420c84230eae1b44490891d100e176c30d879b0d9a1d941df8b0b15ea2d4c56f83d3021a1292114c633107e222c30580cb019e333c11483310d0a1f6c2cd8a8f055d08a6492839907220134403848908e619a4114859b1146015c601471198a625d2373c14f01f91b4600f800b0832108c1af420f82321a041078817064a03f4168814f06911a0607e811902a222ac0278151009a1b9c091841f086a10ac04180910d02176c2ee88d68d031a04005801f06be180402786d1108e210c42587f30786028c38886cb0ea61e6464b84030c360dec583810b16351c46027804b0e920f6422d81008da31a041c88013003e0dc430086d10ffe235c46988db014615141e1861b0f2e1e6436a86cb0ea21d2464b840307b611dc1b3835b11e6239c47184bf1916226c0c9824718451b46390826b0c02013c025810108b61c4413e871b0e3e1b2c36887990e9a186c1ec854507862512388c601009605840b181670e460f0c1ec87490d961e6430d854510ee1c444a64723809621fc38889808e4309ac300804b1282151430d87990d961c6c13e816102c6059c43d89690e2315dc10946e782a21b4e027804b095a0402359c6d30e411a0616182b9106d19a630586330d05)))) (q (q (ReplayFast.packedGroup 6 0x215e02482ae90a7101c1e7416f8ac2013c0b7484f89fa1e4a425c19b046914761da851c908f13c438a48438ac21f9a41fc63905d11e361de878c86d314441b4483b8aca158c2e94837830a062427d82868f4f05643d348338f92174c2b2839c905f0d441ce482b89fa1eb23ebc7d7050d209e225844d0f21208e22a85d28f6b198432c87c90f6a174a40fc32704e10dae1db8caa8007000c1b5481b859217f41434817840e32ca344c03909fa0d8a277c32b0c7e1a22273c4ef09cd204e0898102900f016c02082ae90070fbc1b143ed8b42141a1f0c3e107da174a3e0c4f90afa17d41b143c98792020233ec67d090d1ebe25b87c08f57190c17440b3815e02cc01347a982b2074a0b7c3b919410226016816f011213241e883628f4f088c0e945498bda152425f85028f4b01e406d47958a220daa3a1c36b0b0a1e243a14793806e0fd41b1478d845a32aa3bfc3850d0d1dde1da83708edf08b41de805e8a3b14741b94769876e011402d44038c0e100a331c6050cc51cfe0ed8ce087670ecc65e41cd8096073239bc6051909146630285188a37181428d45158c0a145228bc6050a2d0ffe30383fe8803181c20047338c0e325a30cc6010c311876300861c8c2f180430b461b8c02186a33cc6030cf119ee301867a8cef180c33b427d84d609f2138c2710e651c1e39f87068dd31cfc37447138e6e1c4a379c7370de51bee3d386fa8eb31da43ac474d8ed21d323b6c78d0edd1d863d587768e831eac3d447358f561db237ac7af0de91cae3b08734814b1e5405246c58f2a1b12394c7950e811c963d2877e8b7b1e4c2de42978e560a5a36ec729052d1b1e3928296814b1b7405240078d8e001a362c6c5000d067e306819e8977183425d47ff8c1633722abc2d70aad1fee3068d108e33152438c47f78c1a2e02373c6b10dcd1fce3068ca681cb013c072437586a60dd21b7c35306dd0166026805882ff01340bf4061809a01823f7c353190d1a0e30586828d170afc4e842eb84e20baa344c60b0d151a163058684879f0d541e746298c1218a21afc35106bd09d63058688810309d4040428784de0a1a295c60d0a551fae3068c888a5f183429745278c1a149a294c60d0a510dc61a98370898f0d5c263435d86a20d721b1c35106c50d861a8836082bf09cc0af405b809a016a029c04b00a51046307841089ff0d4427f405d877a0172343c3510d0d046635a811881fb1a3407e471586a21c523c3c47b0f0a1d763c3875c89ff00e41f984ff06c51f9e1da839c8f93112c3e44227844e0aba3c4c7610f111f6e1a883e706c51f5e01a8188845f0d441f3803906bd063e14b85bd19361c920c3c18f001e061a02ec04d008608bc02e47cd8be619aa3e4c4490ba51f1636486f08e5b0a5c39f872c8f83189422247bd8042026a3dcc17b038d1ed61aa839c8f5b0d4401c83608f3b09c4648479b925624fc34a89368c7b18f42c743d3983e0f4c63c42e984e20ca4174479184e20ba2173c27105cd1df619b83048eef1e442de4773802e06223b2c017030919fe33f85d28db31e9c36c475186a211b41f983e50ea11b6e3ca86da8eab23bc3b24751873a15a42b385d280bf013402f474991f61d223a2cbbb00ca2fea399c63905cd1c9e1ce871186ae174a37bc7870e651bbe223848c8da70d4401984f706c11b3e307860b090d1b363c386ee86870cfc1a182ae8d9709d413980268d0f00dc1fa835e8cd3045c08d82ae8cc70654642448f8ec21df2245c48f071e122a309c60b065625f22c7c60b0d0d153e16b81ca8a1f09bc36642e584e20b92252c04f009a0f7e14f829b02550b9619482e487370c941a343998eee1eb21c8c3250d620d32142c739047b1ebc3d642398c120b5c314421f821a035a091c1530695044603c80d681fb03f40918285043e0e4411e84b1096a046400f801d001604441af8955199e24741cd869704c2257430586330cd21294343859b0bee143a088c0fd02460a141c8823d096212d408c8399003e006c21a841b0aba0f3c667825b04c2153c1ef8147025a044411c804d0096208c4c488bf1392015c23b81e9172108e6027869705e21d42088c9350f9a201c4928921127a228c3008239063a11dc088454f84c20074005860b0c6619a42c384a50d0e1c442f9850f831a330a221c32d04650f7e3da88968723048c36983908223015c64b81110dee1d521c8c12308d212e21c0c2610b61087e0918469050a002c00f837706be03f408c839b043e25c44d6835b0016007c1bb835f009a012c5a98abf00ce2b6a10fc0fd050a002c00f837706be0e6c091821f058a184c15f83810a1e002c00f837706be0e44026804b00261f34490841f06e22494496835b07be153c4988367187a2ebc0318bee87bf01340258c3f176a018c5fa439b8aaa2c421c0c23d02a21f3210fc0fd047a206c10f82850016007c1bb835f01fa0e44026804b00260e04490839b06e6153c588892d0a7e0d6c1e0cbb517ea019c637439b8bb6183c300839b0722198c496853f06b6186c3cc86cb0eda110c25d8931097a136c2b6866c8703048c258821f0c1e0a14005801f06ee0d7c07e839b07221a5c3de858f0f721e643cf86cb0d9e1d243b6874507020f041ef89b50cc717cc3cd43df8bb60ddc08c839b0722013429f835b088612ec4e084bd09b615b43ce87730b5a) (q (ReplayFast.packedGroup 6 0xeec08e80608917183c305848a9893017447b83bd04de0b1c40346a98d521ffa61fc19b038930f6190834698570c8411a4c1f873e2f7a602c6c106950f8e37b830680ff0f8c03f48538a4a0dd206cc2e101b101fe03f885298070574263467d880e19f2600c43d0f3d1dd63b087750cc51476153851c97f70c8c1a2491d923a03524dec26f04e6062a376c435085e11b21fec1771379029637686db010d00fe03b803f01760ff40524bf781520aba5f8c32704692fb624286c297ab0edc5ea4be180ea29d23bdc6f70ef615c25efc3a916e52e4e03a8b2696d71da45c9836a86ff342c1bf837916c901f6082807d0201005600a80e4844f2dac24c8b62822f01143b48117044d2f56306860f008a0dd208dc22b023601625c2c495093e2e1206bcaf51616035c5b740d982160362411c45710452eee1cb857c976f0eec08e805e97630044012818480fb01f40724bad8b82172c2834ba3973a0dd2403c669100d2e7630780b5055d142e15d850a8c930adc32440db83ba036a46dc2c511b526062ec898091c70b1c4714a538622294a503c317140d265629b8994936317744d847ef876a1fba475c2b911d523de1de88f690a7113c42946638a6e198a5cdc03306bd089616582248aaf17b42ab47d78fae061a3f3c44d0fcd2e662fd8500972b112c449487f888e21fa5c9c32d04692e46279818897031bf43864387808a0e1a5aec39d0e230d543884b23841215f2401c04507651eae240858e806f00dc401434389e20d0a071c0e30f552c4623980c8812b17f404a8876961f17642a082c30c2d2be6162895894070c5c5014ae38142031a553c0b502552a7e05080c295330b1c547c5f719d9215e2ee8856850b0a1433b4a57865e09d2529c6930e1318b433c41d58e120752528cd0f0181281e318867885130b242fd817d0511280e31884750cf11c0615d8701036127fe166828693fb0b342f88cec8d5b17f404b89b887370b4c356839a91e710943e740db85c2036c3e288f292d325a430b49e982b2327a45dc2e101b6001445d49e7872a1642182c337060927961db80450ed20dc408383f908f1274615581c285070b2c14149cd81aa04c418149c9845a0daa3c5c5f10a1d1dce0f48bb68a0b00243b94017802e14141b947138b0a1c4c3c549c1897e149a182c64f06091b2637886c903ad036e17080da937b0b2414149b589f613ac2e949b1857209f24d6c06b15cd06be16081ae933309b418a872c932b0654469c4bd0a3122ee375870901b2074408388ba86870e241f3835c8083016c0ab804100860d0a2dac5470fe50f7608e876887670d4c1c183b287af0f742da83d6851f0adc46940c981461cca060c0c9051e030242bc2b90c31011e0238856932319c42c1498d8f46186a010c03306c5003e010800f01351ef601a87bd031926260d889859816186a4c0c53f0c3525f61e183d886530ca413e49798a82308a3f3c3530fcd25d625e818e92e301141db837092db186c4b4c7350f3125960b28167060d217e004885e85db0bb413e4109821203524b0c035013600840c549598bb618624aac481066209d24a6c94d17b62f7c2688be0929b253426b84d9180925365fb84d317e924f649e8a0f14060bbc503493d927a281417b89fe927b0bcc17e89fc880311cc2004225812a24f2055c1970449029e05580a7004d24a64948b52928b2ec40368b8a924b183c304843e9207240c4928ce8928318343058590927b17f4144493992722eb45c9806d178524e649c8c6500ce2fb249cc07300ca300249ac1f503f6312a498cba309b22f22496cadb00da2d022dec6b30b79142e12281930a151fbe29087ee92530dfc1be8b50924b01b4571492180ca2fc244dc5dd11350db6208836d0889114e08f84530032016a48ec6f10d920752324c64904f924660ca8537036924560c281890aa20482488c5d90c2914a62c481a30a5124362a28c228e031c0419d46358c6a18dc1ce43ef806e0fba483c5330e6d240e5598ad900e62b7a47dc009002e063247bc2310236017a479c21b03a923ae2ee861a91cf0c7c3c848e382a60d221b5c04506d519de316867691bf1a94197858d0ffd236e2ed80c3080a186246bc58704e9234e04280c285d3037c17448cf919e27a44f3853313c9233e46785410a762942467ca570a6e294a465c6330b1d231e22383b9073922ae3e4865908d91f6e01c87da896712cc45541cd80620732194cc8f0e3909c61948270819f04740ab40cb819e032c157467d877219f2461c3bb023a016a229c3bb08a522fe01c84f706c522ee10b805e87e715942b183f311670f942e948ab8cbe11b23edc4fd0fb5222e2fd888a914f18e43c848a388a2113c449489f881e0dc2445c18319d90fbe1f7888a91370ae430b451d855608d21c3c3870a39035e03c80d6865718fc1958684912f081c029464188ae11544494453823e114c02d805f073a0054115864101c9224e27484f90ba5223e1f3888b87060d7a003c6cd000d220e01981cc90ff12b423647278cb220ec393487b8be6140a113c05b044e32aa43bc2cb050d21ce19382e6844f0cb411346418c820b9a0adc15b055d035e08580d690d712cc2364753877a016a3a5c76d0e9510061e1840107b209a43a94867865618fc1734863806e0fbc1af485f802e062a42dc9510dfe06da421c3531085) (ReplayFast.packedGroup 6 0x19a613782c90cd11dd62c6832f0d091d8e100893483f307e45ad475f86420cb40ab475d865a08ea3a3c32d17391ca6347869514851c9e12c82cf187913465d7803d171507fe268893083f307fc0fc8c4483e72d6c5d381f31741134626884d717490f7e1ef8cae8e4b096c61f46f3882210fa36bc8930e291b4e1d98009111d130e17081d50e5e0c0a0d0c1a1098614aa365c09f13322632362c2b7010a09f21e4c605097a1dd206ec1f503f63112057c563098d023605780dd011a0f22343ccab065a016a1e5c4fd0072062208bc3b7022d02c61e580b10101160e18f864489370e346554007800e126a1fac045076e0dca003c47b000e0e9453380f314dd001e1d28a9108f6299c1fa8273007629ec0748159005a29c41708079000e1e9227bc561118d0e261c486d289e313c41c2836089ab14ac2c844b38af6142223dcbe108f509ce019820904e5127637e816a88f729f423d83a31522225c019849b873e2a0223dca7500e2299a1fac04b06a200cc365427384e609bc27e818c87c70e244234369875e0eac6354059800201620d4c00113ae01640d4804507660da2103c385040d0da64eb81a9008a0edc1c183730a1a01c4563849b06d6279410b8c610ebd081e27b87ac835313544eb40bd8746275a02cc071158100060008059017a00bc44b8b1f023f0e8c59340bd80b202f458f40598002016407c802f112e01fe03f83a30ca5042e1d1839f16b501fe1f18b6c80b30004343805906ee218a02cc6870002016408f8071010e2b243c9851114ce29a41d18acb09d213e403f87c9158e324c24d8acf0ce206a43af847b01de042c55b41a98f12264202cc68700022b0c103807716e214445448a8d06ca15fc1fa8793138206a459983b116e613a427c807f0f922dbc0fd84b316ee127433885830f061e14394875d0f2a11ec01d810706d201620d4c79309fa06a2103cac3007e081c343411f80e2047a343c71300e215ae1cf8abe89ab01c41d48abe80ff01341dd807e860f191c435422189fa00da103c00107121a1a0b6c3ab192d01fe22384ad0d9e111c1f5807f10fe19843934001800208840b68307164e081c6598453873e2c6a0b6c16d044200041838453073e13542b58cb303b2081c3b18b1301e2194e1d08b7c8ad715ac1d08b548ad703c43bd8b0688a70e7c22944d595fa205c5784453965e205c59d43078746088216fc02d02b23262110caf5044200041838b6d05be32cc10383e3875a2dca183cb1f04420c1c000435982b21b12183c78716650b8e1f3838917350b7e2b58b328443000465d8883035b2f7c5a9416d839a00060b68ac302da00040d681fd87562d4a0d6c3af16da1f6c0d4c3b116e505b61cf8001074a2afc045812f8d120f9c043411f8b42022a000c11f00020d642b5839f0003000408fcb33162e01c455d40bb88922e5200ac27b03fa19341834001802a000405d80bd874a2ae205dc071010f0e845624001939a005405d80bd07ce00ac55a8ab9009a000456383bb08a603ea000cac906fa14442d18acf0ce21bcc2c1812f0f021e0c36c87290002021a05ec3a5002902ee045807b876201ea045c3a3159501ee0388b26802b273456189d7002a01de561803f875e2db2015c38909e20d7200acb73163e28041f38b7315ea07ec13d811f071200ac5b78447095a12cc00a846d16ee1c3c323833907c500ae5b8851103f62dcc015807715ea02f405d851104f607ec22d8b7300562a1c54581590e4a1be4397816d02d604bc09d84d5035200fc4b2830313220b7c171865280ef2dc457a827b08b62a1c54581590e4a1b5c37c808b010e05b40b585e500f601dc0d481ad07aa063c3a3822112a11c9623786eb0e4a035c22684b313222dda08fc3650afe0d7427884f913822dc41458511145d00561dd8c9f0f520b7417082171616047c00a4a01963e2bd45448a8d06ca15fc1bb83e706ba13c427c84e913822dc43e4851109662ddc0f2828b04f60ce450082631455275e1d88ac2802b005403049cd96a62c6c0388abe8ad715ac5a989cd0e251b1603c82e10d8a1c3464f458583c616124e6cb1f16e6081c029802f15ea1e1c3e2c3a716d91e1e0788b0b0ef7078c3b1c27b00f20b8464f86f78e1a1c3c36d86cd0dee2734043471396a60eac561458585c2327a2b5c3a916a50c1e3bd830683a70b0c0d840038b0a1e043c1870b0e52000c0e945038f8a1e92260c4c10ad6170428146f3893619c43c344cd8de61d8a000c0010f290da612b825d13ae04d4505418f8e261ea201fc27b02b21e043c186fb0e161ca401f816d02d61ea40eb836909aa13340d681a904420b8c1fd818e83db079c0f68ba0994321b40b38888810f00b413d8086993f05640eb4c9b85c205640f186c90f49326613d816c8f0f1e1c2c14c97873e0e9c5df4c9387d612ca5c2c21304cd2de6072810289332e145bc849916fd018e033806299231ba40614b6b84de2daa183c64d06720c1a245cadf00c7018c58f422b88b20e7208ec3110e01033e5db822b0962047424588c300860eec067498985862622067c0cb100e0d040674c898242062a643c06715d1321626c84d1167131e60338b328e830b840ea46278c4e0b6a363c06f163d194e32987410d8d31863c4858498af17cc2844c5380e22c625b5c2c7055d068e02283b706e60dac0d18b6a9897))) (q (q (ReplayFast.packedGroup 6 0x2be417487a113b222dc04c4095857e025452a85fb03060a2c04b8a4715f21e8445b80df13b2026604f81310fbd025615f8b0f0f2e1e8c37a873d012a0a7414d80991442037c4ec8cc7061e027c09880d30676043c11f8055046502661868245067604c406f89d8812b2c3c3d1873d0f4222dc3cf8c8f0a820afc04a8a21061a0914612833b02c204c467689d90b820ba204ac2bf01be0c9c4ec82e7013e04c42e080988123257c4ae815105960244141818102ea029c068408f94b628fc15f81391462023c3cf8c8f012a0b2c0cc8a191116295436a8a5d05e628e4048850f07fa0a0c2e089eb02c2150461288731441066604a8139146228fc17f86d514b9025604a89eb149e28fc4e9813f14b604e4518808f0f461cf43d088b70d420afc128833b0526031a04aca4f147e274c09f8a5b027228c404787a1116e0b2404a817714320afc17f8bbb14ba27642fb809f01331f7c1434095827228c41648ced0bfa1112047ca3f149e1a8415f895f12ba2564523809513a604fc30c861d0bb214c452a83c513d60a24164817d011e02640cc81c8878b0afc30c85d914aa175c52e861d0a6216dc2fe826f0c0214ec52c860d0b6a12fc51087850a16060c0508a1914920f140e78c010ba5025651f82bf149e1a844ac8095148d04e651f8a4f14b61a8415f82fd05de297451c881f04e228844ec813910ae1e8c39e8ba498c311ac6624bbb85fe2eec52e4c5381421c22600c63914712eee178827114712e96124830d0675097e167825f068d2bb6167825f06890a461468291067623fc5874a95832a14f40da4a638c0e0a5c3ac8cb494c318140cb8a94948b300428b485b813e2662202c8eb080a030a3f3c2c7068d139618681930576216a26fc4df0b66139239fc7e703eb07d439f8ba4943f015c4a64a1d858a1b2a506c3f70889228e50688a29437066c576436f8c1e18341b740bb81762eea508ca6114c61a745224a0f853e0a6c0944a0d9422283c3478a0c94231a5c3498a1a9147287c508869d143911e64518478988300440294c3f8e0e06d232ac6550cb61c425e3c20913fa219c5e38936987317dc143418f83b6063a616c2a50536072a4bcc1970b021cda0cec5d912f102b6056819c984b064c12281b09817095c6554c058d8e2af25ffc2cf16b92fee34382348a4b1a1c0924049809214941b947518a22063e10d818e8007144410d800288c30ef4233846108d61d42206c5db0192103430c4bf785a618a23b0c5db07861d82576c32d17ed27fe16685f10fae27f23d9c3c3010a0f6a384c5e915da0a3a18ec477063a032438487590f650b962f889fe81bf037c1724beb8bb2186a38ec1690e392f8612f834a8e3b17942f484e10eda1c72062c0a101890ca62f38167065206d21f9c4fd0d120fcc2358b2297bf14440c74bd7829a016a4c6c53713192f1e347893e973b15e4347893a973714e44d74a7d800e2a22533ca890746001a1c4c3890419173653e8a8900e6299a242c485066202d42c785cd08212a5618c809f12a128be5178a94972b19143884b8f8b2216ba1f6c3ed0a112dee2d784f30b592d76190825d06992aae16185450c352a8e1af85069467122c5194a9f80e62b3a517ca9f154201cc5514929945e0dfc49447e783ee1f9a3d2c36718b11d563cc861a8b7324443aa84aa87ab1e7c3cc876d04d213842dc83d48d8f1e943638b44953f01bc0388aaa83eb07d43f34a9780b6240a54aca93152a01d454b4a918d0e240a547c3950af9010e021805a951701bc0348b8e950f09944814a8188ea0c7438449e7871a279a53dcab90d8e1e9461a43998d2a0e6253ac2411339185630a8a7500d201b46204a7597fe01d45eb461598722fac0358c62873318541cc8a0694e305546024a6f95c201b45b64a65961601b4569475384661d4c11a485380920ed4429499d832626224c2c19303a60b0c2ed8984891726742454a4380022c72519cab3158601ac55c40c988ee03224fdc35113f315d428049f7829e0b2c04880d0919f27dc467428381220a0a4fbc9f70a6a150c29f89fa93ef27dc29c853d13f127de4fb854514c928be1bf8b58928b2f1c1d58c749243074c605861487f30fe4211c94500e624821fccba718b6019c5f1419d88460dcc2084199833a0662088c3f9022128ae2c682348e6315a41ce44c382ee24d224ec2d50aba096c0e541998332009a181c15905c2130c1818247093a1cc2513c19b0475288e02683bd1945282e234866c8d932cd45bd81ab168d036617080d902b21b22500c2e1184927a65ac84d3165d27962e08cc88ba328cc1778a428b9717442e5845893af0b1454f44c58b82172c284422b804a057c2e885cb098a08aa4e6c2e1185926360b38b388ae70a9414d81c2899b19642b9866116b911e62b083b9105d044608884cd08f105fe118817e92cb064c12381b6926b0b24547474783361d1a498c54b0a5121ee13782c9055d218e3558774908f0c0417c8a228fcf338466947ad85e20bfc17d8a268f530d4427488328e531a5c39446c780e61b1a3d2c07318a51e560a28bfa8f13013c3f3411797aa045a362c1db13d102be27580ae8bd317a43624369874a0da231dc63b0739124620f84908f0f0ef4290c05d11ee201a278c03309e102be0ae8521015d1c562bb87148b6b16242da47858aea21ea3c1c5c10b1d) (ReplayFast.packedGroup 6 0xbf446a427d8a6208e42f785d502d609f45cd869312bd09f60b5843308721ffc15982fd04fa25dc04287ec974314341258b8b0a6213442d78ba702ee05842118937125e14d425e8ba0974f1c9c37389e6974313442b68395071a08e42ea85ef09c61dc43598ba107361c9c2c84ba191a2247c49185e908721f3a5cdc9b30a6a256a528ca511736253a528c53514a12e2e2688531038e092a5c4c9430a6a25aa5afc8e512d61f844c189b5856e26d2125c4230a620d441a9824b0af22d7c29b8b7f8a7a0e2c4a74b5f8a62009400888550a6a14cc422885d085a04840c58839109221841c983510022008c219843908da21441ed87bb08ba0214609424b884614c4268802500222a3c0c48b5f04962154299885d02421c6c41c82d305f62102125c53106a214dc29d89af02421c6c47282d302c624bc1258c4496bf222429b8830884714c4268816b06a2004400c838d0aee15d42118a3900a62d7c430885d0d1e21942d78b7987f216346554b5f8a620d441a9838b114529760428c06936b02140cc48a38a7614f44ab4423914626d42ab85750aee13441a88019071a32ec52e83510b1a2d040b5835100320e345af89c71122272c211824f0d22016c49b899f029a2ffa5afc53102d60d441a9853916230e2c52d48a389a226d42ab85750aee14340b5839506a200441c68b110b221c9c4518b2b80a6037606e8ba703de2e82588c351002200641c6858d00a6297665583f894b7255c4ad868f12bd26d629884d10b5d252613c88a489a316844a48575136a25242ba85770b42165c0b58a3909a21f3452d8a5d10ea1a7444a4a5d86ae0d54588891712760bec34b88f114ba273a588c35706aa0c0417f868f11a223e449f8a5d8bf633ea52dca5b1121286e50d886094b7271c17f893689a315dc1a983570a4e004400c838d04ba225c65589d3146207a451084d093a70d444e94a499376151452a4a3986ae0d440128011122a17b4283494986a616841ab85970a4e05ac51c89491356292413182610af224cc42c89eb137e150c34f89530866266a524c0110b420d4c1ab85970a4e28e44a4889713560d445478a490e4626ec29f8a558716254a524c88d13560d44012801110b206240b281e9174128e61a88011112e274e5da835118de0d4c0f489d30dea0e2c494887893a70d444e949498b2e16841ca8a49129215f413086f514b628e429e885492931684524857914aa252252dc35106a614d429b8a598716211252ac351004a00441a98189071624a4391894f14a314cc4ab4a498022225a4a4c351149222240f4894894930d441a985350a6614dc1c5895702322112523c0250022048451fc557030928e61a8835309a228e42888c6700ce2fba51cc35118e2019c5fc49eb93d626fa268c35106a62ebc5dc84d1171528c6448888d0a7620c2268c4d1044614443a14a2186a20d4c4944a1b90821a7442e49eb93761a7449949d986ce31a24e9c06717e926d60b5835106a6155c132838b1252257648f89570d3a256a4a4c1e31741222e1a88b2e90e70e4c011814316f121b6066809a8fff238434c88f48d6f0d4c1a8838a82d71adc1d5816a89230e4c1c68491091905ae0b58ace8fbf17dc0c546f580320e34605416b96ee00440b58b4f112e0d4437a8b5e8f9b1f3417882f311291f3643a82f912751e163a4887505ea23423a4c2f105de21b237cc7cf05e21efa181c60d05520ab430582330b2105ae181807516550016002816a86070d445af830307562b3a37ac3a91711189e0658626860703dc37a41d585c205641818251049205ac0ea86f88e6311bc20846f5874e2dfa35bc35116bd1a8e1dd804d08a21cc230fc3bd11ee017402f8bb7022618f42e584d48b6f0f9c1c1835c8b6b013c2268842879f025c236400d8012003420483cf071e0dc22bdc6b717ed14a622789b48a17317425fc21917f110ee304843a88f311e41b04401857a294419d43db93fa026a1e2c507040a14021a6c5790d6a19b216ac2d514350ca631985eb0d461992165c6bb058e0a4e12e8c3c851318e43354279918a1a7446041258d4a1ffa077c0a90662120409280ef097102fe15b85e702ce150c13e83290e3e0a5445b80be84bf0c8c190805e84b3176c30d41c9813e0c3c4a841af858217642a0861a83330f0c062874907b506061908259069905d62d0866c82931d3c37480c08273030468081ae821f1afc09940d3826e015c5e940d181420a3a048c5ed14aa17c451885ef148e17ac52e85c10c3e188c04889d301a628fc18082f7143228e418f82e90692097c4ec812d13d603440b38708812317c451885eb14ba024417e8a3e812317bc52385f11462043c4ec85eb14ba187c3108437149e11742128a490baa03442008b110eb2181c1358091029e288418c827906020a5c50c819317c227aa087c61f0c4617c451885eb14ba034c51f832302920c044a48a1881a717ac52e85f105fa28c2068c09f0146274c2128a4881230484518860906420b4c5fb85c70b8617bc2f68a47012227ac12c819b069a0abc0e280cb025a02740b0870913a5024652a8a31034e059c0488b39030e095461e40918a6e14a452c408f94b628fc047809114ba029e23486b9134102662bd87cc812b04ec0604091857e1a7417e82f3146228e404889d3012a27ac16483fd02ee025c6768a470b82)) (q (ReplayFast.packedGroup 6 0x2f1c49b8b9d11f21a6c136862f125606e419884811772121446b857f0b26249c49983c918d20fec63b41b986a200641c6805b125906ce0dc828d03652f86650816302ca23925ddc4d117430d445a04aad8aa615444ae442389a20d442118b4092db24c44e78699134524c634f8693134d13ce34f86a1138d136e5d089c70d42268a211c25101b90906012801109e6062a06ec4d102d624c406e84230482136c4b684290ab61c7638e885092db2ab44b6855b10912ab601289fd09e6156c2bc89fe92db156c1a88011004620e438e8851086e1eec04d8085066e303238ec69911be219226dc42301ba237c5dd824108460374498823909a215b40b5839306ae007c1c6835314ce164c2bc87eb09b621744d788911376272c2ae84bd0d32255c4cf896d099a2f841b3898b083e104c3f489730e3a23b454e863905e2244a4b6c35106a6183c55683671315136e15f8697136e270c2ec84bd12da136a5ddc5750845090621180dd048224c411c816b1082156c46f89370ada0d5c1a9893f0d2a15d42ae84bb125624bc48f89330bb212f426d876b0e6a34ac3cc8bba97a70b145f54bbb8bb2186c14682c511a61f3c1b3841f124d108e06e8241126208e42b6816b06ae0d4c5e98a8f0ab6164c2aa855d097625744f58423126e2e74497893b1772295c2ef84bd0d36202423784db12561dac23e8cdf124e0d9c0518cb4884705ac4988bd30ab62a3c2118bbb17df272c34989c68847134406e8bd31262164c2114be186a20d4c19b8c5897a703741208931047215b40b5835706a621044308a1b0d661a7c645885110b2164c2ac855112aa295c42288550fea11bc23e85df097a213426d836701461dac66f8cb481bb090449884d102d60d4400c838d01ba210441a8be110c21acc34f88510b2625545e94be182d61344498824101ba21045f080250af215d441889ff05f620e25f0c83510820d4400c838d14362174350869710a22194353859317a701842854b9d926e2e7449f4bbb8d3a1a5c2bc89ce977305ac49d89370d1e1a6c49f895512550376120893109a205ac1a880dd0b26156c4a4849b0a152cae1a88019071a2294655850b8a16088c10d8be281bb2cac0b584d11262090406e8011176f15e402940dd86a2082c06e855b151e21d444889350d2e2264433878510e12cae2688011165608240294bb5866e0ce46194b2b8936240a120c93109a20e541c9835504820b3c5958347187a0aa41518325063e126c32284e70ae62c8c4814a8f8aaa2a3a595c241059e13441a384d100320e34190832300c215e41c8c01100a6240a120c93109a20d5c1a8802500220d4c1c88b2b0b2615e42ba883110aa062454c883902d231141a382a50a5e0902595c39109a20b1c1a880110af220c45d88b2a872324c411c84d102d60d5c1a988610b262ed442e868f0d36219442883250d0a255431f87f5107a09b41c8829d05620b44163852f0f7620e442c88eb0f2e298411a8834976b24c4268859306a2152c1698859068e30f41cd8241106a21942c08c5c97431a7434f899e96231cd43cc88ea926308e41a88b588937006424d47259252252a314c929123d12fe46288c90d1e2302211c32f1095090642c835100320e341908325064620d443289e700c2160425f423989a214c411c84230c5215e42ba872506ae0d44012801106a626ec4d788910a4e067c2c4885d031223040b2824118891c9631485750af2299c11c853109a20e541ab80250022007c1c6835312621504392860b0c661ed454e818d16222e2e2c3852696230d440088b2b11191c962ba857902d626d434b89871622216439289e70b5d1c96167802500220b2c0c6872496230d5c1a9852b14930a7465b49b586ae0d4c4e1819f10c9261e1ab83531266067c42049318aea05ac1ab83531356149c2958587053a0a944db83470d2e24ba314c423047214c40b5835706a20d4c31489310a4e161c4c38b110a8615144d7498786a614c41ab84d10472108c31489310a4e16241a88577130e2304448824118b2316c1be86b712ad261e1a9853106ae08e421186291262149c2c3816b06a2151458849318a620d441a98a488c53108c11c853109a205ac31489bb13d626fc42c868f0d360b3c4e1899b0723054c1c8462986ae0d4c31485268e330d5c1a989ab033e2152314c35706a6067c2c3885d10c21a3c43244238a6213440b5835706a6108c293819f0a5624c42c38719053a0a9438d8629130e0d1c4da4b798716256a4dac93b108224bc49f85430d22247c219892a930f14c40908011004a062c0b583510d66261c4d988c5048a31140b388f0930f05ac34f8693134e26dc219854301211ace430869310c9108e2988121047223a421185790bd622342bd82fb1265108e2988121047223a40b589bf0bc6108c4e18691133610dc214841d0fca25bc4da8986884708e44df853109a2108c1cd89328847048417e88e88497182c31987108473108c125853104722a3c39186b714a1143649b8533125d08e612584230a1a14c4268816b0af208e429989b30d3a16bc5d3892e8473092c5c581770af22e8411c84e3938e0bf447642399742092c5c581770af2108c11c89b304fb0bf447242398a62092c11c85d5174213442d78b8b02ee08242bc8161084615b41a88019071a14d425e84e30ee21acc5bc827c975f) (ReplayFast.packedGroup 6 0x67e1a881f881df010c33680ee825305442c140ef833e01940b58393004613cc4e389a30d2e273c09487b30f9a134c3ef82030a6a040408288670fda03bc07247df86a22ed23e6c161138e0d5c1a9817702f612ec47889b313d6177429984bd162213823d9c04306a22d6c0f588948f170cbc2c6878384b6212a3b9c16b138e1a5c4e7806506ae00940088355031206142fd8cfb0e4f1f3448b471b92aa20a2094c04306a20044094862f8c5e2252310c5fb0a1104a60b589c70d2e273c27989a300320e34054826102520cbc2c6819b12aa016c11d412982d602a413c826106a209245a040a982d6271c34b89cf09e6268c02186210fda0544324871b04f2160c414833101521204094471b84ae1332324c019071a016c655858d12a918860b5806509a614d61a8813b1635134e43084f313460d4400c838d0a69109627989a306a200641c682830fda1094430813b09a614d60a3882900b6094456d80571682095c4a444d386a22c6a212c35107fa098410a80f31769067e393871b033227f40cc88f10c92067c09943db810a0d9c608419f80861dac4d983510022008c2f78977033e1fb43b983db010a305c26986211829067e1ab835106a6188421c8425033e256c4c789bf0a6a2762324c8f100861dac4d985e706a221840b38c4f0c9205ac1c98351071a10dc4d18425092e12846288c3102861222324c35106aa1fb43b984170bde0fdc4c78083014219223b9c7ed06a20044011897707b629723b5c35706a21daa0ccc04306ae0d440cc874d8bda1c7e2a8850083330584012801113660664478818b0bce1dcc4d1842912ee10dc3f685e90e3e1d3420e87b3131d1dce0b5835706a20d4c34c89cf0ab604cc25d82610b8217bc4df8863118a1dcc21c842512b62e6c4ec898e8ee725dc47883510022008c3f6809b010a0924606419982c204840bb82e50f16218404180970fda0aec4bb85e50332268c09f85590a96256c4df80c11a022a520ccc7ed083a06644c7471b804a004438d8773031a083c0c447738aa2291a3b5c5ed0a111c6e393889500861c6a393c0430cd91c6e1a880110c5f014c0f64583826a21ba295c09f080b0214202450b804a00442f987de8937004400c878d00a628ca032c06501ba019424d834a899b16342d6449b80320e341cdc25d05a332ac5194241995628cc06ec0110fa2014a032c06500860374169854b0482098c1cd8c3d13ce16b2120c06501ba156c2a8804306a200940088915188227fc120883117c2222a0f9c4cd157d03761688c41008605ac1a8850b0936037412e83210e4e30f41638bb103e6224444286950a56163444c450b85a23104032804302d60d44285825d0b360cf4120889110d214ac442814d0ff2015c56d452b8d2a1a6c44c81251129142e1688c4106a20fe2168c04304c60b4433684f581ee084226fc09f0e110b461318065008605ac1a8802500220d540a981b9064a1b9c1a387e705a2084407980f7041a062c2a984f5141912fe240861283f3010c0b58b5b0c962d520f6c1ed16b507ce0fc81f280cb010c0b5835100222d6c032826300a6090425f82d30e36193444a44bf86a20194008826300a6097400c838d1956010c12083c1097e224451884df1132139e1ab83531715137e021806504c600440298351048205ac3478695112a282c442406586a22d6402185a900ca163461e82d309a212fc1ab8353149214ac1a88211048228c2268c34b02d603dc091866d03710196021835116b600641c68cab0696010c0b5835116822b6c3268065157e03dc0a2866d1052015c46244bf86ae0d4c0cf8ba704ca16a2120c1eb0ee508e6430895b13663494478404384720d440218b58837306e412089a70d1e268a120c6950d36273a0dcc9c713961a444cf40dd80320e345eb40438372137c2c9804309a205ac1a880dd058e0d1c61e83250936142c25f40dd808606e4533858301ba0e541c9835505520c9418f864509cd037631785830aee03740d3824109a2010c524859317760d4411d850b111607bc434462f89a2010c52485930c5d160e06e81a70482164c268804314922eec2c1862f9856126a2c1c351046e142c45c889d02ce31340368bda899b01cc5a941b98b26299c0218bbb01ba069c268816b07260d4400f838d0af215d40dc8a9917c22aa46268c55099a0d2c5248c4f093e00640ee821b110a21a40a683210ea5137e2c98043177613441a882d309be15e461e849b0a16077443444df8c12299c26f86210e21137e02184d105a60e541c9839b0b060d1a211c24d10e906e601280111721010e2118bbb0086077443a404389a2010c1058423177603740dc8247114906e611c81610ada108c0dc8183125e137c3b58d2b01ba134414689330cc615fc2d784230372060c49780dd047205842b684df0ed634ac49989950e6a1e643b887070af224ec2ef862f126e0b0c30d462f8ab2247c1b38919124e0b04479428d86ae0d4c2c487ea837303740d3802500222b9402184d10415010e104842301ba08e4268816b07260d4401185791276010c46889fd178e06e449b8b9d11f21a6c495828d01da0394145833109021e0a146c2e11851010e2bb892f0af224ec104838d02ce2ce42c98b2b05ee08dc47c8bf101be010a0dcc4230af224ec2bb892f0bbe082406e823909a205ac1a8835313fa))))) (q (q (q (ReplayFast.packedGroup 6 0x10a4279858311720d6c45644f3903a0d6c408437b80320e3403088a90b062032098c019071a01841a9837b0f861ff40988469963a0de458f437b86a6160c12487b70fea107409d881514ee29cc58e80a106f613921bfc381086600641c680610666010c1a984f308d21fe443c837f0492015c1338ad889e70d5c1aa88c905fa0bcc44e88a10be233ea234c381086600640a8812d071a01840218353061a11a440687b7083a0dfc15e8249102a2b8c3fa860701421b7c0c989511a060dec541437f8ab60dfa234c38108660544021816b06a6092402b84690fe2257c04f8a6d15b229ac56e826106f61394359446980ae10cc021886705e611a2271c35706a6254c25d884488d30d4c47e83d595ba0de456f438182d61a74179891310ce03ba198c19102d60d5c1a9852f13d6065c0ca894914360cbc3c1427986621eaa0dec04312ce15441ad8996833f17f41fb419992da24fc49d8691125505ee2fb824a824b13cc3cd40ef97de1a7434b89ce8153182c319806594ce1c42021c065008605ac1a88025002203bc09280a903320f540bd819f08d213cc305863314ce1c44381850b031a06f427a419f8a6205841a880250022136c5ad846704f2286c0c5854713d606540cf869d12ee176c19b898884f314c41ab83530aaa12ec4f582790e6a1e64271869d11d623c213cc2790d3a25dc4d984bd0bb6138213cc9af138e177c3e6417b87aa0664092804306ae0d441c085010be6138c021835102d60664032838106ae14042f981250b82175405481610d3a1a5c3d989cf02f6139c3ba8a1b13d609e4128853b133913d627a8bb4870302a400883d5004a062c0c68043070110961ab835117310f561ea804306a205ac0cc80ef024a14d45ad80a902fa05dc3d9869d135e15bc44843d580860d440b5819901de049429a8b5b01520f540c1864d0ee50f5601280110312136c1a884b5176a080c2f1419981520494021816b06a20094008842516b624541ea83290c9a06622d6c35706a21d321eac5ad024a05ac01280a9084a004448a80a707aa06622d6c025015210940088915024a03bc021816b06a224c40cc85eb0b5a062c17280f501f22ed42f1c6f5146516b61ab83510e3d1096054812501de05ac1c983510232083c09982130bde098423684b51769084e0128011147e0632054c0a913fa02a409280ef00ca010c0b583510022084c34e8535084a18ba29ac53502d5084e054812501de010c0b582130a6b11a42fb888709e5084e0b5804306a2067c5ad40a9808605ac1a882130a6a2d6c0cf82130152132429a80ef02d6049426d84670bfe0d5c1aa869d0d2e23c44e78cfb05de245a29ac16b024a084c07784690152010c1a885350d4223b42d6816702d2126c4488261042a03dc5da45ad89e60d4419c82ef1862244c075879c8a6b299c0b584f30c1618cc38885d511be23844cf88b50a6a21440b38541048a267229ac8df116a299c30586330e221754021835706a612ec4cd819706ae0d4c25d899b0a660acc30d87971a56241c17d857f110a09842d644f389e6269c34b899e89e71a8434c89ca89372144350885c87b7214434c88648427084c2f580ef08d20494021816b07b6173c33243db8bd6182438883290c721ffc177890907af1a6448d421381521324092816b0a6a23c415985e707ae256c10988610472059c2a1854b137e065425e84e10ee21c1c19b81b08427084c07743d781de0e4c216843308d90f5602184f28427010c1c9855b026617bc23684b50b62169c130849a815304940778065008605ac1ab83510022008c1a9821301520f543b589b311ca215434f89970976119c219841d135610dc4b5894f13061f8404d83da87ab0d4450d83d513661a744d743d58aaa0d3a109c35706a211a41098c57132e1a844d742138ed6265c34c8329136d02a609280ef02d602a44d988e50d3a1a7c2f189af132e119c20e843716bd02a6021816b06a21dac5ad80a9033f19344e340a982d6010c092876b034e1a7447880a905f62252092c065008605ac1ab8351033e049428484c5069e1dac2f985fb0a6224dc49d88d10d1e155415c88eb127e21043cf8775191e25944524125833e03bc22d806502d60d5c1a9892f0a6a24ec234846b1256248c2f28213108212ec08c8933126e143434a893f11be22941eb819711a223ac3cb83d51a5605a439b88750afe09842b9812484270194497806501de14d449d846b12461794234892b033e116c1eb88d102ce084c49b85410e95084e0cf80650a6a24ec077846912560f5c4688167008617ac332863911f21e141a8821301e228021ebc065008605ac2fb89fd0cca24dc3198695127d067e032804302d60d441eb819f12751f3625e84e087af1f34077845b00ca11a4235892b124601944978161004a00441eb87df126e1c8c64447df8bca0194021816b0d2a24fc31984e70cca24cc2fb853311a21d2e1ea88ea87af019449785e502c2010c0b5853107ae24dc34a893f07aa18cc47586650bee23421ebc531125e17940b08025002204642a5818b12660b9425e808309c21d2c1eb47cd81de0194021816b06ae0d443e684690be6199449585010c6624fc34a8551126d1f36032893b0a6b010c0b584f386a2067e3268b5a81df019402180ef033e19b449d40ef833e03ba269c367083a260a0fcc55b038d) (q (ReplayFast.packedGroup 6 0x1fb20fcc395071a07e4132819b171d07e614e802500320a4c0d241b1821e271c47885dd00860d5c1a8835309760a340d88861118a151c0c98247121a2de20d8c35706a612ec43088f1004a00444d9818b06b615040b3895b0a9a2ce20ccc10f138e17740ca853b00c224ec0b5866f0372308c11f8122827f018449d80850fda05441a5410f8cde05ac1c98011071a008c087813f087210cc2ac842d0fda10844d1812112ee11b44c7848711e2026c23880a1010a0adc3998c190eb61284648413f86fe043c4d9866f00860e4c1c6835312b60d6c11c897703f2152c20b89a3137e263c243847106ce2d8a087c37f14ce04fc337816b0d22043c4cb83d5086e0dfc4728433129e10a44b5801100460d4c3f0809b010a06642a589ab09a62bca0ccc42912d61f84042894f06a20d4c68b410f8c5a05ac348813f05a619bc301804307260d44008838d0046177c08784390866156421687dd084204844b3846d12fe121c470809b078602140cc8c1d183619c423b864b07a6308440c85970f29043e0b58691027e19bc3018393071a0d4c0d8827503f2259c21885ef082e1f745fb810f12fe121c2a588510142266c1608367032a26545418b630ef219d439641f994ce04fc33783d508522364147816102d2059c43e884904c607e2147c429083a258c1bf828f10920994091428f91b200940088353034e062c5988d2506ce152c4b74275929610a44a141b182d61a44533813f05a619bc021835b12960a3c298854b0ab6254c42283d511aa06c420e89468363059c15a819502d61a44021835b12960e04383827503621f4c11f8a7087ab18241ca83930be21c44322831f11c50e063bc8979052622a2147c04306b6177c0b58437024210743e988d5128e021413a874f0c9e25f213ac04306b61ba418080d110f204b43e8419984d6135c26585bd0bd104fe3378061008605ac0cc8429124604c61bf8433125e03be1ad891e80c3010c0b5833300c219bc349819901de10cc214837f12b625dc1ad89b280c30ccc0b58131139e04fc4e38061136609d4298853309ce27aa13ac131139e05ac09f8333138e0afc03089b30bb209d41228d2b0f2e186a13ac131139e05ac09f84db0666271c15f8061136609d44ae841b131e17643008955065620a448b830f04da028c3f1816b06ae0d4c0c884030a5e286c4f5855d032e16bc12d894884eb271c021816b0a7e0d6c4bb89810f2e1e8c6958cdf048a2554414832b122e09d4209898e84eb1804051899902d60d5c1a981910a5e27ac0cb8367129232d42378a56848b15fc2c68587129227ac0cb873680c301840b58333027e04c44e784e513d6136c4e382bf051e0e0450d840312ba0cbc2c6877504ea255431f846f08fa20a448b898f061e09b41b380a314c501860b58333027e04c44e784e513d6136c4e382bf051e0e0450d840312ba151400c838d129209140db84f50afe2554414806107a913d638387a30dfe34ac28b85b30c350f56021835300ae0f52272c54709cd100e0ca819313d60a344a4438182d60d5c1a984bb13d60e040cb878b12910e064e3816b12ba0d5c1a984bb13d61394201838112ed100e29c85db0c361e5c6958cdf083e263c1b3851b080615fc38d44e5938e05ac4ae835706a612ec4f585390c021fb41c0897704b21e8c220835308fa1214309882910b6245a1c0c55506ae0d441aa85f9198233ec2bb8726851f0d441a98553071504fe1bf81311366010c09f89a30866256c1ad842912ed04fe09889cf079226fc4d9804306ae0d54147855b0ab221844ad835b12ee10c42f787ed19f604fc1c08916851f04c44e783c9137e181409088f104d60acc11c895b085a25dc25f8133084210e42e0898f0fda218c050813f118a0a3c1868197193912fe47889b3004a0044430818b131908e609089b300860094008837706b625dc2f78133031608e21e4c54b09cd0e060ca8605061609b421887ed057a105c4c780a1193a2b8a0dec5ef070104c60b5869f026206f44b687750c7e0bcc4844381859a025c14341bd82620e04021842906fe10cc146820f083a0cbc2c6877512aa09d42e0862b0c7e11bc21b8133037a13cc18784bf109225bc3ea89630792240225fc35b10aa26ac3f0898312160f2615d819501420d9c1368a62837b21144a1894f0fa6251c47e8953057606542f080a10c0e0f0c136830b12e904c61c08043026206f421484f5079210cc1bf820e8793010c20e84bf12aa09e4315843708660dfc2bf84e5108a250c4a7894711fa161c2f083c304da0f244a944e58b0e155c1ad88b910aa26ac3f0898312160914302853d09c9155e456884912de1f545c489631202091430284e58142139227ac0430aae10cc10782790b8204ca107c95f136e0d6c4bd41bd82d61a7c1a9896d116a12144bf820f02d625b442884f50576064c12285310a9615442ac899b132e252c1b38ce511a504c61c0816b0d3e04c44b688b51032178c42881bd09eb18bc4cb837f89ea0dfa0dec24502d625b41ab83550a62152c2ac899b129618140de84310bde1f7467d809f1212139613684e48c5f1324428802500220484273818b11c226344cd45e382d61a7c107c20f05fa2382098c2ff02610dfe2ab8551147104c61c0843306fe04c227ac5770b5904c6021837b09ea10dc09844f580320e3403080430aae) (ReplayFast.packedGroup 6 0x7e617f8846838b14fc5e941bd8d222a020dcc5db155506d60cd849c836317ac2bd4049876a01220d4c3250d51028e32380a2833f078c1ac41998dd622ea0c0c12d035102ae05180aa82ab0eac56540ab86a20d4c2cd892916f1028e05180ab02970d2c00c838d02930974120413f832a2432077cbe110aa20e40b48830817f064c0ca88bc8147043c030804306ae0d5449f80ef11a2028c1bf892f017e0d6c49185ef19f6052205fc061014604fc49581330f9e03bc1c9891f085a11b409e80be827f028c03081318852248c09880428147018407788d1021e24fc05186130291028e030816b126e1a6c49580ef11a20ae4135810f127e11bc23e8481124e20240a480a300c224dc300816b021e24fc1ab83550c7e33ec19587750afe161c4a489eb0632065c36e8297087a1d644838733125e17e449140ef80c205ac07789370bae1a6c4958061126e05ac087893f0296248c09f895d0836249c0aa85c10bf609e449788090146066427389eb086a14343e782c5030209620ccc061126e05ac087893f0a62157450d82c30c360606340879708de34ac122868282ab24dc4ae841b124e1804137860b06ae0d543888cfb0c5623e413686b70a622ab42ae854d125e286c4f584bd05861d843aa413f80c2052c491893702d6043c49f804306ae00441bb835b027e24bc27385fb154627ac0b0818302fa14e443a8a1b14ea100c45289890b1a08fc5bd414b86a20d5404b8467033d04fe030893702d609bc087893f0c16010c1ab835506b624bc2fd85550e2233ec50d88f915561e7c647813f0a1e1f3a09fc16b0aaa286c2018061126e0b0c298860106a21b2c0da880902c22ee42c984c481df018405bc12100860dfc2ac81bd01de24ba055c061016e02ac1bf892f008604fc09081bd0ab203be0778922827f018405580b7027e24ac099812d11a2052c05f413386fe24bc021843112460d6c21c891e817f23441bf892f0086004401187cf017e248c04d845d06b6021448f85590842306c49384d718a502fe1bf892f06a20d542f7842d07ee04cc48f8083017e21020a5c061016e043c49f80eb0f3a052617b88f8827f018405b80ab083a249c25a8019071a051c02d8151085205ac0088023029203cc04d81211206168409f41498852248c0a887cf07861784096816b05ca2344042864f02920f6205bc1530156043c05b82a3064a0c7c0a6891b0be20bdc47a40b7816e02ac1698346827f193c3268b7c816f299c19e80ab05a618240878393004a004400c802306fe098c12e8265188227fc0a78145027e0f2443381a501ca0abc05b8417013611b4081413f91320c0447a40ab82d604fc34d814b0156098c0a981b9110a219c17c8908815705ac09f869b00c224ac0a38061027e05ac34d892b02aa1f3c0c088f904da0b14087893f029608fc300812d1012027c18a80ab06620c5404f826d058a180414b88b7033102ae2bf858d0b0e25244f58057015506060878061030224fa0aac16b027e1a6c03081511255052e0b5813f0d36043c0308155127e24ac0a581818962184a0a5c16b027e1a6c03081551256043c49f8601025a0d4c47c826d03022ee4242814b0b1a161c49387cf129227ac05082c50626065c296418180c2055447c816b027e1a6c495812d101205440c087ce83330b140634181813e0b143008299013e0c54136810f00c224fc0b58951066216342c3894914c227aa0aac16b027e1a6c1c98019071a008c0aa81530372051440c805b01ca271448488b500ae06041708bce8303091c373885082ab054c0b58867037104fe0878061126e272c192813f058e0d1c0308937027e0e4c00c838d02a61ab40a2899f12e611b4412805b04ba1174460805715c104fe030893711da06044768061126e043c4e5816b0c9e0bdc373891310ba18fc3ce877501d623041238b46821f01840b5866f021e06e409f868f126e05540a9816b0d1e23b41a5818184c60c044484155821e01840b5813f0d1e24dc33781b902a60554489812304c60be44484155858e0c7c1a4413f82d6043c33781b900c224ec0a9816b021e19bc0dc8061127604fc1638b5d118a238c091831f04c6245c0e78894829b0e541c982a9063e2e5209fc10f138e018449d816b0cde06e41ab835311e20ae40aa82cf097626fc09f85310aaa15744d98a5b13021e5c6958979118a054c0c0413f821e271c0b5866f06ae0d4c0aa84bb137e06e409f8977084e296c29c80611276099416788f10bba0ae4135814d0322072a0aac13f12ee043c4e388f10bba0ae40b5866f03720d4c4308155084e296c2a284130c36263c3cf880b191e26fc146896511890556430813f12ee043c478816b0cde06e40aa842710c226cc29889c70572296c2af8981051a1e7c4628c8f12c90556298813f12ee043c4e388f10bba0ae4135816b0cde06e42a38553137e296c0ca814d8c0610ac209861b0fda263c3cb80a106ce34ac4a886730a3504fe47881b1137e04fc0a6819910c105360b5810f0cde010c2aa855d13660d6c52d413f836223c4030893b0cde04fc0fc814c827f06c44df88f1021e271c0b5866f03720d4443084bf0a76065409f816102c60d3c2bb8894827f23c415c85dd0c361e6457d8861131226c411f813e829b018449d816b021e19bc0dc82cf04ca07140b0834b025a05340aa882909be))) (q (q (ReplayFast.packedGroup 6 0x166413e8285024e1abc3fe88b5026a0efc254846f05e613bc4504285846e232213ec08f035a09240dd80610b3202ac1aa835314a611bc11b87fd08ee22c4208829f13a109ce03085990aba08dc454408f83da06b40dd80610b32167c34685550ab6157429881a701560d4413984e312b6255c4a78605034a0afc25e86170f2e1e8c39e827d028204d409d894b101a1f4c357842b050a0954047894300d6251c31683c315361e3a142cc5b09b2319213ec2bf05262e941848a27115109ce0558353168606b40dd80610b32167c346855b0a620d5c1a984bb015609cc4df89bb034a0afc30b87a30e7a09f411b88bc84fb26ec15f89bf00c21a345d282fd027623a414187e484e70d44055827306ce018434685550ab614c413e830d050a015c12a8825051e0a4e15f833b0e7623bc30b85d70bb226ca147c141026a04ec40c841f0f6d0a16186868d1316263c4c185d7057e185c3cb87a31a561cf44bc833b13260504357897e84fb01842cc80ab04fa263c458819b04760c9c179890484fb06ec03085990d1a156c29880ab04aa15cc51388c1118a1ff42eb82bf061e04d430b825d91fe0cea0d6c0610b3e02ac0d6825c84f3066c2b9823a84e72f8c1bc8be684ab01841aa835304a909761a88c1f168106b62ae891f06ae0d4c25d893300c2167c2ad835500320e340d68c1f00b608741b3892704ab02d420884af17d908761a8835316a106b62aa892f06ae0d4c25d8933097a157448f855b126e01842cc868d0a6202ac0d6892706ce24443cb8d2b19be145428c821d03220a544528cb5024e08ec196893f08ee20220d6c55d123e0d5c1a984bb1266156c49b8555125e06ec03085990b3e14c405583510ae609543e78bd30f2e34ac51388a512f224fc357892b077e06b212ac93b0726106420f846d124624ac22e8a6e83db06ec030859f03d907fe0368ad683db0d4460f8b2e83a708dc46041bf84922e94623806b17b106ee03085990d1a15542ad853106ae0d4c25d80ab037606fc0bb81d303da07fc12a89bf138e23c444d82ef0f2e08dc48b8d2b118a219c4bc89ce84ab177c17e88e911da0afc30b82370f2e22741798d2b12f2233443388f483ff018434680ab127624dc49988d111360bdc3cb823711f234ac452886712f224fa0f6c0ab00320e345fd8caa83a726cc13e892e837f06fc0b080610b3e15542ad855d0a620d5c1a984bb14ce02ac1a8801100320e340298903183e32ac02d8b5b0e8e07b44d5894f111224bc0e9898283db018434681ed111a224444a8875097a175c15f896909c107b61a883530ade24ec4df895b131e074e12787a4815702ac13280610b4a02ac132826106a20d4c1c5892910f2247c17f895a836f0d441a9838b125221e44a781ed075607fa030c061014624ea05fc0a3021e273a055c0ab0146169405f41a586ae0d442ea85df0bae14244d7409f834a308c04f8824834b308c4cf87e9104a04dc6814165900a0bdc400414d8276028468140c7814204ec06340bf817e037e1a883531252296205fc0ab0146168c0a68351017e05841a780ab06a61bd4131825712520e2c4a7891f1152253402b880d01be0bcc47e415586a20d4c1c5834f1252253c0aa8c8516b105361a880bf02c20d3c09cc35106a624a41c5894f02ca21e205fc139039a02ac051835706a2168c05f842519822ec437a814d02aa19440d28bb318d6019c5f941a587562b120aac35102aa2d6a0a6c39310d502fe0a6835306ae02ac051859d0a4e04e4346823f004a00440c48257017e06944d589af0bae09720d2c35306ae02ac051859d0a4e04e401280110312095c05f814d047e0d442ef80cd12520e2c4c48956829b0d4c1ab80ab0146167429385a3027207341c98351004a004435e86bf0d5616b40c58189059a17c412b8287079e053406689d3128a19441d58bc8829b028c3468997125e26dc4d588b902820aec18d8ba50b020a1209cc0ab01460d5c1a88353167203342ce85a30a4e0d3c5bf89aa819b14dc2a1835706a20d4c2ce852714a902ae1ab835310c206dc4d980cd0272053459c8537137e149c2ce80aa829b03340db89b3034a271c0a68860827303340db89b3034a271c4308139029b059c4fe88f0827306944e38559019a0d441a9895b115e2cc2066c1b7034a271c4308025002205840c58189137a0b342f8828703a6020c11f862500c224ec12a814d0692231409680cd032604e43f641d3834a271c01281b70022062c0c4816113662184090868d047e0d5c1a9859d0d7a1afc12b8527134624ec46280bf137e0c340a085370e0106de0d289c706ae0d442f681b703a60f1428085a3148d074e0d28551138d06de0d289c70bda0d5c1a883ec834b21840db81a503a623140c9868d047e0d5c1a883530b3a168c2d289c10a020d3c4df85d502c2097629d892083a706940db8351004a00442d182570b4a10940c2834e834b018449d825d00c224ec08789cf064a182c0db88610586180411f835706a2009400c88c50156064c1958685122e1704136831307da098c2728161176206944df8b6b0a7602743ab81d2836f218411f89b3036e23140c9819c836f21840db8195051a26fa0dbc9b310c21504139868d161e1e7c64782c3047e06da139c06104ba24ea12cc32f14550536192814c848b1abc32442418bb625f211cc27307e5) (ReplayFast.packedGroup 6 0x42e13e84750fe902fe4cb899f11c217640d240ab84a2050461b40a3935e14ec4d5408f80ae2fa2030c08f01560834030810b014602fc4308247099a2312085c20d011e0d441a9810b0a62037c1c5892904a2091c48f88a90d7e0a3445189528217023c0c1810b10b207cc047820d051a0e3400c8cab10c20184055824c8217023c0c1886100c208340558351021606f4126c9030ca20962085c38d0032016c055808f041a01840c1886102160d440de80df183e1664312827910821ac4432827d16ae230c1268b5284fb11bc2388191109909e6430868d04f20504430885d0bae0afc30b87a10ece1944253427988de0644426847110ca13bc179883c82171a341a8835506a6214435e86c10d5e217442088650bae092415f862d0622185c41a8797047a294c33b846f0afe1474208884d183e042c302835106a6319c557851307f61e3a0c1c20d04a21a340c1893b0d621b0435f81f3139e268c4e382c304f2187413e87a100ea1d9c1d684a684fb060c106825112761ac44e786c1134609e435f89c7058607cc346861d0f421d9c1d684a284f311bc23a8471105206444c7427386a20d4c1c586288307083403081f30ca2060c12ccc1f06a22d545a9825581ee093603a8b1a83e701841a881bd983e2d6a0c1c061041a0d4460f81f280c3083404780ab06ae0d441a9856d00c21a342cf859501be0e2c494852704a209344a9895b123e21e435886c10d7e15dc4af894b12ae233c4a785d7161e12f43cb879f047a1db40de84dd101a059c0c188d480c315b404780ab0146018405f8861064a09341238895118a1f9c2bb828d11e226cc4df82b502ce179c29b84bd032a137461f8770841b083404780ab06a20d4c11d825904aa028c03080bf12b60c941c5854d0aa6156429889bf1366271c0ca87e70bb223c40b3898884ab0834055823b06ae0d441a9859f0b2a0e2c293825512a5096643080df0b3e028a12acb49168614445a6423b86a20d4c66d420d81562d2c1d4820c846f064421f4183858e1e52087c10f1631049e0c18126844b1f5409d8922843b267c4ce88b4841b02ac5d041ed8bba06920e9c8c1126e160c41241c386ae0d442838cbb0a0106fe5b981bb80da2b9a093c35706a21882087c06b15b1023e087812712b60d4c0478351125105de14f8176835b24ac45a85831031069615c82ed10ad06461aa8353016a104208ac393071a045424641778556072a09ec2c5057a24da093c08f06a60d441c5812702ee02ac0478a21123e19bc09e82c9175d05de055808f024e19bc167813c82cb294438c89530a7e26ea09ec35706a612ec1ca8019071a071c0e5819b195616444818cbb0b55049e051808f06a20d4c09386b10279049e0b280a3011e0d4c0d380ab06a2049c09681770d561abc35b819102821c920c8c987126e247c29c861482ef04b40d3835106a624fc4da81410c2a269c35e89cb0a720e2c4af412782ca023c093835106a604f635b813c824f023c1a883530716049c05186ab0d1a023c0d380ab06a200441a989291206138c48f88a912ae014c124830d0f7229441494165811e02ac00c838d1956066c087825906a20d4c09ec92912bd043e04786b681a7034c09d813d1255034e3e781410fb9023e047810f01a6157416780ab02ca240c18f834501460d441aa80f301ee03a40a788e70b820fdc3d74165821e028c2cf80ab0321043e04780d30aaa156c298835706a612ec05589bf138e26cc087868d0b321ac44e789110f2e34ac4bc88c503362fc2069c08f06ae0d4c25d80d30b322e9a069c1a50aba023c16785550ab614c41ab83530976299c087868d0d821ac40d680d3137e271c4d98917134624443cb8d2b047a25e45038a03118a11c44148747131d034e298855d0ab6155404782cf034a043c36086b1035a1a3405580d302ca242c489890912221e5c11e81bd0f2a20120b2c603067e0d5c1a984bb059e00641c682f70f2a053c02d8a27120603cc1fe8165113a23b447487c7032e175c50e40d3811e1b042cf81a50aba0b3c0558019071a0d1419183210d0e08340bb816503760bdc46a889d01a623820ddc8fd12122284069c3bf01a506b64e789cb12be246c4db89a7077e06b45768019071a0c8c1908687105a034c46441ad8d1a04b42dc845d05ee25ec35688f4821f023c051810f0dce273a0d2c0ab151e0e440c8c019071a32ac343884b0b32307c021408f8aaa156c29880ab002200641c680610d1a167c2cc81bb011e014c39f8889112221d42ec82bf0c2e1e8c39e819103362fec11b41918022014c1a88019071a32ac43483f9127213640df408f80c216640558019071a023c65586871095023e04781ad037601842cc868d0ab602ac1aa83530492064415982bf057a23b44e388c10fd208940cd812704760a14248897313960a9c4128411063a262a0c8c08f035a092403085990ab602ac0e9808f035a09240dd80610b3202ac0c882791189064605581bb03da06b4047824904e601842cc859f0d1a15542ad853106ae0d4c25d81a50c2e1e5c695823d04fa095414288bd117222c410e84bd06ce19bc52985190d8611bc0c881c3028e283a142c19b0eb908762cf8353117a22e446488b10d5e0d9c45a821d077e136463e427d8a62018434681bb0ab6167c0d286170f421d9c3cb823d015606b4047824904e6)) (q (ReplayFast.packedGroup 6 0x1842fb86d5059224d404b8157187205f41388083030a06940c1824f04920aa42e4809f10d106960d289131216243c0f6c2bf04ba05220d2c2f10df2224443e82bd04ba2be20c2c3110616246a0c1c12d049e0924448887d0f7e21a446d819b0ebe027415740e58426041405f816b00c202a4096835706a2009400880e50bee1b5404b8183031215d428085530f5d060e03085f702d61a9435a8a6706ae0d54676816305420ac432a85d30e7e18ac4488831113222144448235161d0456448889910fa1fe444080ef857e1032072c0a9017e041410980ef030605ac03086a50d6a00641c68103022a039431c82e9152d039608180a90726008c439823701c9060e0548011004621b2077c025002206140b580610d6a023c2fa81830126020c0738157107e090c0b180ef03da06920b1c35706a2058a121c7491199025e04b8182846b0c443cb87a3047a1cf433c82298676094406e41cf80320e341aa8393091a02b415f86190f2e1e8c11e873d03ea073c5d288c8839f0afc1888471039e19ec4b78581115907d65d288b0839f11c4206867b104216043fe410580c2302404780bf02d601841ab835103ea073c2ba85010aaa154c082823b123d073e04780bf02d6073c2cf8272839f02fc0b581f5011e21d40548061004a0044144866b11f2172439f8189031a073c36a88a502ae1d7c0cd8669046507d6047887500c2009400885f30bee196c49788d1031a07d43b1816903ee2e7a05fc08f00c20094008868d017e04943198a9d1342237c205818d02a624bc43a88d1114a05a412181e9173d054e0a982018d42077e47681a585f622420a9c88505f6238205fc0610232018434680bf02a6268408240bf80c217ac3468a6704960dfc05f4105811e108c42040bf80c2023c091868d017e21044978201016e23440b38b2c817f17ac1ab835514ce174c31c868d040226844fe87ff05f602ae3a488708153023c03080bf01521a34533824b024a041419c80610d1a023c533824b024a080408c810507b60dfc0ef8153034a02aa0efc061132e054c0ef42018232009400889a11229077e617816713fa23820d2c49f1869054e12482510e3a20d2082c37f00c204640478025002202dc4688133108224bc0c580d302ce2c5a054c16b0152018453386b502a6077c6048890815302fc054816b034a299c030824b04020d5c1aa81df042604144388639145e174a082c8990622041404182bf00c20e4c16e863100fa1d2436a80970f7e21f446d895901421e5c440823d032211bc33c421398120182106c19112090806030816b011e077c604887483e711bc0c8810a83bf077c5508b970caa080461d41df83be2a4c32a81f7164d02a630880a8834b018404780d301261b5434681f30282248c46881370bb6202413888f9020a020c0d2816104161e120f9c061011e034c36a892b11c204d40d4c81904e2053e1778908817f023c03085d50be617ac2fb8a7b02a6053c346865b020a020c0d48141132e238405f816102d2085444241a9925e23440d2816102d2085443a4153811e24dc0a0899e829f01842f5808f02d6049453d814f067224aa0a7c06100320e3425088df19562a2c5a341498bb214cc30b40a9811e018405481248247182430581248217249c238893e81bb042c432409f80c2199c33585950caa0ab411a408f81ba023c00c838d013e0e6c1a5409f8d760182049c093013d037604780610d760372047c0610022023c02980f70d76268204fc5f50305023e03086bb02d605140a781530246023c2ea85f50be617ac4b387d512d625cc34a897b11be1b9c4568849048e064c2a0809e811f018435d816b14ce05140a981230496023c16c818312ce25ec34a897302320dfc0a48263181105264b3816b12f61a544b980ef042605220c1c35106aa11ac1fb414987260e342468967102225ec23a8b36811f299c030824b0d760e3400c814500b6054c091835706a20094008835301ea26843368575011e063454380ef029216842cb81b11672149c1c588ce82930e3400c8a96811f0e4c1c6848d004a004404b8a990596259c408897b10fa0624456847504ca090c047412380c2009409181a7029217dc16c8a99058e060c07a86bb134219b42ba87d6830705240308a990306073435d834a830700640a48061071a0b2c168414980c21aec00c838d030605241a5418380c200440a2818300a603dc4d04183871a006402d8123034e004403080251206098c0c28183157631e456b4183834e0094008818506ae0d4407785f302c715d4284414b82c20d5c1a888ed02ce058c4d788910be612ca091c14b06ae0d4c25d81830d1a2e9c030818302960834132868d07a2048c2aa85750b51048e53380610496046413282cf0d1a0e4c012801106aa0e341a9834703520a9c19181f3031a27dc091848d0de507ce0f98060841b018408c82650d1a009400885f30bee1b9c0d4818d03e715e426882108353099434682cf0451052e030835706aa052c432860b0c6606a4533858703e6174c42c8d2b0be617ac2fb879710aa217441c853311d507ce2bf86330c160d5c1aa8a6711be161c2e9883510b217cc2f5819710aa241c42e414b83061a3403081f310a2054c0a541bd80860dfc21981bd10a907ce34680430d2a21741bf81b110aa15640dec35b1089060e03086bb02d5) (ReplayFast.packedGroup 6 0x18400c86570cba0192049c01908d6018203ec0610032195c32e835706aa09bc2e982a118721b541f589248033023c030801100fa014c049826f0bee1b5404b84c30496034c04a8019013e0a240c280990fe225ec43282bd04a20cec200873b010623bc17289591395026600c809304de01842fb824b002201f40298095013e0a240c281270daa023c06984c301321f744288909132e0944055829103390266030801100fa014c04985f7012a006404f866b0c5609bc1258289030a049c36a808f01a6130c04b80ad057a026411a890112d621240d780aa815b1f2c3dd825105760cec39c823d1406281c3db846f08e206443ec409980c2004403e8053012617dc04a8019013e19ac315826f04960a240c286d5011e034c26182bd046a256405682510156100404c8912815b0184049801100fa014c261834d10b902ae15e835506a6094419d84010e761ce404186e3047a30e41728ae3140e0a7c398898a80330254030809304de17dc125801100fa1b5404780d300a6130c04b892b00321f3c4918841127e23e416080570f6223bc3718959018224dc04cc08305c9024e047809300c2026449f809f0d4a19b204cc01100fa014c0308579011e024c00c88f911a224ac030866d0d1a015c3d888ef0156215c49b40578c620c5c3378a030cf207cc4044019811e24ac030807d00320e3431c8271103e016c40488a5026e015c56a80e905d5024e030801100fa014c04988e1056602541a6899f0bba18643d1873d05de2424138881f103222d409a8ba4812b0184008807d012a014a049c061002201f40298093012b1a344d0409380c205ac352807d00c2024c04a85c10c5618e40c280ab0d16028c04c8797047a02b417788f50cf2280c23784711002064446e40ad923619e4237847508e2083440240ab80c2004403e834d00a5026630c88570c3a176429881c311c90256049809f00c2318433585d50bd602643458141012a207c0c2833b0e7623bc30c80a2812b1a2c05580950e7502ae19d8ba50622232204ac68b11de1b8c30c897311da1fa40428094814723b41778912813309441248093013e0184630866b0bd6175404c8531088a157441a80dd10ca217440f83991079026604f80610126318433585eb06a20d4c1c584448127027c04c8092813f01840088bb700f90266030801100fa014c1a68099013e0bbc476409f8c7206142e785c902820afc08a87970f4608f439e8ba506760944055409980c2004403e8053069a18e40c2862b02820d5c1aa8019071a0d4c48988cd12360afc42b8797046a08f425d867908de11c4056890481270184008807d00a6023c00c838d0cd602642f5809311da0bbc4898271103e016c0e980e91995024e03085d50b8e16fc0498141057e18643cb87a3047a1cf45d2809f030a0cec12880bf0146240205fc5c70b7e02ae177883911ea227450182d51001028e1c98351071a228441e890b123606d416a88fd100a12341df835b08ea31b204fc2bf0282018404986190f461cf45d2835706a609c440f81cf0ffa12ec6468251106901f604f806106ae0d4c055807d0be617ac05f816b0b3a169435280a2817f069c04780610d1a049446f89a104cd01f6055807d14ce027c030824b017e05d4047816b06a20d4c139838b12521a644af40bf94ce0184125835706a20d4c2ce85a30b4a1ad428080a38a4e02fc06680a2817f0d4c1ab859d0b4a149c1a880e5017e06541c5892912a503960d3802500221bd40c48139167102fe2d285a30d1a08fc047835106a60fc40968273071624a40aa895f02c20472055ca67013e023c03080ab0496037c42083db017d037e53380610496023c1ab835100320e341a9825b023212ec655812502d6168c2d2850113ce0d441a9838b125205944af84e311520f041d58581179502ae04f808f00c20d5c012801106a617cc2f585f7015624bc42088d104c212ec43a818d126605a42868b390b4a05d2055c0610bd6027c055849b017f05ac2d280de815701f403085f70bd6027c13080ab040205aa055c025013e098403085f30bee00440c685a30b4a06da03ec08f00c201f405580d304e21b5448488e1011e0bbc49540ab811e24ac04f80610156238405485d50be617ac4cb80e510a2059c05f40e584c20bec44240bf933e08fc2a082fb043a095c44240a9811e24ac533806106ae0d5412589a7062202a42e98639029d02ae533809f011e01842fb824b0156168c2d0816b02420492055c0610bee023c495809f0cda299c12589a7062208fc1ab835106a61a342ce85a50d6a1404293899f132e07b44cd40a9925608fc1ab83510c1a1824091899b133e05ac15f85a30b4a0cec280873b132e23bc0a4407d811e027c0308019071a016c03e80a9103e06b2054c0610c72023c4958819071a006402d8351004a00440ab86d511c20bec442826104ae26842bc8099031622d42d28a1f132d01f61c9807d1212023c495806102ae1b5417788e0813f02fc0b580a900c20d5c1a98a670d6a1a94082821301ca12ec04f80ab01de06140ef812d057e0cec39d88ef10ae090a08ac09310ae18642ed88d881df023c030839306aa00641c6827102ae123404980ad022a0bec47688f511b2200407788dc8157023c030839306aa00641c680ab04e2055c2468093015a093c08a40ab849e02aa04fc12d011e)))) (q (q (ReplayFast.packedGroup 6 0x19c41ff40258022015c00f816b003201f420e8095004a0214032c7e90d2e1fc2012c3d100ae007c021816b004a0194107835b0d2e255a04ac01f003201841aa83530c661c82042c05714ce007c0b580610be6092c042809392ae1a5c4af408580c2183c533835706aa17cc2e986390046151c2aa853102c6058402b82bd003e05ac00c83530106180c34b885d1376244c09d8251152a065413686ff1a06072404e882508fe1042041c0610be6008c2a3855514ce092c02b89cb10ca270c2ed8251027d019602b82bd07a2299c00f804302d60064030835106a626bc4a7813b0d2e24a410785310d4e092c40e852b00c901f600883d100ae299c00f8043003201841ab835106aa0d4c22086090bd604641bf85d3049606f43158639041e0aec1288603004a04ec03e894f130624a4298854b029a06544d5407d86b6179447e894704da0f0c57186df0dca1e3c64784cb099e06ca012c7d306b61f82008c057003210cc20d843500220af415f87e88023015c00f816b0032018400880250be601944d787e1130609ac09d8697014203444db84050dbe1a9c46f8531103a22e42738a611355009602b801f02d601841ab8351004a1a5c4d785750aa61402012ca6700c2092c0128553136d01962f985f711c9009653380610496008c4db401186a20d4c00885310715004602b801900c201940088085014e0bec3df401180ca020c2f284c900320184012801100fa23b42fb80a718720a2c164818880fb015c533801f02d6018434b861b0f4222dc03e8093132605ec46e4093818e015a03eca6700c21f1c0bd87f080cb179402b8a6700c2019403e861b0f4222dc04a824b0bee237404987c6812b007c0b580570d2e264c3f880938276275a03ec05714ce007c00c806111da262c3f485f70276028412580c313961b7c3708cdf04d21ccc064897d08de209422d81470971019602b801f00c209dc032898b0fd204ec050870902d2052c448885d0af209842ae85b080cb179402b801f02d60064030861b0f321e8413488b705f60ce403280a71101019600f80610482034422d89a10f7d015e00f80430032023c0308131126e015c03285d50bea17cc2fb8923125e23441ad82b9123e106c21a861b124e1f3c3cc80a1010a09a43408405048211bc096845b09710196047801f003204c449b806500fa154c49785d90aba2104161854d1266299c030824b127e015c0b58427083610d430d8923124e1f3c3cb80a11a561a04338866280fb0194047801f003204c449b804300c20d441aa891f00fa21042aa892f06b6248c23283f7082610ac04189270f9e028409e85bb038901f60478065123e01f4499801f003204c449b806106a20d540d382c30abe058c0b08a950e0a1c1c45b87a30372248c23283f7082610ac0418927018a1f3a03ec08f003e0064098893706ae0d4c14684bb0a8e2294420892f048e064c2ec890c80cb023c1394057811e007c00c813100c20d5c1a8853100ae17cc4fc40578a6224dc286892f0a82261a011c06106ae27ea00fc0610d720066047806100ca007c0b586b5126e023c032801f02d601f446885dd0572018400c86570cba24ac22d835706aa299c35285d3127e183c08586190f2e1e8411e876700ae129c47c813704e2202200fc01f011e0194030868d0086299c0118125126e18cc12588df0e0617d42fb88a5125e248c468835b123e024c04a88410a82059c4c2409580ca023c346804300c2299c0118125049617d449183570c661c0c497835b123e17dc468893711be229400f835309761574499850d032e23ac3cb8d2b120e15fc2d34093925e24dc1ab8353047e091c42084bb0aba24cc2d4850d097a065c2bf8a4511d5008e346808f00ca018408c884102661f3c008801f0b5a24bc00c8025004611ac05b892311a2062c04d880e803f00640478061072a0d5c00f838d0cbe05ac0918a670f69019600f8357072a0064047806502460e340308a670f6a024c07b80f106722c0466582e112121a64350891b0652244a049c01f06ae0e5400c808f00ca048c1c68061066e299c3da868d004a00440498095012e14d409286330e0608440c64097803201840128011023216b40c582e501ea301204ac093003e0d5c1ca8019011e0194091838d00c2299c3da868d06aa085404a81530f0a17ac19485d30ffe18e417d88708127007c1ab83950032023c0328123071a018453387b50d1a024c04a8097024a026413081df0f0a219c35089088133018446f808f1709025e00f8357072a0064047806502460e34030833914ce1ed41aa85eb0652174c3ff863905de0f5c054409593fa14d2049c01f06ae0e5400c808f00ca048c1c6806114ce1ed434680250022024c285824b024a16b448a818b0dea0b9407a8a328127007c1ab83950032023c0328123071a018453387b50d1a009400881a704c2046406f85350be60632032c01900c20d5c1aa816b0cba195c53385d308d605ac03e80610c1e1824305806511c2259c4d3897f133e0acc20681a880cb05ac305860f00ca01f400c845b00c2050404982bf022a1e843d187670e7a129c25583bf012a264c0fa8947062206d4114409582822e9423884731192257c41681b504e221940c282510675024e1c9838d0d9e182c30482a90c1e272c4c580a308e2229c0758aa480cb0194049892480cb) (q (ReplayFast.packedGroup 6 0x54401b805f024500de0208597005a05440658365006e017e0a6813a806f032c2c9802d00820ef42cb8151018e2d140938b1f166632cc02f80ff0aee00da02fccb3066a076401980ed01c22bd402f8131042e1c5c12940cb805a0d9403e80750b2e0454020802d02a20d9403e807514fe15b4003809b07422d1a020c02d0082165c02bc13f15bd01061b2807d00ea165c087403d84320b8401e402d805a32ec02b80410fb61c4a020c057024605841de802d1976165c2e6805d11ee02ec403804d0b260d942b084fd044201044174057874a00b465d80570fb615aa02bc02d00ae32ec06e405782c2017447b802d077a01342b680071976164c1b285610b2e13f4110882f0176201c020c0ef0196010430f881300ae055a020c8130081058601681559976039e2cb8902807b077418287410e5d00b60168597007a23dc2c98365038e24a41c580e701d2331c0aa81271a0a27820aac11501e603a408f8133873e2cba08fc39f15e202545834115873e2d02073c59306ca0e2c49481c70416039c09389dd03d207745d540e780ee01cc2b540bb822a2a32016c597007a23dc2c9802d01e6082c0738cc7023e071c09380bb03ba049668289da8177082c5d58c47184e079405d411f807a23dc01680e7198e165c0798593038e082c092807681770b844ed4077874a2af2016c597005a03a465981d9027a00b401e85970ada001c65981d901ee00cc07483bd0ac20134417807701760e8459a40bb817602541d08b0c81770ef457b8aeb03320b843978595060a2bfa03bc0e900ba0ef40268aef165a29fc58281490f0e00ec14f88c3023100b62cb8593007a173405d8077029a2b0c5a28b3315ea07c401640bb877a1584026882f11ee047c0a688270416071c05d812580e62b240998ab705c22aec0f189da8177082c53f84630175047e1058103077a1584026882f0226115c22a805b00120494449811594d201cc53f403d8b2e240c07980e9023e045401e8b3315ea05245328154823f165c48180e901e6047c01e806d160a2cb40a48aee82ab311c6078149184d02fe05f8a9c82a70e9455941518d8e29ec60280751585053e5778073156904f657a802d966600b409e409583b6025208fcad90127047c0498ad7005a2b4208acbdd179a0454016814e8127299456b809315a1053e5ee8be717a2024c5e6414d889a031a0a5c07500f90526016819e82830154519413f968a01a458f413d84f62d140ea8b0a8277031c22582eb151a2a24585809b0b260b840e38127125204e61c589e0826f125c5e241258ac21f042be8595024904d65d685cb08b21714283413383562aea098c6d90df60012041c0bf0106199a094c04f0c8202aa093cb71168a06ac5994125817e199a091c7c516a504661158081804e0f340404065809a15841de882f0d120f1c01c84fd0afa019405f8177185a04641f0411f83de2b5a08ec0c7002214a208cc15d098e148c43d818c822b07745f3410b880e19fa082c64d0ef903be41584270d11039627f803906c6300c45940df87ca1a2206ec39f07422eca069c56501a500ae1f0802a81130e841cf8b54808312dc1de805d11ee032c0204005805a07bc13d800503de09ec04440d187720342069c451015503462288569015503360258447077602aa064cae700022e1a03ec3a500f9028e01e80a28023004435140b3802202ca063c01114450316008816e8187004427b40c1802220ca05fc0110c6902de00888c6815b00440b940ab80220e72054c0111905009e008802680cb00442be863500c9029e24180428147088c3a1409d83c61e9a03ecab900fa114c019809c80fb01f404f40a184462f7a04fcad500da2c6204bc28b13fa0a0c1f4844480fb025c03e878d0012027644b811e812f114c04b847b14f2027404d811e813b0e84590409b8022288c224844b1126021204cc64305d5025e04d8cb3012e2c645948b1d01322c942b683888137025c2b68c1f163502660f0837d0005025e2298cb303b22c645948b1d164e32ec58b875107c62c9204ac02d012709ec0ea408f83c60b7a042c3e70041020e2e2845880fb290c59440658312061c0ae85fd0ba501862fe89b880af0c8414e82c7059e217c3a94043802218f431d858e804b019c5f240238c1e10ea00fc9ad164d00660368adc8023015c533801f02d600640308011004610cc21389730d2e25ec35388df048a092c40888ad0bee160c2588613014e1d2448040238022015c00f80190926023c030835106a6008c214843702320dfc20e8275044a1f54424896b12c624a412885430142152c681819512dd008e0088057003e05ac00c8061004625cc34b897b0d4e237c1228095102222b409484408047015c533801f00860064030835106aa0d4c2fa84650856092c1fb802300ca0094079835106a6333400f83ab0085019602b801f012605aa012c13b08d1008e02b801f00ca05aa008c3d100ae007c021816b003200440128437083e008c03e820f0d2e255c1ad89ae80fb00440308019004a015c35388df00fa05441bd407d8032091403088df0d4e0f4400f80430022009421b841f0046015c1ad84f3025222e2011ca6700c217cc12580230106257a011c0610be6008c2a3855502c6058402b801f02d60d4c34b898b12ae21744dd83c30576094411d8a9506ce166c37f8b6919be) (ReplayFast.packedGroup 6 0x9fc081401b949e29343478a4a801f0ef430986430f220a9411884d48017164c007800b1352030a005c0130b2e002c65d85cc8017165c0078013015e0ed42b08081011a004c00785970016158400d8b2302a1006e00980810091002e01e80130b2e002c0498209013d002e009803d0b2e002c14d82a301260824028400b94ce004c01e8093001e165c2ca85b5076a158425a800b02ee05e40b880f500360f7c095802f004e055c465863d0dd9002e007803d0026024c10480810b2e002c33083e90132011c02b40998c460a042ff400b896a004c04080af0f92210c005801d01ea062c1438877094a055a049c013001e15840408597015e0ed42be8a67011b333c3da40818552023201ec01309f6003c05785610ada02041028a7d013600f2040c081001e0aa400980af09f60a8c3e48843003a002c14d859701ea30b441b4081810202361da8561055a2f544a0859704650206007856d14fa165c009804989f602bc01ec7c9199e210a013c3b500920dbc013402f985a05dc0e58c9503361642013c047113e0aba007c0131976004c01784fb0b2e02bc2b08a67001e026c0468102803701340228081018d003e2cb8595001e027c1a5400f8b2e158404d8597005e299c00984fb015e0ed40468101001e09fc01e400f802602bc01784fb14ce02342ba8577001e006c42180990031003e00980af005e13ec533808d0202165c4818035076a0134022805b0d0e009c05681430166003a02bc0571205023602780ec80af0ed402d8687012500be2cb8057005e040c2cb808d02a1027e0a28056811b044c48140418162009a017c02f002609fc0208a670b2e01461da8561013600f62908902805f165c01783b5002630b442f8a90805f00bc2cb8056805f01042cb80b5120601040a18145028e004c2ca8597076a0114655805d07ba16242c6854f005e00f43de402f809a15e4054808d0d12014404f849906d200ba028cb4f153e014205ac1430026158404d885f12c2240c059c143028a299c1da8cab007e162416d842d07e9027e508872914be1a4c520409b876a2f54181409394ce0ed41b5805d0b122e8a02fc05f0ba228ea02fc05f05fa0bdc51a405f944a0bcc514403d808a00f41fa40578ed2240a028c16d18e500fe02e8806806f0444564402f977e04dc5e04019803224f40fc8a2d05ea28da00cc3330f5a24f2009c013005a2d842c98013007e00642cb8127038e15843c4804b0186210c5858b6f168a00bc56f810d013234144ea821913be110c1968aa710a500be0098b33007e00642cb8b4503de15843c48127038e012c0618843013234144ed80f7008a0ed4025805100ba016c02f80b3016a1fbc0af401980260064599803f006e2d140f7802f027a2b7c079813e805f004c01b8019005e00fa01bc057102e00fa00cc057006e004c544803f151a012c421845708aa006202bc013024500de1f7803707ba03fa01bc045007e00cc0258843070600da017c0e900ad00661c186d68027164c017802d166200bc0168597038e2d945a181ab003200bc0168a85002615b4003803f029a031c04d8b09013224a41708138805f024c2cb802f03fe2cb2017c093007e15b400380130096210c5ea802f0265024e01f80130ac21e2404f810f00da03e4049410f807e004c1cf859716820376019888e813f15b400385970096210c2b08789076a01145ea80f91956085c04f802f01f2047a017c4490896012c017409f960a2bbc170815903c6140c0e8403d882a0dd2017c033112611841b14013805a004c598802f0b2e004c04f8b3515ae2cb40628b030b2a00f459f409f802600fc0178597018a012c42183dd013216541a58b3f166a2c0c596864f066e0b840ee8a370af22812017c013005e2b5c0368597165900be0098b350ada001c01f8597165a01d458b802f00660e9c597402f81d20462009c03f0b2e004c0168b4300ea01f407980e915e6025458440138ada001c2b083b50b2e00bc06e83030026027a06ec02f10060222017c03f005e32cc1c18714805f00bc2cb809f873e24b2041c10f00ea027a017c03f0ada001c0258131005e00cc08c80dc805f00fc098802f070e165c04186c9023e0e9c5a0408382620e1c01f804b108604d42cb81c70ed2038c02283b50d0e0dac2ca8499010618f42c483f506ea04944f7842113e2045429989ec82631da401f804b01c2210a092c045024904665ea80450096210c1da80f30f0e017414f8118824b0fd420d8374806f0ed401b411593c627d44f989f10d1e2732017c04b01e600bc06ec045076a01743b4805f045602ca01fc0dd166600fc06e802d16c100fe2c9803e81db208c421403f81ba2b0c07380dd03f600fc4e481271392071c06380dd0b6a1da4071820b024900fe06e8ac3007e037601680dd1582165c07640dd8b2e240c09880dd073e2afc534856d000e031c2258449022904c62cb8903139201cc03b4115912616da06ec3a501b904460398b4881bb2b1406e80e7008a1e340a883dd158e12543b48113156e041c1cf8abf07060fbc4b88111029d004e1d983830012004c23c40dd81ba165c01680ed80e62d0a06ec02d1581032e66b8ac080bf149402d40378eee01242078118804b00943a28c5e804b00945c6806d175100960398024805b00b401b8cbb0083165c0a84037808200b41b280cb0b2e))) (q (q (ReplayFast.packedGroup 6 0x2bca00bc007073e2d441f1800d8052001e1cf8009000e06ec006800700160e7c0048019073e002411f8016803301b45744017810601b407980e9003d0036003839f0031001e1cf8009001a001c00b80f71725005e3298007801a001c013800b006613c400b4027801a02241cf8255001100361cf8009006e0034005839f001208fc01e400d873e003200bc38312e210241f78045076e013400b836080472c3459a809515ed007e568803f15a5007600e8073010d00761cf8009801200740118cbb003d008e0048b2d07422d1c00e80f7163203e457780f10ef62c1200fc3a3169500760048076802f010400b4019920600261d0800916aa00640e68b2f03c603e4578827b02b203dc58d80f1160e0b8403c86f703ad0066004800d874a2afa004c3a10012003400c80f7003a002c07c888301e2007c3c6803b07462c4c57e81491675007e1d1801e803b03dc03e82e3010a007402a8883102e03c426080cd004600040648b3d162a003c5c1402396622d9c584800f16c5007607b807d01f2220c00e40198742002400680230016006403e807101150066005801900160e8c0214023874200240068023004e01f402c8d06804f009c017c3a51599009e1d08009074600340118a67074a00a456587db1576033c56380270b422b2428885a3159e26443c0870b0b0900a61d28ac0804f03ac55b4023804e0e8c02180cb06860e940238ab2801b003402d400980120e8406e800c803b01ac0788ad715a21dec569400d902e0e8c5be4009874200744e48a3302a6016c03383b500160e0c1f7888f07ce16dc36984b501d608bc55a8009005200345638ab715761ddc1b98079081e15241b6827b0172029410f401d94ce0e8402d805d005e008c00e804d076e2f54028401d803a017a011c023005f017c03d8049005e0182024c04900c30ec4573405f94d22acc02683b707460144565405d94ce0e8402d8055074628cc03380231595016e1d28ac480af17cc4f2866480331e34004805d0b360f9c25a83630fee00641cb856908da17cc2ce8664803323dc3b7822d077a013441785910b3a0062028c88f070616dc1f3800d09f21ea2016c383005901261c283f50a3e2f543bf8207008a045c08d8341038212d404b862680470f9c44783830b6e12d400684e909f20f9c01188ab1125011e564851106fa028a021cae700ce2b2a020c36f09f220ec094401786e2005c020403f80f2036a01ec383034500de0398aca806b03dc0a5402f87060dac016c5b70fe60fd2015c5630aca00aa013cc871599009611f8150803b01c456a400b8b26002a00dc4af0cf900661c780a6802707dc082400383c2000a008c1db0ea1003e0f380d8801716540098cbb002215b4016800b006e003c00980190b2e15e427e803904420b640c3818d059e00fc0bb8c2d02b500662b6802d001600dc00780110362004c2cb80270aea15e400c838b19722d9450b8a130a822772008c013197615b4016800b006e003c00880e70af2004c2cb856d005a002c01b80bb00c9004600e856d005a002c01b800f0022030c02680fd003500462cb801d077200f42b6802d001600dc00780130ac200641c58025009a004401a857901a602ac227802f02ee30b401f80430ba6300c29187fb10f623ec65540438af2170c25d80271426285c2998a14807f0a8415681ca805f0e2c467850502a21fec62540118bd60044333401d802632ec009801d0fb6004c00e86890b2e15b4016800b006e003c4d28637005d00762b6802d001600dc00785790b2e15b4016800b006e003c00e80130092009c3918019071630b450b8a0911961a5c50c401d807a15b4016800b006e003c00985610af2061c01f83cb0342010c65d801c808719643c980e5054230e200ec0130ada00b40058037001e15e401f83cb003a00f40c380e7077a02fa01fc0131976039c01e8013077a15b4016800b006e003c2bc8187024214141c58b65119e1fec655403d8ada00b400580370aea003a01bc0071561003e007800b0026158401e804d018600dc1c584fd044203145918102806f00fc007803d009a030c01b403f8026003c01e800b005a2a1408e403d82aa004a017c0c70049003e2ca800e804f07740f48ba8803731fc5de806717f9003e2cb8043001e162c005802d004a333c01f400f805a002c009800f0fb6165c00c838b008601240138025018e2b0422f81fd044e006a013c02d0016165c0078043007a0124090802706960b4c1a388f71205009e2b08013001600b40128ccf077a031c013802f0892117c42f80471955012663f8bbd00e62d3a023c6090fb60e2c00c87fb1806017c06080910d221a6451e40439976004a01ec0130016003c2cb802d004a13ec27580c7150a1f22007c00b002600f41c582210ac2003c59185970d1210bc077802d008e018465c834b10be00941de8042808f002c0168025018e05440ab80e10205010e0a2805a807f054447b8042807b003c01bc01310561584591800b005a0da45604035806e31ea017c2d7005d009e063864301c60b9c616885f02fd00661bb882b1251003e0098cbb0b2e15dc0078013001613ec275802d0ac2009405d8151077a031c12f805d007e312430f8823059e05140818753006a1d92007c577005a002c2cb801309f613ac2b08025017605441de80c711ee208c01f800f0032) (ReplayFast.packedGroup 5 0x1ec0e680070012003c00a801909b2010200ac01900f600bc00a808a801f01ec01782e3001d0056004807b005e03e4003801f002a00fa007c02f00f6001c2b6803307ce0d8c02b887e801301ec0e680190b4a003c017807b01f2002401f400f80f600bc00384c9010a01ca004c00900cd00160028023000e0ea4018807b08de0104003856d01e2003a018c07b01ee00be0028022800f01ec0178005004603dc00e8007006e03e401f80f1013a1c3c01a805f0d9a0202017c019005e018402c803100a60064017803b0092018402c8203008d00ee00c8061005e016400280f7008900be65d807a800b01ec1d38041000a205c0384005805e03cc002402f800a015401783ad00d900be65d801900fe00ec0748c9b005d01fe0748cbb003200fc02a8c9b14c901ee030801080eb0f8c0148511196608240c7801880c30154030803f091603d403a4065860e007a030c3ab00820194030868907ce01d2030c01900ca0eac020800b006e01d41f3807b00c20d7203dc3430052002c01b81fb070602840134075875e008a033c007006d018e0288181006d000601b8001004d012e1d5801080431da4013400d801a019a003c00b00a20ec4008808900c602345338023001601fc1dc807b095a111c1f3887f0d9e00440258075004203442b386d10be6001c2e9408d801601c203fc08d001601fa046c14101e201ec005800f803a01440028883001d01ee005807a811703dc00e408981ee021e1d6802281070e9c011408180f2042203ec4ad088e0ee4244810b0ddd01a6034801c808f01a4023407780ca01da03dc0510752010203bc1cd002101d602580b680e732144f4404f809e1134055400f80860064007803480e30eb4028406d837e011a035c0650021019e0c4881b031901961d8805080c313240044005800a04fa02fc0051a09017600280d680b700145464059800a2f0a028c00516e501260028c42808f00146324045800a3202021c00516dd01060028b52807f001457a403b800a303a01bc00516e900d60028b0a805f00146134029800a2dc2013c00516c1008e0028b6c803f00145bb401d800a2c7a00dc005168900660028b32802f001456f4011800a2b0a006c15d0181002604e8b81011d00161d18004800f113c00d4005873e0024003800500e62b2c01a8652800b001c1cf800900ea01f40028cbb01e6003407483a100450036003839f001200d4002c39f001201cc55f812f073e00240028073001600bc55d800d00222b22006c39f001201cc00e8343157d00160068cbb000e2cc41cf8009000e005c5b281ab16a20034019800b16d21b1438680750db61bf403e80f3000a)) (q (ReplayFast.packedGroup 4 0xc01380108003000400380f501d6007c01f400180020072001c001003a03dc00340018006006c0008041002a00640e6804a800704b40008041183e005400c8cbb00490006533805b002a0064000800700160144001801b09fe00e41f3836309da1f240f584c9000a00fc1d8801101e200d402f807900121bc406a805d020e01f2004c007091e1cac2b8801300c90016000800b00a2001c07c80bc8007005400c8001001601da000c015003200e400384ff000a013402d8a67025a000c0e6800100c60edc34480df109e13f4102800c8007001c00a801900b6006c0018239001d000e01b8015003200e40968051002e22fc1af802906ee006c0fb8005000e054407880f9006a00fc03c805f0436000c004891c802f0f9c0034015825a005400280210022005c011800b00020fbc013c3ab0081008e010806a802f005c010c00701f200560038015007e03c43bd8034803f326c01a4015800e04b400a4017825a054200ac0fb14ce001402d815100d6002c00083b706d6012c0278041005600b2002c005002d003e03780108013041c0104007800e020c02040078012006c011808700a2002c01b800f004e01d4003400f800a00240438051001600f400b4009810e01440118817000f0ebc0084005805e01ec07b8069000e001402140078036) (ReplayFast.packedGroup 0 0x4001806a8003001c00080190fb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27034 : (runProg 6 (evenMask 217) (s27034,get4 s27034 0) p27034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h38 h68 h78 h85 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27034 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4204,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u30 Z1115 30),Z5438,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2193 u44 44),(R Z7149 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z455,Z4340,Z455,Z455⟩,⟨Z1348,(R (R Z5990 u4 4) u68 68),Z1348,Z1348⟩,⟨Z2418,(R Z7805 u104 104),Z2418,Z2418⟩,Z3257⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4480,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R u30 Z1518 30),(R (R Z6764 u4 4) u68 68),(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2588,Z3510⟩,⟨⟨Z926,Z4626,Z926,Z926⟩,⟨(R (R Z1842 u4 4) u44 44),(R (R Z6874 u4 4) u68 68),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,Z2824,Z3820⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4236,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1163 21),Z5550,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u108 Z2257 108),Z7288,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u108 Z3092 108)⟩,⟨⟨(R u27 Z522 27),Z4376,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1382 91),Z6304,(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2451,Z3283⟩,⟨⟨Z771,Z4518,Z771,Z771⟩,⟨(R u91 Z1584 91),(R (R Z6787 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2632,Z3570⟩,⟨⟨(R u91 Z977 91),Z4666,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6949,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,(R u120 Z2898 120),Z3863⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4272,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1202,Z5735,Z1202,Z1202⟩,⟨(R u108 Z2273 108),(R Z7464 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4412,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1402 27),(R (R Z6722 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u121 Z2519 121),(R u120 Z3310 120)⟩,⟨⟨(R u8 Z797 8),Z4554,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1649,(R (R Z6819 u4 4) u68 68),Z1649,Z1649⟩,Z2662,Z3645⟩,⟨⟨Z1033,Z4706,Z1033,Z1033⟩,⟨Z2064,(R Z7011 u104 104),Z2064,Z2064⟩,(R u121 Z2931 121),Z4066⟩⟩,⟨⟨⟨Z352,Z4308,Z352,Z352⟩,⟨(R u120 Z1240 120),Z5851,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u78 Z2362 78),Z7656,(R u78 Z2362 78),(R u78 Z2362 78)⟩,Z3201⟩,⟨⟨(R u78 Z648 78),Z4444,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R (R Z6742 u4 4) u68 68),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,Z2565,Z3433⟩,⟨⟨Z883,Z4590,Z883,Z883⟩,⟨(R Z1761 u102 102),(R (R (R Z6848 u4 4) u68 68) u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u101 Z2729 101),Z3756⟩,⟨⟨(R u21 Z1099 21),Z5353,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u108 Z2145 108),Z7092,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z2952 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4212,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5454,Z1140,Z1140⟩,⟨(R u108 Z2198 108),Z7209,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z484 u14 14),Z4348,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1357,(R (R (R Z5998 u4 4) u68 68) u104 104),Z1357,Z1357⟩,Z2430,Z3262⟩,⟨⟨Z726,Z4488,Z726,Z726⟩,⟨Z1553,(R (R Z6770 u4 4) u68 68),Z1553,Z1553⟩,Z2592,Z3517⟩,⟨⟨Z932,Z4638,Z932,Z932⟩,⟨(R u108 Z1858 108),(R (R Z6882 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u120 Z2839 120),Z3824⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨Z1181,Z5601,Z1181,Z1181⟩,⟨(R u108 Z2261 108),(R Z7354 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3100⟩,⟨⟨(R u91 Z544 91),Z4384,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z6364,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R Z2460 u44 44),Z3294⟩,⟨⟨Z775,Z4526,Z775,Z775⟩,⟨(R u91 Z1591 91),(R (R Z6791 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2642,Z3577⟩,⟨⟨Z993,Z4674,Z993,Z993⟩,⟨(R u38 (R u37 Z1911 37) 38),Z6973,(R u38 (R u37 Z1911 37) 38),(R u38 (R u37 Z1911 37) 38)⟩,(R u120 Z2907 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4280,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1209 8),Z5767,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z2307 101),Z7508,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3161⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4420,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u91 Z1422 91),(R (R Z6727 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2541,Z3326⟩,⟨⟨Z809,Z4562,Z809,Z809⟩,⟨(R Z1655 u94 94),(R (R Z6825 u4 4) u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2675,Z3708⟩,⟨⟨(R Z1039 u68 68),Z4726,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u121 Z2100 121),Z7031,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2935 121),Z4074⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4316,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1254,(R (R Z5956 u4 4) u68 68),Z1254,Z1254⟩,⟨(R u78 Z2371 78),Z7737,(R u78 Z2371 78),(R u78 Z2371 78)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u78 Z699 78),Z4452,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1496 u94 94),(R (R Z6746 u4 4) u68 68),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2573,Z3439⟩,⟨⟨Z901,Z4598,Z901,Z901⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6854 u4 4) u68 68),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u101 Z2740 101),Z3763⟩,⟨⟨(R u30 (R u21 Z1103 21) 30),Z5379,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u108 Z2155 108),Z7113,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 Z2956 57),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4220,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5463,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2222,Z7248,Z2222,Z2222⟩,Z3052⟩,⟨⟨(R u78 Z497 78),Z4360,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u27 Z1371 27),(R (R Z6018 u4 4) u68 68),(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2434,Z3267⟩,⟨⟨Z749,Z4502,Z749,Z749⟩,⟨(R u27 Z1560 27),(R (R Z6775 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2600,Z3524⟩,⟨⟨Z936,Z4646,Z936,Z936⟩,⟨(R u101 Z1897 101),Z6896,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2858,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4256,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1194,Z5616,Z1194,Z1194⟩,⟨(R u108 Z2265 108),Z7401,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z554 91),Z4392,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,(R Z6570 u104 104),Z1394,Z1394⟩,(R u108 Z2468 108),(R u120 Z3299 120)⟩,⟨⟨Z783,Z4534,Z783,Z783⟩,⟨(R u91 Z1598 91),(R (R Z6797 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2647,Z3601⟩,⟨⟨Z1011,Z4686,Z1011,Z1011⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6993 u104 104),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,(R u120 (R Z2911 u104 104) 120),Z3883⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4288,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u8 Z1218 8),Z5774,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2316 101),Z7526,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z612 u68 68),Z4428,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1426 91),(R (R Z6731 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2553,Z3337⟩,⟨⟨(R u78 Z816 78),Z4570,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6839 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u120 Z2684 120),Z3716⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4988,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2117,(R Z7060 u104 104),Z2117,Z2117⟩,(R u121 Z2942 121),Z4082⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4324,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5966 u4 4) u68 68),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2388,(R Z7746 u104 104),Z2388,Z2388⟩,Z3219⟩,⟨⟨(R u78 Z706 78),Z4464,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u30 Z1502 30),(R (R Z6754 u4 4) u68 68),(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2579,Z3447⟩,⟨⟨Z910,Z4610,Z910,Z910⟩,⟨Z1813,(R (R (R Z6859 u4 4) u68 68) u104 104),Z1813,Z1813⟩,(R (R Z2775 u53 53) u56 56),Z3783⟩,⟨⟨Z1107,Z5400,Z1107,Z1107⟩,⟨(R u108 Z2159 108),(R Z7129 u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u121 Z2976 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4228,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1151 21),Z5472,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2253 108),Z7278,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3075 u44 44)⟩,⟨⟨Z505,Z4368,Z505,Z505⟩,⟨(R u91 Z1378 91),Z6109,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2443,Z3274⟩,⟨⟨Z757,Z4510,Z757,Z757⟩,⟨(R u27 Z1570 27),(R (R Z6781 u4 4) u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2618,Z3563⟩,⟨⟨(R u91 Z964 91),Z4654,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1902 101),Z6936,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u120 Z2890 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4264,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1198 u85 85),Z5671,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2269 108),Z7430,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z565,Z4400,Z565,Z565⟩,⟨(R u27 Z1398 27),(R (R Z6716 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2485 u104 104),(R u120 Z3304 120)⟩,⟨⟨Z787,Z4546,Z787,Z787⟩,⟨(R u30 Z1622 30),(R (R Z6802 u4 4) u68 68),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2655,Z3614⟩,⟨⟨(R Z1015 u4 4),Z4698,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1998 101),Z6999,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2926 57),Z4058⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4296,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1232,Z5782,Z1232,Z1232⟩,⟨Z2325,Z7643,Z2325,Z2325⟩,Z3192⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u45 45),Z4436,(R (R (R Z642 u5 5) u14 14) u45 45),(R (R (R Z642 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1430 91),(R (R Z6736 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2560,Z3413⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4582,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1712,(R (R Z6844 u4 4) u68 68),Z1712,Z1712⟩,(R u120 Z2690 120),Z3722⟩,⟨⟨Z1095,Z5276,Z1095,Z1095⟩,⟨(R Z2140 u44 44),Z7083,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u57 Z2948 57),Z4092⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4332,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1319 30),(R (R Z5972 u4 4) u68 68),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R (R Z2404 u39 39) u45 45),Z7763,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3234⟩,⟨⟨(R u78 Z715 78),Z4472,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u30 Z1509 30),(R (R Z6759 u4 4) u68 68),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2584,Z3488⟩,⟨⟨Z921,Z4618,Z921,Z921⟩,⟨Z1819,(R (R Z6869 u4 4) u68 68),Z1819,Z1819⟩,(R u120 Z2794 120),Z3792⟩,⟨⟨Z1111,Z5405,Z1111,Z1111⟩,⟨Z2170,Z7135,Z2170,Z2170⟩,(R u121 Z2980 121),Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4206,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1133,Z5441,Z1133,Z1133⟩,⟨(R Z2194 u44 44),Z7163,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z459,Z4342,Z459,Z459⟩,⟨(R Z1354 u94 94),(R (R Z5993 u4 4) u68 68),(R Z1354 u94 94),(R Z1354 u94 94)⟩,Z2424,Z3258⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4482,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R u30 (R Z1521 u14 14) 30),(R (R Z6765 u4 4) u68 68),(R u30 (R Z1521 u14 14) 30),(R u30 (R Z1521 u14 14) 30)⟩,Z2589,Z3512⟩,⟨⟨Z927,Z4628,Z927,Z927⟩,⟨(R u108 Z1846 108),(R (R Z6876 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R (R (R Z2827 u39 39) u53 53) u56 56),Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4242,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1164 21),Z5587,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2258 108),Z7302,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u27 Z531 27),Z4378,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1383 91),(R Z6320 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2456 u44 44),Z3291⟩,⟨⟨Z772,Z4520,Z772,Z772⟩,⟨(R u91 Z1585 91),(R (R Z6788 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2633,Z3572⟩,⟨⟨(R u91 Z980 91),Z4668,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6955,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,(R u120 Z2900 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4274,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u8 Z1204 8),Z5736,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2274 108),(R Z7465 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z588 u44 44),Z4414,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1403 27),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2529 121),Z3313⟩,⟨⟨(R u78 Z804 78),Z4556,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1651,(R (R Z6820 u4 4) u68 68),Z1651,Z1651⟩,Z2663,Z3649⟩,⟨⟨(R Z1036 u68 68),Z4708,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u57 Z2067 57),(R Z7013 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2932 121),Z4068⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4310,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u120 Z1242 120),Z5852,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u78 Z2365 78),(R Z7663 u104 104),(R u78 Z2365 78),(R u78 Z2365 78)⟩,Z3205⟩,⟨⟨Z660,Z4446,Z660,Z660⟩,⟨(R u30 (R u21 Z1456 21) 30),(R (R Z6743 u4 4) u68 68),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,Z2566,Z3434⟩,⟨⟨Z894,Z4592,Z894,Z894⟩,⟨(R Z1763 u102 102),(R (R Z6851 u4 4) u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u101 Z2732 101),Z3757⟩,⟨⟨(R u30 (R u21 Z1100 21) 30),Z5356,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u108 Z2147 108),Z7108,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z2953 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4214,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1142 u85 85) u94 94),Z5459,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u108 Z2201 108),Z7211,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z485 u14 14),Z4350,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1358 u94 94),(R (R (R Z5999 u4 4) u68 68) u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,Z2431,Z3263⟩,⟨⟨Z728,Z4492,Z728,Z728⟩,⟨(R u27 Z1554 27),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2593,Z3519⟩,⟨⟨Z933,Z4640,Z933,Z933⟩,⟨(R (R Z1867 u68 68) u104 104),Z6891,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,(R u120 Z2840 120),Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4250,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,Z5603,Z1182,Z1182⟩,⟨(R u108 Z2262 108),Z7358,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3105⟩,⟨⟨(R u91 Z546 91),Z4386,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),(R Z6464 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R Z2461 u44 44),(R u120 Z3295 120)⟩,⟨⟨Z776,Z4528,Z776,Z776⟩,⟨(R u91 Z1592 91),(R (R Z6792 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2644,Z3578⟩,⟨⟨Z1002,Z4676,Z1002,Z1002⟩,⟨(R u38 (R u37 Z1912 37) 38),(R Z6974 u104 104),(R u38 (R u37 Z1912 37) 38),(R u38 (R u37 Z1912 37) 38)⟩,(R u120 (R Z2908 u104 104) 120),Z3875⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4282,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1212,Z5771,Z1212,Z1212⟩,⟨(R u101 Z2310 101),Z7509,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3172⟩,⟨⟨(R u108 Z598 108),Z4422,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1423 91),(R (R Z6728 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2544,Z3331⟩,⟨⟨Z810,Z4564,Z810,Z810⟩,⟨(R Z1656 u94 94),(R (R Z6826 u4 4) u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u120 Z2678 120),Z3712⟩,⟨⟨(R Z1040 u68 68),Z4728,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u121 Z2106 121),Z7032,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2939 121),Z4076⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4318,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5957 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u78 Z2374 78),(R Z7742 u104 104),(R u78 Z2374 78),(R u78 Z2374 78)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u78 Z701 78),Z4458,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z6748 u4 4) u68 68),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,Z2574,Z3441⟩,⟨⟨Z904,Z4600,Z904,Z904⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6855 u4 4) u68 68),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R Z2748 u85 85),Z3775⟩,⟨⟨(R u30 (R u21 Z1104 21) 30),Z5381,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u108 Z2156 108),Z7114,(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u121 Z2973 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4222,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1146 u85 85) u94 94),Z5467,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u108 Z2250 108),Z7251,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3070⟩,⟨⟨(R u78 Z498 78),Z4362,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u27 Z1372 27),Z6044,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2435,Z3268⟩,⟨⟨Z752,Z4504,Z752,Z752⟩,⟨(R u27 Z1564 27),(R (R Z6776 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2606,Z3525⟩,⟨⟨(R u27 Z941 27),Z4648,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1898 101),Z6898,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 Z2886 120),Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4258,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1195 u85 85),Z5636,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2266 108),Z7424,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z555 91),Z4394,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),(R (R Z6713 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u108 Z2473 108),Z3300⟩,⟨⟨Z784,Z4536,Z784,Z784⟩,⟨Z1606,(R (R (R Z6798 u4 4) u68 68) u104 104),Z1606,Z1606⟩,Z2649,Z3602⟩,⟨⟨(R Z1012 u4 4),Z4688,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1995 101),Z6995,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2916 57),Z3885⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),Z4290,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1223 u56 56),Z5776,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2317 101),Z7527,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3179⟩,⟨⟨Z618,Z4430,Z618,Z618⟩,⟨(R u91 Z1427 91),(R (R Z6732 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2554,Z3339⟩,⟨⟨(R u78 Z819 78),Z4572,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u120 Z2685 120),Z3718⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z5020,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨Z2135,(R Z7074 u104 104),Z2135,Z2135⟩,(R u121 Z2945 121),Z4084⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4326,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5969 u4 4) u68 68),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2389,(R Z7747 u104 104),Z2389,Z2389⟩,Z3220⟩,⟨⟨(R u78 Z708 78),Z4466,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u30 Z1504 30),(R (R Z6755 u4 4) u68 68),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2580,Z3449⟩,⟨⟨Z913,Z4612,Z913,Z913⟩,⟨Z1814,(R (R (R Z6860 u4 4) u68 68) u104 104),Z1814,Z1814⟩,(R u120 Z2781 120),Z3784⟩,⟨⟨Z1108,Z5401,Z1108,Z1108⟩,⟨Z2160,Z7131,Z2160,Z2160⟩,(R u121 Z2977 121),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4230,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1152 21),Z5506,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2254 108),Z7279,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R Z3076 u44 44)⟩,⟨⟨Z509,Z4370,Z509,Z509⟩,⟨(R u91 Z1379 91),Z6121,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2444,Z3276⟩,⟨⟨Z758,Z4512,Z758,Z758⟩,⟨(R u27 Z1571 27),(R (R Z6783 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2619,Z3564⟩,⟨⟨(R u91 Z967 91),Z4656,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1903 101),Z6937,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u120 Z2892 120),Z3860⟩⟩,⟨⟨⟨Z88,Z4266,Z88,Z88⟩,⟨Z1199,Z5691,Z1199,Z1199⟩,⟨(R u108 Z2270 108),Z7431,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z566,Z4402,Z566,Z566⟩,⟨(R u27 Z1399 27),(R (R Z6717 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2488,(R u120 Z3305 120)⟩,⟨⟨(R u8 Z794 8),Z4548,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1631,(R (R Z6803 u4 4) u68 68),Z1631,Z1631⟩,Z2656,Z3616⟩,⟨⟨Z1019,Z4700,Z1019,Z1019⟩,⟨(R u101 Z1999 101),(R Z7001 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2927 57),Z4060⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4302,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u120 Z1234 120),Z5787,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2329,(R Z7644 u104 104),Z2329,Z2329⟩,Z3195⟩,⟨⟨(R (R (R Z643 u5 5) u14 14) u45 45),Z4438,(R (R (R Z643 u5 5) u14 14) u45 45),(R (R (R Z643 u5 5) u14 14) u45 45)⟩,⟨Z1446,(R (R Z6738 u4 4) u68 68),Z1446,Z1446⟩,Z2562,Z3415⟩,⟨⟨(R u65 Z859 65),Z4584,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1726,(R (R Z6845 u4 4) u68 68),Z1726,Z1726⟩,(R u120 Z2691 120),Z3724⟩,⟨⟨(R u21 Z1096 21),Z5315,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2141 u44 44),Z7085,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u57 Z2949 57),Z4094⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4334,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1324 30),(R (R Z5974 u4 4) u68 68),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z7772 u104 104),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3236⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z4474,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u30 Z1511 30),(R (R Z6760 u4 4) u68 68),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2585,Z3489⟩,⟨⟨Z922,Z4620,Z922,Z922⟩,⟨Z1821,(R (R Z6870 u4 4) u68 68),Z1821,Z1821⟩,Z2797,Z3814⟩,⟨⟨(R u30 Z1112 30),Z5409,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2181,(R Z7137 u104 104),Z2181,Z2181⟩,(R u121 Z2981 121),Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4208,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1134,Z5443,Z1134,Z1134⟩,⟨(R Z2195 u44 44),Z7167,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z475,Z4344,Z475,Z475⟩,⟨(R Z1355 u94 94),(R (R Z5996 u4 4) u68 68),(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2427,Z3259⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z4484,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R u30 (R Z1524 u14 14) 30),(R (R Z6767 u4 4) u68 68),(R u30 (R Z1524 u14 14) 30),(R u30 (R Z1524 u14 14) 30)⟩,Z2590,Z3514⟩,⟨⟨Z930,Z4630,Z930,Z930⟩,⟨Z1847,(R (R Z6877 u4 4) u68 68),Z1847,Z1847⟩,(R (R (R Z2829 u39 39) u53 53) u56 56),Z3822⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4244,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1173,Z5591,Z1173,Z1173⟩,⟨(R u108 Z2259 108),Z7310,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u108 Z3095 108)⟩,⟨⟨Z534,Z4380,Z534,Z534⟩,⟨(R u91 Z1387 91),Z6332,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2457 u44 44),(R u120 Z3292 120)⟩,⟨⟨Z773,Z4522,Z773,Z773⟩,⟨(R u91 Z1586 91),(R (R Z6789 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2639,Z3574⟩,⟨⟨Z985,Z4670,Z985,Z985⟩,⟨(R u38 (R u37 Z1909 37) 38),Z6956,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,(R u120 Z2903 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4276,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1206,Z5737,Z1206,Z1206⟩,⟨(R u108 Z2275 108),Z7502,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3155⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4416,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1404 27),(R (R Z6725 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2532 121),Z3321⟩,⟨⟨(R u78 Z806 78),Z4558,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1653 u94 94),(R (R (R Z6821 u4 4) u68 68) u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2667,Z3656⟩,⟨⟨Z1037,Z4722,Z1037,Z1037⟩,⟨(R u121 Z2093 121),(R Z7015 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2933 121),Z4070⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4312,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u120 Z1245 120),Z5854,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2367,(R Z7664 u104 104),Z2367,Z2367⟩,(R Z3206 u94 94)⟩,⟨⟨Z670,Z4448,Z670,Z670⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z6744 u4 4) u68 68),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,Z2567,Z3436⟩,⟨⟨Z896,Z4594,Z896,Z896⟩,⟨Z1765,(R (R Z6852 u4 4) u68 68),Z1765,Z1765⟩,(R u101 Z2734 101),Z3760⟩,⟨⟨(R u21 Z1101 21),Z5376,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2148,Z7109,Z2148,Z2148⟩,(R u57 Z2954 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4216,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5461,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2203 108),Z7228,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z492 78),Z4352,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u27 Z1364 27),(R (R (R Z6000 u4 4) u68 68) u104 104),(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2432,Z3264⟩,⟨⟨Z739,Z4494,Z739,Z739⟩,⟨(R u27 Z1558 27),(R (R Z6773 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2594,Z3521⟩,⟨⟨Z934,Z4642,Z934,Z934⟩,⟨(R u101 Z1894 101),Z6892,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u120 Z2841 120),Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4252,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,Z5606,Z1184,Z1184⟩,⟨(R u108 Z2263 108),Z7394,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z548 91),Z4388,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z6536,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u108 Z2462 108),Z3297⟩,⟨⟨Z777,Z4530,Z777,Z777⟩,⟨(R u91 Z1596 91),(R (R Z6794 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2645,Z3579⟩,⟨⟨Z1004,Z4682,Z1004,Z1004⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6979,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,(R u120 (R Z2909 u104 104) 120),Z3880⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4284,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u8 Z1213 8),Z5772,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z2311 101),(R Z7523 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u30 Z3173 30)⟩,⟨⟨(R u108 Z604 108),Z4424,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1424 91),(R (R Z6729 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2545,Z3333⟩,⟨⟨Z813,Z4566,Z813,Z813⟩,⟨Z1657,(R (R Z6827 u4 4) u68 68),Z1657,Z1657⟩,(R u120 Z2679 120),Z3713⟩,⟨⟨(R Z1041 u68 68),Z4730,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u121 Z2109 121),(R Z7045 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2940 121),Z4078⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4320,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5959 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2376 u102 102),(R Z7743 u104 104),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u78 Z702 78),Z4460,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1499 u85 85),(R (R Z6750 u4 4) u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2577,Z3445⟩,⟨⟨Z908,Z4602,Z908,Z908⟩,⟨Z1799,(R (R (R Z6857 u4 4) u68 68) u104 104),Z1799,Z1799⟩,Z2753,Z3776⟩,⟨⟨(R u21 Z1105 21),Z5397,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z2157 108),Z7115,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2974 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1147 u94 94),Z5468,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2251 108),Z7253,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R Z3073 u44 44)⟩,⟨⟨Z501,Z4364,Z501,Z501⟩,⟨(R u27 Z1374 27),Z6056,(R u27 Z1374 27),(R u27 Z1374 27)⟩,Z2437,Z3270⟩,⟨⟨Z754,Z4506,Z754,Z754⟩,⟨(R u27 Z1565 27),(R (R Z6777 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2615,Z3539⟩,⟨⟨(R u27 Z945 27),Z4650,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1899 101),Z6932,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 Z2887 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4260,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1196 u85 85),Z5656,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2267 108),(R Z7426 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z557 91),Z4396,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),(R (R Z6714 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u108 Z2474 108),(R u120 Z3301 120)⟩,⟨⟨(R u8 Z785 8),Z4542,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1620 30),(R (R Z6800 u4 4) u68 68),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2650,Z3603⟩,⟨⟨(R Z1013 u4 4),Z4690,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1996 101),Z6997,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2917 57),Z4054⟩⟩,⟨⟨⟨Z300,Z4292,Z300,Z300⟩,⟨Z1229,Z5778,Z1229,Z1229⟩,⟨(R u101 Z2320 101),Z7529,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3186⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4432,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1428 91),(R (R Z6733 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2556,Z3341⟩,⟨⟨Z822,Z4578,Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6842 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u120 Z2686 120),Z3719⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z5196,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨(R Z2138 u44 44),Z7077,(R Z2138 u44 44),(R Z2138 u44 44)⟩,Z2946,Z4088⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4328,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5970 u4 4) u68 68),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2392,Z7755,Z2392,Z2392⟩,Z3221⟩,⟨⟨(R u78 Z710 78),Z4468,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u30 Z1505 30),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2582,Z3460⟩,⟨⟨Z914,Z4614,Z914,Z914⟩,⟨Z1817,(R (R (R Z6861 u4 4) u68 68) u104 104),Z1817,Z1817⟩,(R u120 Z2790 120),Z3786⟩,⟨⟨(R u30 Z1109 30),Z5402,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2161,Z7133,Z2161,Z2161⟩,(R u121 Z2978 121),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4232,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1155,Z5507,Z1155,Z1155⟩,⟨(R u108 Z2255 108),Z7283,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3077 u44 44)⟩,⟨⟨Z512,Z4372,Z512,Z512⟩,⟨(R u91 Z1380 91),Z6276,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2445,Z3277⟩,⟨⟨Z759,Z4514,Z759,Z759⟩,⟨(R u27 Z1572 27),(R (R Z6784 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2626,Z3568⟩,⟨⟨(R u91 Z970 91),Z4662,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z6938 u104 104),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u120 Z2894 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4268,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1200 u85 85),Z5715,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2271 108),Z7444,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z577,Z4404,Z577,Z577⟩,⟨(R u27 Z1400 27),(R (R Z6719 u4 4) u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u57 Z2490 57),(R u120 Z3307 120)⟩,⟨⟨(R u8 Z795 8),Z4550,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1640,(R (R Z6804 u4 4) u68 68),Z1640,Z1640⟩,Z2657,Z3619⟩,⟨⟨Z1028,Z4702,Z1028,Z1028⟩,⟨(R u101 Z2000 101),Z7008,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2929 57),Z4062⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4304,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u120 Z1236 120),Z5788,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2341,Z7650,Z2341,Z2341⟩,Z3196⟩,⟨⟨(R u78 Z645 78),Z4440,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨Z1447,(R (R Z6739 u4 4) u68 68),Z1447,Z1447⟩,Z2563,Z3425⟩,⟨⟨(R u65 Z866 65),Z4586,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1759 u102 102),(R (R Z6846 u4 4) u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u120 Z2692 120),Z3754⟩,⟨⟨(R u30 (R u21 Z1097 21) 30),Z5317,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R Z2143 u44 44),(R Z7087 u104 104),(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u57 Z2950 57),Z4096⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4336,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1331,(R (R Z5982 u4 4) u68 68),Z1331,Z1331⟩,⟨Z2414,(R Z7773 u104 104),Z2414,Z2414⟩,Z3245⟩,⟨⟨(R u78 Z719 78),Z4476,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u30 Z1513 30),(R (R Z6761 u4 4) u68 68),(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2586,Z3491⟩,⟨⟨Z924,Z4622,Z924,Z924⟩,⟨Z1824,(R (R Z6871 u4 4) u68 68),Z1824,Z1824⟩,(R Z2804 u102 102),Z3816⟩,⟨⟨(R u30 Z1113 30),Z5431,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2188,Z7144,Z2188,Z2188⟩,(R u121 Z2982 121),Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4210,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1137,Z5452,Z1137,Z1137⟩,⟨(R u108 Z2197 108),Z7205,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z480 u14 14),Z4346,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1356 u94 94),(R (R (R Z5997 u4 4) u68 68) u104 104),(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2429,Z3260⟩,⟨⟨Z724,Z4486,Z724,Z724⟩,⟨(R u30 (R Z1526 u14 14) 30),(R (R Z6769 u4 4) u68 68),(R u30 (R Z1526 u14 14) 30),(R u30 (R Z1526 u14 14) 30)⟩,Z2591,Z3515⟩,⟨⟨Z931,Z4632,Z931,Z931⟩,⟨(R u108 Z1852 108),(R (R Z6881 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u120 Z2837 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4246,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1180,Z5596,Z1180,Z1180⟩,⟨(R u108 Z2260 108),(R Z7335 u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u108 Z3098 108)⟩,⟨⟨(R u91 Z541 91),Z4382,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z6341,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2458 u44 44),Z3293⟩,⟨⟨Z774,Z4524,Z774,Z774⟩,⟨(R u91 Z1590 91),(R (R Z6790 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2641,Z3575⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨(R u38 (R u37 Z1910 37) 38),Z6972,(R u38 (R u37 Z1910 37) 38),(R u38 (R u37 Z1910 37) 38)⟩,(R u120 (R Z2906 u104 104) 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4278,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1207 8),Z5760,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u101 Z2304 101),(R Z7504 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3158⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4418,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1421 91),(R (R Z6726 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2537,Z3323⟩,⟨⟨(R u78 Z807 78),Z4560,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1654 u94 94),(R (R Z6823 u4 4) u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u120 Z2674 120),Z3707⟩,⟨⟨(R Z1038 u68 68),Z4724,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u121 Z2096 121),Z7023,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2934 121),Z4072⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4314,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1248 u72 72),(R (R Z5954 u4 4) u68 68),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u78 Z2368 78),(R Z7733 u104 104),(R u78 Z2368 78),(R u78 Z2368 78)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u78 Z698 78),Z4450,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z6745 u4 4) u68 68),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,Z2568,Z3437⟩,⟨⟨Z898,Z4596,Z898,Z898⟩,⟨Z1773,(R (R Z6853 u4 4) u68 68),Z1773,Z1773⟩,(R u101 Z2738 101),Z3762⟩,⟨⟨(R u21 Z1102 21),Z5377,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z2154 108),(R Z7110 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u57 Z2955 57),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4218,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1144 u85 85),Z5462,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2205 108),(R Z7230 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z495,Z4358,Z495,Z495⟩,⟨(R u27 Z1365 27),(R (R Z6014 u4 4) u68 68),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2433,Z3265⟩,⟨⟨Z745,Z4496,Z745,Z745⟩,⟨(R u27 Z1559 27),(R (R Z6774 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2597,Z3522⟩,⟨⟨Z935,Z4644,Z935,Z935⟩,⟨(R u101 Z1895 101),Z6895,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2850,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4254,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1193,Z5612,Z1193,Z1193⟩,⟨(R u108 Z2264 108),Z7399,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z550 91),Z4390,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),(R Z6537 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u108 Z2467 108),(R u120 Z3298 120)⟩,⟨⟨(R u8 Z782 8),Z4532,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u91 Z1597 91),(R (R Z6796 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2646,Z3598⟩,⟨⟨(R Z1010 u4 4),Z4684,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6992,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,(R u120 (R Z2910 u104 104) 120),Z3881⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4286,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u8 Z1215 8),Z5773,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z2313 101),Z7525,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u30 Z3174 30)⟩,⟨⟨(R u108 Z610 108),Z4426,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1425 91),(R (R Z6730 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2551,Z3335⟩,⟨⟨(R u78 Z815 78),Z4568,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1658 u94 94),(R (R Z6828 u4 4) u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u120 Z2680 120),Z3715⟩,⟨⟨(R u21 Z1044 21),Z4732,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2112,Z7056,Z2112,Z2112⟩,(R u121 Z2941 121),Z4080⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4322,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5962 u4 4) u68 68),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2382,(R Z7744 u104 104),Z2382,Z2382⟩,Z3211⟩,⟨⟨(R u78 Z704 78),Z4462,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u30 Z1501 30),(R (R Z6752 u4 4) u68 68),(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2578,Z3446⟩,⟨⟨Z909,Z4604,Z909,Z909⟩,⟨Z1812,(R (R (R Z6858 u4 4) u68 68) u104 104),Z1812,Z1812⟩,Z2771,Z3780⟩,⟨⟨(R u30 Z1106 30),Z5398,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u108 Z2158 108),Z7128,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u121 Z2975 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4226,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z5470,Z1148,Z1148⟩,⟨(R u108 Z2252 108),Z7254,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3074⟩,⟨⟨(R u78 Z504 78),Z4366,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u27 Z1377 27),(R Z6072 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2438,Z3271⟩,⟨⟨Z755,Z4508,Z755,Z755⟩,⟨(R u27 Z1566 27),(R (R Z6779 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2616,Z3546⟩,⟨⟨(R u27 Z954 27),Z4652,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1901 101),Z6934,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 Z2889 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4262,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1197 u85 85),Z5661,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2268 108),Z7428,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z560,Z4398,Z560,Z560⟩,⟨(R u27 Z1397 27),(R (R Z6715 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u108 Z2480 108),Z3303⟩,⟨⟨(R u8 Z786 8),Z4544,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1621 30),(R (R Z6801 u4 4) u68 68),(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2651,Z3613⟩,⟨⟨(R Z1014 u4 4),Z4692,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1997 101),Z6998,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2918 57),Z4056⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4294,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u120 Z1231 120),Z5780,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u101 Z2322 101),Z7553,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3187⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z4434,(R (R (R Z640 u5 5) u14 14) u45 45),(R (R (R Z640 u5 5) u14 14) u45 45)⟩,⟨(R u91 Z1429 91),(R (R Z6734 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2557,Z3412⟩,⟨⟨(R Z828 u72 72),Z4580,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6843 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2688,Z3721⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z5217,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨(R Z2139 u44 44),Z7078,(R Z2139 u44 44),(R Z2139 u44 44)⟩,(R u57 Z2947 57),Z4090⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4330,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R (R Z5971 u4 4) u68 68),Z1307,Z1307⟩,⟨Z2401,Z7759,Z2401,Z2401⟩,Z3233⟩,⟨⟨(R u78 Z712 78),Z4470,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u30 Z1507 30),(R (R Z6758 u4 4) u68 68),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2583,Z3463⟩,⟨⟨Z920,Z4616,Z920,Z920⟩,⟨Z1818,(R (R (R Z6862 u4 4) u68 68) u104 104),Z1818,Z1818⟩,(R u120 Z2792 120),Z3789⟩,⟨⟨(R u30 Z1110 30),Z5403,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2168,Z7134,Z2168,Z2168⟩,(R u121 Z2979 121),Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4234,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1160 21),Z5508,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2256 108),Z7287,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u27 Z518 27),Z4374,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),Z6301,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2449,Z3280⟩,⟨⟨Z765,Z4516,Z765,Z765⟩,⟨(R u91 Z1580 91),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2630,Z3569⟩,⟨⟨(R u91 Z971 91),Z4664,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u38 (R u37 Z1906 37) 38),Z6947,(R u38 (R u37 Z1906 37) 38),(R u38 (R u37 Z1906 37) 38)⟩,(R u120 Z2896 120),Z3862⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4270,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1201,Z5716,Z1201,Z1201⟩,⟨(R u108 Z2272 108),Z7449,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z586 u4 4),Z4410,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1401 27),(R (R Z6721 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2516 121),(R u120 Z3308 120)⟩,⟨⟨Z796,Z4552,Z796,Z796⟩,⟨Z1642,(R (R Z6805 u4 4) u68 68),Z1642,Z1642⟩,Z2661,Z3620⟩,⟨⟨Z1030,Z4704,Z1030,Z1030⟩,⟨(R u8 Z2029 8),(R Z7010 u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u121 Z2930 121),Z4064⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4306,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1238,Z5850,Z1238,Z1238⟩,⟨(R u78 Z2359 78),(R Z7652 u104 104),(R u78 Z2359 78),(R u78 Z2359 78)⟩,Z3198⟩,⟨⟨(R u78 Z647 78),Z4442,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,Z2564,Z3432⟩,⟨⟨(R Z878 u85 85),Z4588,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1760 u102 102),(R (R Z6847 u4 4) u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2697,Z3755⟩,⟨⟨(R u21 Z1098 21),Z5328,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 Z2144 108),Z7091,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 Z2951 57),Z4098⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4338,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,(R (R Z5984 u4 4) u68 68),Z1347,Z1347⟩,⟨Z2415,(R Z7775 u104 104),Z2415,Z2415⟩,Z3251⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4478,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R u30 Z1515 30),(R (R Z6763 u4 4) u68 68),(R u30 Z1515 30),(R u30 Z1515 30)⟩,Z2587,Z3508⟩,⟨⟨Z925,Z4624,Z925,Z925⟩,⟨Z1830,(R (R Z6873 u4 4) u68 68),Z1830,Z1830⟩,Z2806,Z3818⟩,⟨⟨Z1114,Z5432,Z1114,Z1114⟩,⟨(R Z2191 u44 44),(R Z7148 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,Z2998,Z4202⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27034 ok27034)
